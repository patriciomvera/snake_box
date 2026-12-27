import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s38821 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8523800631) (lf 792721504877281294) (lf 57349)) (node (lf 57727112241189) (lf 9150395787665754980368) (lf 7231970450385677025328) (lf 57727112241189)) (node (lf 139650863194270) (lf 138550008840236) (lf 139650863194270) (lf 139650863194270)) (node (lf 1663131) (lf 1004407181514620964) (lf 1663131) (lf 1663131))) (node (node (lf 900812294115631236) (lf 1148555360443547838) (lf 8560090972305744085012) (lf 900812294115631236)) (node (lf 130303739125925) (lf 136350717116456) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668971721) (lf 131954281152576) (lf 128107668971721) (lf 128107668971721)) (node (lf 6778560549) (lf 1071972722408276028) (lf 6778560549) (lf 6778560549))) (node (node (lf 44533509398541) (lf 3522881) (lf 1071954578587369522) (lf 44533509398541)) (node (lf 97318390276241) (lf 136353133035596) (lf 97318390276241) (lf 97318390276241)) (node (lf 8191291231262545068174) (lf 9372081006510169096264) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726059) (lf 10738532360) (lf 15906726059) (lf 15906726059))) (node (node (lf 4093861909) (lf 3342709) (lf 107763145932836) (lf 4093861909)) (node (lf 16577388723) (lf 9371900839435329765406) (lf 16577388723) (lf 16577388723)) (node (lf 121510330671253) (lf 1004393985898496014) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129722695729) (lf 6493992581253686394892) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 2483134469) (lf 1693419988130267224) (lf 8707628892800135020558) (lf 2483134469)) (node (lf 15637749927) (lf 139647641436176) (lf 129754184122416) (lf 15637749927)) (node (lf 12953559217) (lf 136351522422836) (lf 12953559217) (lf 12953559217)) (node (lf 16980386013) (lf 950367284655325222) (lf 16980386013) (lf 16980386013))) (node (node (lf 1140957195) (lf 3244301) (lf 130851816718356) (lf 1140957195)) (node (lf 8707655931444491223180) (lf 109963242962996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893197963) (lf 138552290541646) (lf 13893197963) (lf 13893197963)) (node (lf 16577798375) (lf 1062972120760156228) (lf 16577798375) (lf 16577798375))) (node (node (lf 97316510998665) (lf 3539277) (lf 1071964474192019524) (lf 97316510998665)) (node (lf 1378131176279400466) (lf 138553498501216) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 62127843418185) (lf 950350789967396872) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873101) (lf 6936768480020026228744) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 105014166282395) (lf 3539325) (lf 96768163708966) (lf 105014166282395)) (node (lf 12953493673) (lf 9371756729744811786280) (lf 12953493673) (lf 12953493673)) (node (lf 1777875) (lf 14966439950) (lf 1777875) (lf 1777875)) (node (lf 132507057660081) (lf 6567806579146423091212) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1105927) (lf 17114816747) (lf 129751902421006) (lf 1105927)) (node (lf 11544125578) (lf 9298077826646756917264) (lf 107764756545596) (lf 11544125578)) (node (lf 125908377247941) (lf 9298077846437966217268) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457348696) (lf 1071979318270083114) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7527046280383705464964) (lf 3440927) (lf 801732003874881574) (lf 7527046280383705464964)) (node (lf 7449436199) (lf 136351656640566) (lf 7449436199) (lf 7449436199)) (node (lf 114912724082829) (lf 7527172407557188288576) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807751488355205487820840) (lf 1099005866588143720) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10134659219) (lf 3424599) (lf 7674593222366639472676) (lf 10134659219)) (node (lf 64324987412517) (lf 6715425577628246376478) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858284177) (lf 14161084424) (lf 114912858284177) (lf 114912858284177)) (node (lf 9298240007368016167084) (lf 8707908112678497615880) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 123156108132496) (lf 112159850332176) (lf 129753513033766) (lf 123156108132496)) (node (lf 8389140541) (lf 8265006128515753967656) (lf 8389140541) (lf 8389140541)) (node (lf 6510288981) (lf 122606553661476) (lf 6510288981) (lf 6510288981)) (node (lf 2007157) (lf 8781442889593360089100) (lf 2007157) (lf 2007157)))) (node (node (node (lf 9740061023700435124228) (lf 139104127525053) (lf 6936714443421567451156) (lf 9740061023700435124228)) (node (lf 33538393350181) (lf 113260301500446) (lf 134153170223166) (lf 33538393350181)) (node (lf 57729259987013) (lf 113261912113206) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925349) (lf 1071979318672736304) (lf 1925349) (lf 1925349))) (node (node (lf 113810124955787) (lf 3326257) (lf 801737501433020464) (lf 113810124955787)) (node (lf 7583703081) (lf 116561118134336) (lf 7583703081) (lf 7583703081)) (node (lf 8707854109071898083468) (lf 9371873836529263165504) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905372803241) (lf 8559919828922833928200) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 954862087049461892) (lf 3309929) (lf 8707655926492527198244) (lf 954862087049461892)) (node (lf 12685058197) (lf 112160789856286) (lf 12685058197) (lf 12685058197)) (node (lf 8855378520966094717072) (lf 950367282910494732) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140203773485263) (lf 8707529812508821061644) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1026915284316102788) (lf 7527028265980833103888) (lf 8707709972986590625834) (lf 1026915284316102788)) (node (lf 35738356211743) (lf 9372026945722454507560) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007691) (lf 129756533358700) (lf 1007691) (lf 1007691)) (node (lf 139104933028021) (lf 8707745985290935238668) (lf 139104933028021) (lf 139104933028021))))) (node (node (node (node (lf 1138821) (lf 16712130743) (lf 1062937482520002574) (lf 1138821)) (node (lf 26940786647049) (lf 7379517363785671557136) (lf 8781496952580097933360) (lf 26940786647049)) (node (lf 35738356260913) (lf 8855355984270085161004) (lf 35738356260913) (lf 35738356260913)) (node (lf 6510321749) (lf 1044957720103157796) (lf 6510321749) (lf 6510321749))) (node (node (lf 2885804043) (lf 3162371) (lf 7674692292762348781588) (lf 2885804043)) (node (lf 103915728511141) (lf 100067101294636) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560262142083443769540) (lf 116561655005256) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241445) (lf 14966816828) (lf 15638241445) (lf 15638241445))) (node (node (lf 10035389090457605734408) (lf 3227973) (lf 882808891795603516) (lf 10035389090457605734408)) (node (lf 132503030833297) (lf 123159127523406) (lf 132503030833297) (lf 132503030833297)) (node (lf 1712209) (lf 9372081009808703979598) (lf 1712209) (lf 1712209)) (node (lf 16846250155) (lf 6936714436824497684488) (lf 16846250155) (lf 16846250155))) (node (node (lf 1279072873453092876) (lf 3424633) (lf 127554355527716) (lf 1279072873453092876)) (node (lf 12282290327) (lf 9298239963929923944478) (lf 12282290327) (lf 12282290327)) (node (lf 9003002018649834406036) (lf 950362884998135822) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 111225344864161882050265136) (lf 8560027917512914272268) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 4630814725) (lf 16712114409) (lf 7674638246268285353998) (lf 4630814725)) (node (lf 128104984289445) (lf 8265006115321614434320) (lf 9002857882564526833714) (lf 128104984289445)) (node (lf 869299194305052832) (lf 8265006135112823734324) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1135030266232471756) (lf 1062972118746890278) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 42334217707533) (lf 3408145) (lf 792723705108496420) (lf 42334217707533)) (node (lf 3288686631) (lf 123157382692916) (lf 3288686631) (lf 3288686631)) (node (lf 42336231399437) (lf 136353669906516) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911047) (lf 14161576004) (lf 16040911047) (lf 16040911047))) (node (node (lf 114910844559501) (lf 3457359) (lf 1062963872007028816) (lf 114910844559501)) (node (lf 133602945179827) (lf 139654083887216) (lf 133602945179827) (lf 133602945179827)) (node (lf 62127843418129) (lf 1004399483054063624) (lf 62127843418129) (lf 62127843418129)) (node (lf 130307900154029) (lf 8781442887394336833544) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 105014032031887) (lf 3441023) (lf 8707664934791293583398) (lf 105014032031887)) (node (lf 105565331554472) (lf 112161460944936) (lf 105565331554472) (lf 105565331554472)) (node (lf 1777815) (lf 1004396185324437524) (lf 1777815) (lf 1777815)) (node (lf 8892402629997261095088) (lf 8560054939110678544396) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 9597689991) (lf 14020088513050675347548) (lf 765699907515662356) (lf 9597689991)) (node (lf 15704875146) (lf 9150539902853831098384) (lf 114361826410556) (lf 15704875146)) (node (lf 1026932878649892996) (lf 8855392017465150701620) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123709622460577) (lf 950362887279837232) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1171471) (lf 3178789) (lf 11141382182) (lf 1171471)) (node (lf 4228177935) (lf 1638472) (lf 4228177935) (lf 4228177935)) (node (lf 114912724033677) (lf 9150485886046581620800) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803303) (lf 1099008065611399276) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12013756563) (lf 3375457) (lf 6494019616045590200356) (lf 12013756563)) (node (lf 64325524299797) (lf 8264952079822667284510) (lf 64325524299797) (lf 64325524299797)) (node (lf 123709085556937) (lf 122606285062156) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298240007367613317292) (lf 720654015100207116) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1351717) (lf 136349106503696) (lf 7231916403891613597738) (lf 1351717)) (node (lf 8389107757) (lf 9371810772940340330536) (lf 8389107757) (lf 8389107757)) (node (lf 8120967257) (lf 116010289201200) (lf 8120967257) (lf 8120967257)) (node (lf 66528306045013) (lf 8707664920497642422284) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 9740205152083120300036) (lf 1139548160517701820) (lf 6494001592850987663380) (lf 9740205152083120300036)) (node (lf 59927477755949) (lf 136350046027806) (lf 130855037943876) (lf 59927477755949)) (node (lf 57729796874249) (lf 136351656640566) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990891) (lf 950362887414054962) (lf 1990891) (lf 1990891))) (node (node (lf 927828394321764490) (lf 3326259) (lf 936845490254381104) (lf 927828394321764490)) (node (lf 35737416605737) (lf 138551351017536) (lf 35737416605737) (lf 35737416605737)) (node (lf 100949364644900102929465358) (lf 9298113881832055013440) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052579048063144) (lf 6936615357632695353352) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3691241495) (lf 3244397) (lf 8707664933691781955620) (lf 3691241495)) (node (lf 16443154581) (lf 136350046027806) (lf 16443154581) (lf 16443154581)) (node (lf 696403) (lf 1062972117002059788) (lf 696403) (lf 696403)) (node (lf 1080995317913796814) (lf 765699906978791436) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3691323431) (lf 9297915697060171284496) (lf 8707718980185845383210) (lf 3691323431)) (node (lf 69823350956063) (lf 7379508371979579588652) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827037) (lf 134155385176180) (lf 1827037) (lf 1827037)) (node (lf 139104664461525) (lf 8781713105571002810380) (lf 139104664461525) (lf 139104664461525))))) (node (node (node (node (lf 1204363) (lf 17114783927) (lf 6272631653468280750094) (lf 1204363)) (node (lf 97318121824421) (lf 109960827043856) (lf 8707718983484380266544) (lf 97318121824421)) (node (lf 175926223028272) (lf 9371765743541136310324) (lf 175926223028272) (lf 175926223028272)) (node (lf 6241820749) (lf 1071979317867429924) (lf 6241820749) (lf 6241820749))) (node (node (lf 13624254603) (lf 3326211) (lf 103364025614356) (lf 13624254603)) (node (lf 130304812916909) (lf 123156845821996) (lf 130304812916909) (lf 130304812916909)) (node (lf 8560262142083443769480) (lf 139651399532616) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547845) (lf 1062972120357503038) (lf 16443547845) (lf 16443547845))) (node (node (lf 114908697059469) (lf 3375433) (lf 1098981673909780540) (lf 114908697059469)) (node (lf 132504104607889) (lf 139651802185806) (lf 132504104607889) (lf 132504104607889)) (node (lf 44535523155985) (lf 950336496316022792) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727060930637) (lf 6494001586253917896712) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1279072875734794252) (lf 3187075) (lf 134151425392676) (lf 1279072875734794252)) (node (lf 135802505322663) (lf 9372080983420424912926) (lf 135802505322663) (lf 135802505322663)) (node (lf 974937) (lf 1004410478573158414) (lf 974937) (lf 974937)) (node (lf 132507192107241) (lf 6272640659568023879692) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 13221568645) (lf 2056315) (lf 7231970431693979353102) (lf 13221568645)) (node (lf 11879653513) (lf 9371810759746200797200) (lf 104465550524466) (lf 11879653513)) (node (lf 55531042086981) (lf 7600959377255090946100) (lf 55531042086981) (lf 55531042086981)) (node (lf 778271) (lf 14161330214) (lf 778271) (lf 778271))) (node (node (lf 112709673787531) (lf 3375389) (lf 882795697656070180) (lf 112709673787531)) (node (lf 4228259879) (lf 139650057355316) (lf 4228259879) (lf 4228259879)) (node (lf 59928551661581) (lf 138553498501216) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 1062972121565462608) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114910844690577) (lf 3293521) (lf 15570567272) (lf 114910844690577)) (node (lf 1089971177462849682) (lf 92369580261406) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 62128917192721) (lf 950367282642059272) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091597) (lf 8707709954294892953608) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 8191210140627843104910) (lf 86871082516496) (lf 8707709970787567370278) (lf 8191210140627843104910)) (node (lf 136352328237224) (lf 131952670539816) (lf 136352328237224) (lf 136352328237224)) (node (lf 1827015) (lf 950367283447365652) (lf 1827015) (lf 1827015)) (node (lf 7852679219) (lf 93467883945996) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 10134610055) (lf 114852565098911132447113276) (lf 855771900063236116) (lf 10134610055)) (node (lf 26941055131661) (lf 92369580261406) (lf 127555966140476) (lf 26941055131661)) (node (lf 5302198343) (lf 9150666023434607001652) (lf 5302198343) (lf 5302198343)) (node (lf 1013431976714698912) (lf 950367285326413872) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 2080497675) (lf 3326245) (lf 855777398426681386) (lf 2080497675)) (node (lf 11142328850567661928462) (lf 1835104) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 121509793800333) (lf 8265060184905422045248) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835915945) (lf 1099009165123027054) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5704425477) (lf 3490145) (lf 8560054952304818077732) (lf 5704425477)) (node (lf 12685058227) (lf 100066161770526) (lf 12685058227) (lf 12685058227)) (node (lf 123709085556881) (lf 1004396184787566604) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584211023) (lf 7231763265011608305676) (lf 7584211023) (lf 7584211023))) (node (node (lf 10773348923201055662084) (lf 6715326490739862650896) (lf 96768432144426) (lf 10773348923201055662084)) (node (lf 139101174472877) (lf 8855355982071061905448) (lf 139101174472877) (lf 139101174472877)) (node (lf 16711885013) (lf 116011094507580) (lf 16711885013) (lf 16711885013)) (node (lf 112434676543674628493180980) (lf 7674692288364302270476) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 92918464454789) (lf 14093884496544902529118) (lf 6936741465019331723284) (lf 92918464454789)) (node (lf 59926403915789) (lf 1376296) (lf 129756331606096) (lf 59926403915789)) (node (lf 114912455614661) (lf 9298167919530025418806) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852597349) (lf 14161428530) (lf 7852597349) (lf 7852597349))) (node (node (lf 9346855575561) (lf 3506487) (lf 1098975076840013872) (lf 9346855575561)) (node (lf 62126769446957) (lf 123158724870216) (lf 62126769446957) (lf 62126769446957)) (node (lf 131405666967751) (lf 7600977402648716738632) (lf 131405666967751) (lf 131405666967751)) (node (lf 9150666052578913616040) (lf 738678308946083848) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 12282224791) (lf 3375473) (lf 8560136017098110894116) (lf 12282224791)) (node (lf 9002857884217955877012) (lf 7600923336363444011038) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728659) (lf 14161117196) (lf 1728659) (lf 1728659)) (node (lf 1974385) (lf 882793497290637324) (lf 1974385) (lf 1974385))) (node (node (lf 100066833784966) (lf 8855211853688846254096) (lf 114360618450986) (lf 100066833784966)) (node (lf 8523341855) (lf 8264952087519248678956) (lf 8523341855) (lf 8523341855)) (node (lf 1810587) (lf 1004393987374891044) (lf 1810587) (lf 1810587)) (node (lf 9298276040563618513076) (lf 134149814779916) (lf 9298276040563618513076) (lf 9298276040563618513076))))) (node (node (node (node (lf 1409359877) (lf 1693419988264583272) (lf 90169483231246) (lf 1409359877)) (node (lf 11879653543) (lf 123154966773776) (lf 107763951239216) (lf 11879653543)) (node (lf 106115691421857) (lf 113261777895476) (lf 106115691421857) (lf 106115691421857)) (node (lf 761933) (lf 1004396186532397094) (lf 761933) (lf 761933))) (node (node (lf 11476885643) (lf 3227913) (lf 114359142055956) (lf 11476885643)) (node (lf 130303739076749) (lf 139649520484396) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893214411) (lf 136353133035596) (lf 13893214411) (lf 13893214411)) (node (lf 7449944167) (lf 950373883738456132) (lf 7449944167) (lf 7449944167))) (node (node (lf 97317584773263) (lf 3375437) (lf 1098982773421408318) (lf 97317584773263)) (node (lf 1080969475564863632) (lf 138552693194836) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 62128917192783) (lf 950340894362599432) (lf 62128917192783) (lf 62128917192783)) (node (lf 110016824881924623630630956) (lf 6936741458422261956616) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10551960982613777399822) (lf 3416479) (lf 93469628776486) (lf 10551960982613777399822)) (node (lf 16711606453) (lf 7527082322370501181480) (lf 16711606453) (lf 16711606453)) (node (lf 974919) (lf 1071972719321268238) (lf 974919) (lf 974919)) (node (lf 132507192074417) (lf 8560036924712169029644) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 11074183301) (lf 17114833147) (lf 9002857862773317533710) (lf 11074183301)) (node (lf 8560081976655523119240) (lf 9298059812248247402512) (lf 8560145037491505184828) (lf 8560081976655523119240)) (node (lf 117111747322053) (lf 9150485879449511854132) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826975) (lf 1004407181917274154) (lf 1826975) (lf 1826975))) (node (node (lf 112711552868493) (lf 3490077) (lf 1098968479770247204) (lf 112711552868493)) (node (lf 7449600049) (lf 113261912113206) (lf 7449600049) (lf 7449600049)) (node (lf 100344827939109294114947084) (lf 139654083887216) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642313) (lf 1062977069569114216) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7674638256168252850316) (lf 3473749) (lf 15973220462) (lf 7674638256168252850316)) (node (lf 33538661834789) (lf 9150341752166807830558) (lf 33538661834789) (lf 33538661834789)) (node (lf 132505178595533) (lf 1062972116733624328) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104127590573) (lf 104462731952136) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 123705863954577) (lf 100065222246416) (lf 107763280150566) (lf 123705863954577)) (node (lf 4362575925) (lf 7379562412976084877352) (lf 4362575925) (lf 4362575925)) (node (lf 1630359) (lf 1071972719723921428) (lf 1630359) (lf 1630359)) (node (lf 16443662515) (lf 7231916387398939181068) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13356032135) (lf 139105067180221) (lf 10738630676) (lf 13356032135)) (node (lf 59926403964965) (lf 1294366) (lf 130854501072956) (lf 59926403964965)) (node (lf 15503843527) (lf 9372080995515052818484) (lf 15503843527) (lf 15503843527)) (node (lf 942181) (lf 1044951123838697520) (lf 942181) (lf 942181))) (node (node (lf 113809185431691) (lf 3522863) (lf 1062942981286101034) (lf 113809185431691)) (node (lf 3288702993) (lf 2080894) (lf 3288702993) (lf 3288702993)) (node (lf 8117504253868195217548) (lf 9371864829330008408128) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835899593) (lf 5239505895649074839560) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117110136283269) (lf 3195235) (lf 6567833613938326896676) (lf 117110136283269)) (node (lf 103915996995749) (lf 7600878300367170224158) (lf 103915996995749) (lf 103915996995749)) (node (lf 132505178546321) (lf 950362884863918092) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192090831) (lf 720657313635139596) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 99517145063557) (lf 9371657637358869921808) (lf 97867943788586) (lf 99517145063557)) (node (lf 138551351550124) (lf 9371873823335123632168) (lf 138551351550124) (lf 138551351550124)) (node (lf 761931) (lf 116011631378500) (lf 761931) (lf 761931)) (node (lf 139104664576213) (lf 9002857861673805905932) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 900799099506311300) (lf 115457101795695841518534718) (lf 7010555462912068419604) (lf 900799099506311300)) (node (lf 97318390292621) (lf 113260972589096) (lf 134155988795496) (lf 97318390292621)) (node (lf 128107132035269) (lf 112163071557696) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693637) (lf 950373883201585212) (lf 7315693637) (lf 7315693637))) (node (node (lf 44531361898505) (lf 3408193) (lf 882803394237464626) (lf 44531361898505)) (node (lf 62125695639569) (lf 139651399532616) (lf 62125695639569) (lf 62125695639569)) (node (lf 113813078204559) (lf 9371873840927309676616) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449960523) (lf 801728703729385480) (lf 7449960523) (lf 7449960523))) (node (node (lf 253979) (lf 3506545) (lf 8560145024297365651492) (lf 253979)) (node (lf 11437512784544503480342) (lf 9150512888952648220702) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 102762089264516544363790356) (lf 122606285078542) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913489) (lf 1071944681640542220) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 126456052375686) (lf 7379508356586416799760) (lf 130853293113386) (lf 126456052375686)) (node (lf 140200551833759) (lf 105564659515436) (lf 140200551833759) (lf 140200551833759)) (node (lf 1728715) (lf 950357388916310052) (lf 1728715) (lf 1728715)) (node (lf 9298276040562678857908) (lf 81373390077966) (lf 9298276040562678857908) (lf 9298276040562678857908)))))) (node (node (node (node (node (lf 90119) (lf 16712130803) (lf 801728704132038670) (lf 90119)) (node (lf 26940786663433) (lf 9297969740255699828752) (lf 7674692308155511570480) (lf 26940786663433)) (node (lf 1144019871287656606) (lf 139649520484396) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2056347) (lf 950367284521107492) (lf 2056347) (lf 2056347))) (node (node (lf 1138699) (lf 1148555359906676926) (lf 9002812830075578630164) (lf 1138699)) (node (lf 103915460059277) (lf 138549740404776) (lf 103915460059277) (lf 103915460059277)) (node (lf 119311039013001) (lf 136352327729216) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906709733) (lf 1071979319478042684) (lf 15906709733) (lf 15906709733))) (node (node (lf 44533509398537) (lf 3547567) (lf 1098976176351641650) (lf 44533509398537)) (node (lf 132503030833321) (lf 138552156323916) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781650092566125297806) (lf 8855365009061525962828) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846282987) (lf 6125057697579801018376) (lf 16846282987) (lf 16846282987))) (node (node (lf 4093861901) (lf 3252619) (lf 8560226089090658467876) (lf 4093861901)) (node (lf 12819292327) (lf 8855446048566051340318) (lf 12819292327) (lf 12819292327)) (node (lf 134704470204565) (lf 1004396184921784334) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722499121) (lf 6567779557548658819084) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 4630618117) (lf 136905775554793) (lf 93468018163726) (lf 4630618117)) (node (lf 128104447402121) (lf 7379562399781945344016) (lf 130853695766576) (lf 128104447402121)) (node (lf 12953559201) (lf 138550545711156) (lf 12953559201) (lf 12953559201)) (node (lf 14832804045) (lf 950373881725190182) (lf 14832804045) (lf 14832804045))) (node (node (lf 1140957189) (lf 3293453) (lf 134150351650836) (lf 1140957189)) (node (lf 8707709976289488486540) (lf 112162266251316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1053955576194228362) (lf 139651802185806) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 15638257863) (lf 1071972722945146948) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697043081) (lf 3359055) (lf 1098986071956291652) (lf 114908697043081)) (node (lf 1378164161762459699) (lf 139653010145376) (lf 1378164161762459699) (lf 1378164161762459699)) (node (lf 44535388905489) (lf 1004393985495842824) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057873069) (lf 7010555456314998652936) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 88521357582479) (lf 3359103) (lf 6936777503711955402790) (lf 88521357582479)) (node (lf 16711688373) (lf 100066832859176) (lf 16711688373) (lf 16711688373)) (node (lf 1827033) (lf 116009215361044) (lf 1827033) (lf 1827033)) (node (lf 132506789224625) (lf 6936741460621285212172) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1006706695) (lf 1144052860663513322) (lf 130851414065166) (lf 1006706695)) (node (lf 15704883371) (lf 9371864802941729341456) (lf 8560226102284798001212) (lf 15704883371)) (node (lf 125907840311429) (lf 9371864822732938641460) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585320401457348688) (lf 1099000916034355242) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 918828891648401546) (lf 3473695) (lf 846768000148668454) (lf 918828891648401546)) (node (lf 4228210703) (lf 138550679928886) (lf 4228210703) (lf 4228210703)) (node (lf 130305886871749) (lf 7600959383852160712768) (lf 130305886871749) (lf 130305886871749)) (node (lf 108807456308923179341512744) (lf 15570985064) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10403094675) (lf 3359067) (lf 8560036937906308562980) (lf 10403094675)) (node (lf 64324987412501) (lf 98966650126366) (lf 64324987412501) (lf 64324987412501)) (node (lf 132506252353743) (lf 1004380791624548364) (lf 132506252353743) (lf 132506252353743)) (node (lf 8855504637150434525356) (lf 127552476479496) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 123158188531870) (lf 113259361976336) (lf 6567833617236861780010) (lf 123158188531870)) (node (lf 4094074925) (lf 8855301938875533361192) (lf 4094074925) (lf 4094074925)) (node (lf 5973385289) (lf 116009618112550) (lf 5973385289) (lf 5973385289)) (node (lf 68727597867123) (lf 9002803818478277361676) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 79791760605864921497911300) (lf 1139548161054703836) (lf 8707601874500905631764) (lf 79791760605864921497911300)) (node (lf 26941055082509) (lf 116558836432926) (lf 114362363281476) (lf 26941055082509)) (node (lf 57729796874309) (lf 116560447045686) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990885) (lf 1098994319367241776) (lf 1990885) (lf 1990885))) (node (node (lf 711647915559436422) (lf 3162419) (lf 846773497706807344) (lf 711647915559436422)) (node (lf 4362477585) (lf 123158187999296) (lf 4362477585) (lf 4362477585)) (node (lf 61028331806735) (lf 8265096213702441074752) (lf 61028331806735) (lf 61028331806735)) (node (lf 132506789159081) (lf 76974940848136) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 954862087049461892) (lf 3342697) (lf 9002803831672416895012) (lf 954862087049461892)) (node (lf 16443220149) (lf 116558836432926) (lf 16443220149) (lf 16443220149)) (node (lf 8855446076609906966672) (lf 950373879980359692) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 140203773452495) (lf 81373255860236) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1026919682362613892) (lf 7600815242275805528080) (lf 9002857878166480322602) (lf 1026919682362613892)) (node (lf 69823350956087) (lf 9298275998224501112872) (lf 69823350956087) (lf 69823350956087)) (node (lf 614427) (lf 129757338665068) (lf 614427) (lf 614427)) (node (lf 136905641205973) (lf 107761535320076) (lf 136905641205973) (lf 136905641205973))))) (node (node (node (node (lf 1204357) (lf 17114783987) (lf 1071944681774759950) (lf 1204357)) (node (lf 57727649128485) (lf 7527091316375616405520) (lf 9002857881465015205936) (lf 57727649128485)) (node (lf 1441187619047702576) (lf 8855446056262632734764) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510321741) (lf 1062965521542905892) (lf 6510321741) (lf 6510321741))) (node (node (lf 9597722763) (lf 3227907) (lf 8560136008302017871892) (lf 9597722763)) (node (lf 97318390243469) (lf 1409068) (lf 97318390243469) (lf 97318390243469)) (node (lf 7969930299079227113608) (lf 131954818023496) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443613413) (lf 1004410481794383934) (lf 16443613413) (lf 16443613413))) (node (node (lf 79724190736521) (lf 3260741) (lf 936852087324147772) (lf 79724190736521)) (node (lf 106114751733905) (lf 131955220676686) (lf 106114751733905) (lf 106114751733905)) (node (lf 44535523156041) (lf 9150666041026793046100) (lf 44535523156041) (lf 44535523156041)) (node (lf 15772246187) (lf 8560027915313891016712) (lf 15772246187) (lf 15772246187))) (node (node (lf 1279072875734843412) (lf 3449251) (lf 9003074047650059616292) (lf 1279072875734843412)) (node (lf 16577388711) (lf 9372026940224896368670) (lf 16577388711) (lf 16577388711)) (node (lf 9002984002601856041108) (lf 950363984509779982) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577312605488510795824) (lf 8707601870102859120652) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 9463472261) (lf 16712114393) (lf 96766553096206) (lf 9463472261)) (node (lf 11342749833) (lf 8855301925681393827856) (lf 103366038880306) (lf 11342749833)) (node (lf 1613893) (lf 9150449850652492824628) (lf 1613893) (lf 1613893)) (node (lf 794719) (lf 1071972720931880998) (lf 794719) (lf 794719))) (node (node (lf 5167751181) (lf 3522833) (lf 801730904363253796) (lf 5167751181)) (node (lf 4228259883) (lf 131953475846196) (lf 4228259883) (lf 4228259883)) (node (lf 59928820162629) (lf 138552693194836) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911015) (lf 1044951125986181200) (lf 16040911015) (lf 16040911015))) (node (node (lf 97317584773257) (lf 3490127) (lf 1098992669026058320) (lf 97317584773257)) (node (lf 133602945163411) (lf 138555109113976) (lf 133602945163411) (lf 133602945163411)) (node (lf 62128917192777) (lf 950362884595482632) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091621) (lf 96766150443016) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 105014031999119) (lf 3473791) (lf 97867675353126) (lf 105014031999119)) (node (lf 1116998272919437480) (lf 113260972589096) (lf 1116998272919437480) (lf 1116998272919437480)) (node (lf 1728711) (lf 950356288330924052) (lf 1728711) (lf 1728711)) (node (lf 1085498367919390896) (lf 8707628891700623392780) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 10134560903) (lf 14020088513050675347516) (lf 792721505279934484) (lf 10134560903)) (node (lf 1417261) (lf 9298113855443775946768) (lf 8707908141265799938108) (lf 1417261)) (node (lf 1026937276696404100) (lf 9298113875234985246772) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1013431976714764496) (lf 1004406082808283184) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 2080514063) (lf 3195173) (lf 792727003643379754) (lf 2080514063)) (node (lf 7449600039) (lf 1671244) (lf 7449600039) (lf 7449600039)) (node (lf 130306960662733) (lf 9298059838636526469184) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789404873) (lf 1099008066416705644) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7748434236364146507923) (lf 3408225) (lf 6567806592340562624548) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 9150395795362336374814) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178579145) (lf 1004392886252634124) (lf 132505178579145) (lf 132505178579145)) (node (lf 1957999) (lf 6051171644292049518604) (lf 1957999) (lf 1957999))) (node (node (lf 29140078370853) (lf 138548129792016) (lf 8560081977201117233194) (lf 29140078370853)) (node (lf 11658900736126696718380) (lf 7527172394363048755240) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 8120901705) (lf 122607358967856) (lf 8120901705) (lf 8120901705)) (node (lf 66528305913909) (lf 97865930522636) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 92918464454791) (lf 9335178535360133824700) (lf 6936723450620822208532) (lf 92918464454791)) (node (lf 59926672416781) (lf 138549069316126) (lf 8707908152260916215888) (lf 59926672416781)) (node (lf 99135754527527676485877828) (lf 138550679928886) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 133056612319460) (lf 950367285460631602) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 927828394321764486) (lf 3506485) (lf 1044931881311469616) (lf 927828394321764486)) (node (lf 26941055115281) (lf 139650862661696) (lf 26941055115281) (lf 26941055115281)) (node (lf 100949364644900102929432590) (lf 8855446067257749012544) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855486620552901755048) (lf 7674485120582419595272) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10671546515) (lf 3309933) (lf 9002812838871671652388) (lf 10671546515)) (node (lf 103915996881045) (lf 138549069316126) (lf 103915996881045) (lf 103915996881045)) (node (lf 942163) (lf 1071972719187050508) (lf 942163) (lf 942163)) (node (lf 1144046262788374734) (lf 792721504743063564) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10847144912192706764806) (lf 9371702673355143708688) (lf 104465013653546) (lf 10847144912192706764806)) (node (lf 4228309023) (lf 7527082324569524437036) (lf 4228309023) (lf 4228309023)) (node (lf 1810643) (lf 1728672) (lf 1810643) (lf 1810643)) (node (lf 139104664461493) (lf 9003074034455920082956) (lf 139104664461493) (lf 139104664461493))))) (node (node (node (node (lf 80273610948740) (lf 16577781943) (lf 6936714440123032567822) (lf 80273610948740)) (node (lf 11342766245) (lf 112159850332176) (lf 8781505959779352690736) (lf 11342766245)) (node (lf 175926223011888) (lf 105565196386356) (lf 175926223011888) (lf 175926223011888)) (node (lf 8389369941) (lf 1098994318561935396) (lf 8389369941) (lf 8389369941))) (node (node (lf 10403045515) (lf 3350935) (lf 104463537258516) (lf 10403045515)) (node (lf 130304007577741) (lf 131952938975276) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262142083443753096) (lf 116561923440716) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547813) (lf 1071979319612260414) (lf 16443547813) (lf 16443547813))) (node (node (lf 88520417992841) (lf 3408201) (lf 12617777212) (lf 88520417992841)) (node (lf 864788446778294416) (lf 123159530176596) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 53331750412361) (lf 1004379691844468744) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727060930605) (lf 7010510420318724866056) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1302559) (lf 3219847) (lf 6936741474914936373286) (lf 1302559)) (node (lf 9076653868811560468630) (lf 94569274638376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729111) (lf 1004417075643023374) (lf 729111) (lf 729111)) (node (lf 132507192107217) (lf 6494001588452941152268) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 10000375941) (lf 8523849851) (lf 7674692289463813898254) (lf 10000375941)) (node (lf 15637815465) (lf 7527172381168909221904) (lf 127555295051826) (lf 15637815465)) (node (lf 11953940561512800755716) (lf 7822320306140008218676) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1843423) (lf 14966636582) (lf 1843423) (lf 1843423))) (node (node (lf 112711552835723) (lf 3391773) (lf 936838893184614436) (lf 112711552835723)) (node (lf 3288653839) (lf 1490998) (lf 3288653839) (lf 3288653839)) (node (lf 100344827939109294114947140) (lf 139653010145376) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 1071979320820219984) (lf 1908841) (lf 1908841))) (node (node (lf 6493974569610265067656) (lf 3375445) (lf 1071986464424575084) (lf 6493974569610265067656)) (node (lf 133052988022930) (lf 7084306415907579953182) (lf 133052988022930) (lf 133052988022930)) (node (lf 101553901283135817486237712) (lf 1044951121154342920) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 139104396091565) (lf 9002857859474782650376) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 8191210140627843072142) (lf 92368640737296) (lf 103365233573926) (lf 8191210140627843072142)) (node (lf 136352328220840) (lf 136350717116456) (lf 136352328220840) (lf 136352328220840)) (node (lf 2023647) (lf 1044951121959649300) (lf 2023647) (lf 2023647)) (node (lf 111830139851395719213236274) (lf 6567833600744187363340) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 11208351879) (lf 14020088509751603462204) (lf 882793497827508244) (lf 11208351879)) (node (lf 59926672416811) (lf 94568603549726) (lf 8781713131959281877052) (lf 59926672416811)) (node (lf 13893181639) (lf 9298239976024551850036) (lf 13893181639) (lf 13893181639)) (node (lf 1013431976446263456) (lf 1004410480854859824) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 2080497671) (lf 3162407) (lf 882798996190953514) (lf 2080497671)) (node (lf 1450033) (lf 1966192) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 8855355995265201438784) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108608430249) (lf 15973638254) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5704687637) (lf 3514795) (lf 8707628904894762926116) (lf 5704687637)) (node (lf 12148170917) (lf 7084369466302363254814) (lf 12148170917) (lf 12148170917)) (node (lf 132505178579089) (lf 950356287794053132) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523735143) (lf 7674485122781442850828) (lf 8523735143) (lf 8523735143))) (node (node (lf 10773348927599370608644) (lf 7084261372214724771856) (lf 6936777505910978658346) (lf 10773348927599370608644)) (node (lf 139100905971885) (lf 9298077839840896450600) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101272265) (lf 122608164274236) (lf 15101272265) (lf 15101272265)) (node (lf 139104933028083) (lf 8560136003903971360780) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 110510650499205) (lf 14093884496544902398014) (lf 8707628896098669903892) (lf 110510650499205)) (node (lf 59927477723149) (lf 105564391079976) (lf 130855843250256) (lf 59927477723149)) (node (lf 128106595147973) (lf 9371954895824997842998) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258181) (lf 950363987596787772) (lf 7047258181) (lf 7047258181))) (node (node (lf 26939175854093) (lf 3326269) (lf 11812470832) (lf 26939175854093)) (node (lf 62125695672337) (lf 131954818023496) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912858267791) (lf 8855355999663247949896) (lf 114912858267791) (lf 114912858267791)) (node (lf 1925227) (lf 747685508200841224) (lf 1925227) (lf 1925227))) (node (node (lf 12282159239) (lf 3408241) (lf 8707709969688055742500) (lf 12282159239)) (node (lf 1499191) (lf 9298023791147809767454) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 14966423564) (lf 1744981) (lf 1744981)) (node (lf 62129856946281) (lf 936836692819181580) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 126456052383911) (lf 6715425569931664982032) (lf 127554758180906) (lf 126456052383911)) (node (lf 106115691372703) (lf 9150395803058917769260) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827019) (lf 1004396186398179364) (lf 1827019) (lf 1827019)) (node (lf 9298276040563618382004) (lf 6493920524759159963662) (lf 9298276040563618382004) (lf 9298276040563618382004))))) (node (node (node (node (lf 2483101701) (lf 1693419988264583256) (lf 6936723447322287325198) (lf 2483101701)) (node (lf 97318121824393) (lf 131951059927056) (lf 8707908134668730171440) (lf 97318121824393)) (node (lf 12953575601) (lf 116560312827956) (lf 12953575601) (lf 12953575601)) (node (lf 1024093) (lf 1004399485067329574) (lf 1024093) (lf 1024093))) (node (node (lf 13624500363) (lf 3293449) (lf 127553281785876) (lf 13624500363)) (node (lf 130304812884109) (lf 100067638165556) (lf 130304812884109) (lf 130304812884109)) (node (lf 15772262603) (lf 138552156323916) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 1004417079266902084) (lf 7047274535) (lf 7047274535))) (node (node (lf 114909770817679) (lf 3391821) (lf 12751994942) (lf 114909770817679)) (node (lf 1080969475564830864) (lf 139652204838996) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 53331750412305) (lf 116009215262728) (lf 53331750412305) (lf 53331750412305)) (node (lf 110016382146554406048989228) (lf 7010528434717234380808) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10551960982613777367054) (lf 3441021) (lf 6936768496512700645414) (lf 10551960982613777367054)) (node (lf 12953510057) (lf 7822230227550390878248) (lf 12953510057) (lf 12953510057)) (node (lf 581655) (lf 1071979316391034894) (lf 581655) (lf 581655)) (node (lf 132507191877809) (lf 8707610877302113878028) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 13221666949) (lf 16980599027) (lf 103363622961166) (lf 13221666949)) (node (lf 1400875) (lf 7600977371862391160848) (lf 8707718990081450033212) (lf 1400875)) (node (lf 112713432342661) (lf 9298059832039456702516) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843297) (lf 1004410480452206634) (lf 1843297) (lf 1843297))) (node (node (lf 112711552835717) (lf 3522845) (lf 11007164452) (lf 112711552835717)) (node (lf 7449485327) (lf 116560447045686) (lf 7449485327) (lf 7449485327)) (node (lf 100344827939107644646129676) (lf 138555109113976) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66528037642281) (lf 1062977070374420584) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7674638256168252850312) (lf 3490133) (lf 16375873652) (lf 7674638256168252850312)) (node (lf 33538661834773) (lf 9371702681051725103134) (lf 33538661834773) (lf 33538661834773)) (node (lf 114912858316945) (lf 1071972718918615048) (lf 114912858316945) (lf 114912858316945)) (node (lf 130307497500845) (lf 7674728314962298044424) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 123708011454623) (lf 1179664) (lf 8560226090190170095654) (lf 123708011454623)) (node (lf 68723839311925) (lf 7527136365566029725736) (lf 68723839311925) (lf 68723839311925)) (node (lf 2023575) (lf 1098994317488193556) (lf 2023575) (lf 2023575)) (node (lf 16577880243) (lf 7674638245168773726220) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 7305658333200028598407) (lf 139104664527069) (lf 6272631656766815633428) (lf 7305658333200028598407)) (node (lf 33538124898317) (lf 105563719991326) (lf 134153036005436) (lf 33538124898317)) (node (lf 13893165191) (lf 105565330604086) (lf 13893165191) (lf 13893165191)) (node (lf 942187) (lf 1044957720908464176) (lf 942187) (lf 942187))) (node (node (lf 87420906365063) (lf 3211569) (lf 1071950180540858410) (lf 87420906365063)) (node (lf 7583703085) (lf 109964048269376) (lf 7583703085) (lf 7583703085)) (node (lf 8707800064226900869260) (lf 8265069192104676802624) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835899561) (lf 720652915320127496) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 98966046916740) (lf 3309923) (lf 6936768495413189017636) (lf 98966046916740)) (node (lf 134702859460787) (lf 8264961087021922041886) (lf 134702859460787) (lf 134702859460787)) (node (lf 132506252353681) (lf 1004406080392364044) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203907735783) (lf 6272559594774731063308) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 125906229502117) (lf 92368640737296) (lf 7010609518202224869418) (lf 125906229502117)) (node (lf 138551150149804) (lf 8855392010868080934952) (lf 138551150149804) (lf 138551150149804)) (node (lf 1007709) (lf 116012436684880) (lf 1007709) (lf 1007709)) (node (lf 139104664576181) (lf 103363488743436) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 7379454313395251101828) (lf 140204578824383) (lf 8707655917696434176020) (lf 7379454313395251101828)) (node (lf 130304007577771) (lf 116559507521576) (lf 130857722298476) (lf 130304007577771)) (node (lf 114912455598217) (lf 113262583201856) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693605) (lf 1044951124644003900) (lf 7315693605) (lf 7315693605))) (node (node (lf 44533509398543) (lf 3440961) (lf 936846589766008882) (lf 44533509398543)) (node (lf 62126769446929) (lf 113263388508236) (lf 62126769446929) (lf 62126769446929)) (node (lf 131405532717199) (lf 9150539933640156676168) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040960235) (lf 936836692550746120) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671579283) (lf 3539313) (lf 8707718976887310499876) (lf 10671579283)) (node (lf 12819292339) (lf 9298086841542593069086) (lf 12819292339) (lf 12819292339)) (node (lf 102762974726248130400632852) (lf 950349690858405902) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913457) (lf 1098966279404814348) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1384489) (lf 7527082309176361648144) (lf 134151828045866) (lf 1384489)) (node (lf 105565935550622) (lf 109962706092076) (lf 105565935550622) (lf 105565935550622)) (node (lf 2056403) (lf 950362886474530852) (lf 2056403) (lf 2056403)) (node (lf 2023543) (lf 738678309348737038) (lf 2023543) (lf 2023543)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 17114800375) (lf 855771899660582926) (lf 1161938600137375748)) (node (lf 57727649128487) (lf 9371756716550672252944) (lf 8560136023695180660784) (lf 57727649128487)) (node (lf 139650796011678) (lf 7527172396562072010796) (lf 139650796011678) (lf 139650796011678)) (node (lf 9224371956932425629850) (lf 950373881590972452) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1006739467) (lf 1148553160883421374) (lf 97866467393556) (lf 1006739467)) (node (lf 130304812884139) (lf 139649252048936) (lf 130304812884139) (lf 130304812884139)) (node (lf 128107132035209) (lf 138551351017536) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443580645) (lf 1098994320172548156) (lf 16443580645) (lf 16443580645))) (node (node (lf 10035244958226898321416) (lf 3178821) (lf 11946688562) (lf 10035244958226898321416)) (node (lf 106114751766673) (lf 139651667968076) (lf 106114751766673) (lf 106114751766673)) (node (lf 8781650092566125265038) (lf 9298167931624653324364) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943819) (lf 6272631650169745866760) (lf 16040943819) (lf 16040943819))) (node (node (lf 4093812749) (lf 3375481) (lf 114360215797796) (lf 4093812749)) (node (lf 12819292311) (lf 9298167906335885885470) (lf 12819292311) (lf 12819292311)) (node (lf 9003002018649834406084) (lf 950356287928270862) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129454063665) (lf 6936714439023520940044) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 2483200005) (lf 16712130805) (lf 6936768483318561112078) (lf 2483200005)) (node (lf 11879653541) (lf 7527136352371890192400) (lf 134152230699056) (lf 11879653541)) (node (lf 106115557105825) (lf 139650057355316) (lf 106115557105825) (lf 106115557105825)) (node (lf 16980353237) (lf 1044951123167608870) (lf 16980353237) (lf 16980353237))) (node (node (lf 3020038157) (lf 3326221) (lf 747687708834709540) (lf 3020038157)) (node (lf 8707709974640019669132) (lf 113261777895476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 123159530176596) (lf 1679437) (lf 1679437)) (node (lf 15638257831) (lf 1071979320014913604) (lf 15638257831) (lf 15638257831))) (node (node (lf 97317584773261) (lf 3408207) (lf 13154648132) (lf 97317584773261)) (node (lf 11289920813158069854226) (lf 136355548954736) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 62128917192781) (lf 1004396184519131144) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127639757) (lf 8560081958509419560968) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 105014166282391) (lf 3383707) (lf 7010564480006927826982) (lf 105014166282391)) (node (lf 16711590057) (lf 105564391079976) (lf 16711590057) (lf 16711590057)) (node (lf 1777863) (lf 950349691261059092) (lf 1777863) (lf 1777863)) (node (lf 1085498367919587536) (lf 7010528436916257636364) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 2617319431) (lf 2072701) (lf 738678309751390228) (lf 2617319431)) (node (lf 128654404575370) (lf 8855364976076177129488) (lf 8707800054874742849596) (lf 128654404575370)) (node (lf 1026937276964864197) (lf 8265069185507607035956) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1585320401457315920) (lf 14161362986) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 918828891447050372) (lf 3490079) (lf 936839992696242214) (lf 918828891447050372)) (node (lf 7449600043) (lf 139650191573046) (lf 7449600043) (lf 7449600043)) (node (lf 130305886871693) (lf 8265042170506912530496) (lf 130305886871693) (lf 130305886871693)) (node (lf 108807751488355205487591464) (lf 1071986467847127148) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 12013707411) (lf 3391835) (lf 8707610890496253411364) (lf 12013707411)) (node (lf 33538661720085) (lf 7600869293167915466782) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709085573265) (lf 950340894631034892) (lf 123709085573265) (lf 123709085573265)) (node (lf 9298240007368015970476) (lf 129751499767816) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1008911880453079184) (lf 123154966773776) (lf 6936768498711723900970) (lf 1008911880453079184)) (node (lf 68723570810925) (lf 9150449844055423057960) (lf 68723570810925) (lf 68723570810925)) (node (lf 8120901717) (lf 122606687879206) (lf 8120901717) (lf 8120901717)) (node (lf 68727597867093) (lf 96766418878476) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 9740205152082650513412) (lf 1139548161054703804) (lf 9002749779680795328532) (lf 9740205152082650513412)) (node (lf 59926672416805) (lf 123155906297886) (lf 127556503011396) (lf 59926672416805)) (node (lf 44535120437257) (lf 123157516910646) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925351) (lf 14161412144) (lf 1925351) (lf 1925351))) (node (node (lf 7600770206283894702214) (lf 3227955) (lf 855780696961564720) (lf 7600770206283894702214)) (node (lf 7583834161) (lf 131954281152576) (lf 7583834161) (lf 7583834161)) (node (lf 100949364644900102929465414) (lf 8855392024062220468288) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136904835670185) (lf 720654014831771656) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 116560313360516) (lf 3178861) (lf 96768029491236) (lf 116560313360516)) (node (lf 12148056213) (lf 123155906297886) (lf 12148056213) (lf 12148056213)) (node (lf 8855446076609906933904) (lf 1044951121422778380) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9372026984762366017742) (lf 738678309214519308) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1026919682631049348) (lf 8264898028930557345808) (lf 103365502009386) (lf 1026919682631049348)) (node (lf 4362592287) (lf 9372080988917983051816) (lf 4362592287) (lf 4362592287)) (node (lf 1007643) (lf 130856850292846) (lf 1007643) (lf 1007643)) (node (lf 136905641205941) (lf 114358605185036) (lf 136905641205941) (lf 136905641205941))))) (node (node (node (node (lf 1138823) (lf 16577880247) (lf 1098966279539032078) (lf 1138823)) (node (lf 57727112224777) (lf 7600878292670588829712) (lf 103365904662576) (lf 57727112224777)) (node (lf 175926223028284) (lf 100067638165556) (lf 175926223028284) (lf 175926223028284)) (node (lf 8389402717) (lf 1062972118612672548) (lf 8389402717) (lf 8389402717))) (node (node (lf 10403029131) (lf 3293443) (lf 8707709960891962720276) (lf 10403029131)) (node (lf 130304007577765) (lf 112161729380396) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560226109437932765320) (lf 136352864600136) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676933) (lf 1004417078864248894) (lf 15906676933) (lf 15906676933))) (node (node (lf 88520417992845) (lf 3293509) (lf 1062952876890751036) (lf 88520417992845)) (node (lf 132504104607913) (lf 136353267253326) (lf 132504104607913) (lf 132504104607913)) (node (lf 53331750412365) (lf 9298239993616737894484) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224444023324234301610) (lf 8707601867903835865096) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1279072875734843404) (lf 3506553) (lf 129753378816036) (lf 1279072875734843404)) (node (lf 105015642841255) (lf 9298275992726942973982) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002017000365523092) (lf 1004407180038225934) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488242360368) (lf 9002749775282748817420) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 10000343173) (lf 16712016089) (lf 97866064740366) (lf 10000343173)) (node (lf 15637749925) (lf 9150449830861283524624) (lf 7674701316454277955634) (lf 15637749925)) (node (lf 46734412161093) (lf 9298023803242437673012) (lf 46734412161093) (lf 46734412161093)) (node (lf 778319) (lf 1071979318001647654) (lf 778319) (lf 778319))) (node (node (lf 81000834017446539126980612) (lf 3178773) (lf 846766900637040676) (lf 81000834017446539126980612)) (node (lf 3288686607) (lf 136351522422836) (lf 3288686607) (lf 3288686607)) (node (lf 44535388872717) (lf 139652204838996) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 1044957723055947856) (lf 16577781927) (lf 16577781927))) (node (node (lf 114909770817673) (lf 3539279) (lf 13959954512) (lf 114909770817673)) (node (lf 100067639189650) (lf 139654620758136) (lf 100067639189650) (lf 100067639189650)) (node (lf 53331750363153) (lf 950363984107126792) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057823949) (lf 7674692286165279014920) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 8191075032088930599054) (lf 3506559) (lf 7010609516003201613862) (lf 8191075032088930599054)) (node (lf 136352328237236) (lf 116559507521576) (lf 136352328237236) (lf 136352328237236)) (node (lf 2023635) (lf 950357387842568212) (lf 2023635) (lf 2023635)) (node (lf 1085498367650955440) (lf 8781415867995595816972) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 11208302727) (lf 14020088513050675216444) (lf 801728704534691860) (lf 11208302727)) (node (lf 26941055131685) (lf 9298239956233342550032) (lf 8781695117560772362300) (lf 26941055131685)) (node (lf 1026937276964839556) (lf 9371900851529957670964) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 8302034753247350751392) (lf 950363986791481392) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 43432789811215) (lf 3227941) (lf 801734202898137130) (lf 43432789811215)) (node (lf 7449403407) (lf 1687630) (lf 7449403407) (lf 7449403407)) (node (lf 130306155323533) (lf 9371846814931498893376) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789404841) (lf 15839420524) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1220629) (lf 3440993) (lf 6936741473815424745508) (lf 1220629)) (node (lf 11363716799950764785684) (lf 9297969747952281223198) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 114912724066449) (lf 950350790235832332) (lf 114912724066449) (lf 114912724066449)) (node (lf 69826572574799) (lf 6493893502061884063756) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10773132750418941878276) (lf 139647641436176) (lf 8707655929791062081578) (lf 10773132750418941878276)) (node (lf 106115557138605) (lf 9298059825442386935848) (lf 106115557138605) (lf 106115557138605)) (node (lf 15101272277) (lf 116010423418930) (lf 15101272277) (lf 15101272277)) (node (lf 68727329169461) (lf 7010609501709550452748) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 110510650499207) (lf 1139544861982818492) (lf 91269397528596) (lf 110510650499207)) (node (lf 33538124849165) (lf 139648580960286) (lf 127557308317776) (lf 33538124849165)) (node (lf 99135164195684672269221896) (lf 139650191573046) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876069) (lf 1044951123972915250) (lf 1876069) (lf 1876069))) (node (node (lf 927828394254614662) (lf 3522869) (lf 1062946279820984368) (lf 927828394254614662)) (node (lf 62125695672361) (lf 112163608428616) (lf 62125695672361) (lf 62125695672361)) (node (lf 100949364644899552838074382) (lf 9298239982621621616704) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9150634525732254580904) (lf 6936642379230459625480) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12282159251) (lf 3342701) (lf 97867541135396) (lf 12282159251)) (node (lf 134702859460773) (lf 139648580960286) (lf 134702859460773) (lf 134702859460773)) (node (lf 1745107) (lf 1071979316256817164) (lf 1745107) (lf 1745107)) (node (lf 1144046262788341966) (lf 846764700271607820) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 100616656707719) (lf 6641602564839673528336) (lf 8707746001783609655338) (lf 100616656707719)) (node (lf 8523341879) (lf 7600869300864496861228) (lf 8523341879) (lf 8523341879)) (node (lf 1810635) (lf 1826976) (lf 1810635) (lf 1810635)) (node (lf 139104664330421) (lf 129751768203276) (lf 139104664330421) (lf 139104664330421))))) (node (node (node (node (lf 1089541) (lf 2039929) (lf 7010501416418004992014) (lf 1089541)) (node (lf 92919941079177) (lf 113259361976336) (lf 104465416306736) (lf 92919941079177)) (node (lf 12953575613) (lf 109963242962996) (lf 12953575613) (lf 12953575613)) (node (lf 761941) (lf 14161313828) (lf 761941) (lf 761941))) (node (node (lf 11476787339) (lf 3514795) (lf 7674728321559367811092) (lf 11476787339)) (node (lf 103915460010125) (lf 136350985551916) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 123158993305676) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 14161526846) (lf 15369543845) (lf 15369543845))) (node (node (lf 97316511015049) (lf 3424585) (lf 1062953976402378814) (lf 97316511015049)) (node (lf 1080969475564863656) (lf 131955623329876) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 62127843434569) (lf 950337595827666952) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722466349) (lf 8560036922513145774088) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10551960965571011592206) (lf 3375485) (lf 8560054953404329705510) (lf 10551960965571011592206)) (node (lf 12953510069) (lf 98967321215016) (lf 12953510069) (lf 12953510069)) (node (lf 974931) (lf 1044957718626762766) (lf 974931) (lf 974931)) (node (lf 132507192107185) (lf 6567788564747913576460) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 11074117765) (lf 8523833459) (lf 8560136005003482988558) (lf 11074117765)) (node (lf 128104984289417) (lf 7600959357463881646096) (lf 129754318340146) (lf 128104984289417)) (node (lf 11953940565910847266820) (lf 8265042163909842763828) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1827023) (lf 1004399485335765034) (lf 1827023) (lf 1827023))) (node (node (lf 95117487743109) (lf 3440925) (lf 1062939682751217700) (lf 95117487743109)) (node (lf 7449485351) (lf 109963377180726) (lf 7449485351) (lf 7449485351)) (node (lf 100344237589254090412032012) (lf 136355548954736) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642343) (lf 1098994321514725456) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7674566190327676371080) (lf 3391829) (lf 1099008062188847212) (lf 7674566190327676371080)) (node (lf 133053122240658) (lf 7600815249972386922526) (lf 133053122240658) (lf 133053122240658)) (node (lf 114912858317001) (lf 1044957718224109576) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057627309) (lf 103363220307976) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 8191210140077751713934) (lf 94567664025616) (lf 9002866883166711824422) (lf 8191210140077751713934)) (node (lf 1548349) (lf 138549740404776) (lf 1548349) (lf 1548349)) (node (lf 1826967) (lf 1062965520469164052) (lf 1826967) (lf 1826967)) (node (lf 16577896691) (lf 6936768482219049484300) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13355835527) (lf 139105067245805) (lf 1044923084413141012) (lf 13355835527)) (node (lf 33538124898341) (lf 98966650126366) (lf 9003074060844199149628) (lf 33538124898341)) (node (lf 15503794375) (lf 9372026952319524274228) (lf 15503794375) (lf 15503794375)) (node (lf 843877) (lf 950373882396278832) (lf 843877) (lf 843877))) (node (node (lf 5301854223) (lf 3162411) (lf 936842191719497770) (lf 5301854223)) (node (lf 3288703017) (lf 2031736) (lf 3288703017) (lf 3288703017)) (node (lf 130306960629901) (lf 9150503900445091135552) (lf 130306960629901) (lf 130306960629901)) (node (lf 136905372803301) (lf 15973736558) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10182981059645083369476) (lf 3539297) (lf 9002776810074652622884) (lf 10182981059645083369476)) (node (lf 12148170901) (lf 7379517371482252951582) (lf 12148170901) (lf 12148170901)) (node (lf 132506252353737) (lf 1004399483322499084) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523735119) (lf 8707502790911056789516) (lf 8523735119) (lf 8523735119))) (node (node (lf 99517413531813) (lf 9150296708473952649232) (lf 7674647268860702900266) (lf 99517413531813)) (node (lf 105565801316524) (lf 9371864816135868874792) (lf 105565801316524) (lf 105565801316524)) (node (lf 16711950553) (lf 116011228725310) (lf 16711950553) (lf 16711950553)) (node (lf 136905641320661) (lf 8707709956493916209164) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 110512261177481) (lf 14093884496544365527102) (lf 93468420816916) (lf 110512261177481)) (node (lf 97318390292645) (lf 109962437656616) (lf 134154378182736) (lf 97318390292645)) (node (lf 128107132035271) (lf 9372080996614564446262) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047258149) (lf 1004407183125233724) (lf 7047258149) (lf 7047258149))) (node (node (lf 44531361898509) (lf 3350935) (lf 846774597218435122) (lf 44531361898509)) (node (lf 35737416572945) (lf 136352864600136) (lf 35737416572945) (lf 35737416572945)) (node (lf 131405666967695) (lf 9150503904843137646664) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449976939) (lf 765699906710355976) (lf 7449976939) (lf 7449976939))) (node (node (lf 819742003734659206) (lf 3457393) (lf 9002857874867945439268) (lf 819742003734659206)) (node (lf 34638307680295) (lf 9371864810638310735902) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135043605) (lf 950340894765252622) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946257) (lf 1044923083876270092) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 126455112851590) (lf 98965710602256) (lf 9003074050948594499626) (lf 126455112851590)) (node (lf 140200686117047) (lf 9297969755648862617644) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056415) (lf 950356289404665892) (lf 2056415) (lf 2056415)) (node (lf 9150688575524852891828) (lf 6936642382528994508814) (lf 9150688575524852891828) (lf 9150688575524852891828))))) (node (node (node (node (lf 4630585349) (lf 13872496543863466164312) (lf 91268994875406) (lf 4630585349)) (node (lf 128104984289447) (lf 136349106503696) (lf 127555160834096) (lf 128104984289447)) (node (lf 12953575585) (lf 123157382692916) (lf 12953575585) (lf 12953575585)) (node (lf 15101305045) (lf 950362886608748582) (lf 15101305045) (lf 15101305045))) (node (node (lf 7453250302387237781643) (lf 3326217) (lf 9003074038853966594068) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 1474612) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980235) (lf 139651667968076) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 1044957722250641476) (lf 7449927719) (lf 7449927719))) (node (node (lf 114910844559503) (lf 3457357) (lf 936856485370658884) (lf 114910844559503)) (node (lf 8855301943827363070096) (lf 131956428636256) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 62127843434513) (lf 950349690455752712) (lf 62127843434513) (lf 62127843434513)) (node (lf 110016824868412175078228012) (lf 8560054936911655288840) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 86441664369572064459407374) (lf 3473789) (lf 7010555472807673069606) (lf 86441664369572064459407374)) (node (lf 16711688375) (lf 8855247895680004816936) (lf 16711688375) (lf 16711688375)) (node (lf 974871) (lf 1098994317085540366) (lf 974871) (lf 974871)) (node (lf 132507057856721) (lf 91268860657676) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 13221798021) (lf 16980599019) (lf 107761669537806) (lf 13221798021)) (node (lf 1342130966025822218) (lf 8855355968876922372112) (lf 104466221613116) (lf 1342130966025822218)) (node (lf 125908377215173) (lf 7600977391653600460852) (lf 125908377215173) (lf 125908377215173)) (node (lf 12986944728738600517712) (lf 1004417077522071594) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 774698310208405636) (lf 3359007) (lf 765703206855852070) (lf 774698310208405636)) (node (lf 4228210727) (lf 123157516910646) (lf 4228210727) (lf 4228210727)) (node (lf 100344827939109294114897932) (lf 139654620758136) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129453998121) (lf 1071984268823871592) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7674638256168252833928) (lf 3539285) (lf 6494001601647080685604) (lf 7674638256168252833928)) (node (lf 64325524299827) (lf 94568603549726) (lf 64325524299827) (lf 64325524299827)) (node (lf 123709085573321) (lf 1071979315988381704) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104127393965) (lf 8560226073697495678984) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 123708011454609) (lf 105562780467216) (lf 114360350015526) (lf 123708011454609)) (node (lf 4362575917) (lf 7600923341861002149928) (lf 4362575917) (lf 4362575917)) (node (lf 9076798002143725928598) (lf 14161182740) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16846315699) (lf 8560081960708442816524) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1122313) (lf 139104664527037) (lf 6493992585651732906004) (lf 1122313)) (node (lf 59927477723179) (lf 109961766567966) (lf 127556100358206) (lf 59927477723179)) (node (lf 1035941177416278150) (lf 109963377180726) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1594336947366314084) (lf 1062965522348212272) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 113809185431687) (lf 3244337) (lf 1098971778305130538) (lf 113809185431687)) (node (lf 4362477609) (lf 112163071557696) (lf 4362477609) (lf 4362477609)) (node (lf 8707854109071898132620) (lf 8855365002464456196160) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 128108474212521) (lf 6493884492663606050824) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 116558232961156) (lf 3178857) (lf 7010555471708161441828) (lf 116558232961156)) (node (lf 134702322573477) (lf 9297978755151535980574) (lf 134702322573477) (lf 134702322573477)) (node (lf 8855446076609906966728) (lf 950363984375562252) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192058063) (lf 6493920523659648335884) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 810742502202318980) (lf 7084306408210998558736) (lf 7231970447087142141994) (lf 810742502202318980)) (node (lf 1564735) (lf 9150666016837537234984) (lf 1564735) (lf 1564735)) (node (lf 761883) (lf 122609506451536) (lf 761883) (lf 761883)) (node (lf 139104933028069) (lf 8707718963693170966540) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 900812293645844612) (lf 140204310388927) (lf 96766955749396) (lf 900812293645844612)) (node (lf 103915460059301) (lf 123156577386536) (lf 134156257230956) (lf 103915460059301)) (node (lf 128107668906181) (lf 116561118134336) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564549) (lf 1062965523153518652) (lf 7852564549) (lf 7852564549))) (node (node (lf 26939175837705) (lf 3473729) (lf 1044932980823097394) (lf 26939175837705)) (node (lf 91882494649641645356941328) (lf 123158993305676) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 131405532684431) (lf 9298239987019668127816) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846266603) (lf 1071944681372106760) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671579275) (lf 3391859) (lf 8781505953182282924068) (lf 10671579275)) (node (lf 12282388647) (lf 9150539910550412492830) (lf 12282388647) (lf 12282388647)) (node (lf 102762974726246480931749908) (lf 1004392886386851854) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856716849) (lf 10738565132) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 26940786663461) (lf 7600869285471334072336) (lf 8707664940288851722288) (lf 26940786663461)) (node (lf 139650863194294) (lf 112161729380396) (lf 139650863194294) (lf 139650863194294)) (node (lf 1728667) (lf 1004406082002976804) (lf 1728667) (lf 1728667)) (node (lf 8523817079) (lf 747685508603494414) (lf 8523817079) (lf 8523817079)))))) (node (node (node (node (node (lf 1106053) (lf 16712130791) (lf 936836692953399310) (lf 1106053)) (node (lf 57727112241161) (lf 100065222246416) (lf 8707709976285125509168) (lf 57727112241161)) (node (lf 1581121) (lf 7822338316140471222316) (lf 1581121) (lf 1581121)) (node (lf 1810525) (lf 1044951123033391140) (lf 1810525) (lf 1810525))) (node (node (lf 2885787659) (lf 9408965512754617893054) (lf 7010609506107596963860) (lf 2885787659)) (node (lf 130303739125901) (lf 98967589650476) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906121) (lf 139650862661696) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241477) (lf 14161510460) (lf 15638241477) (lf 15638241477))) (node (node (lf 10035389090457605750796) (lf 3195205) (lf 855787294031331388) (lf 10035389090457605750796)) (node (lf 132504104607917) (lf 116562057658446) (lf 132504104607917) (lf 132504104607917)) (node (lf 8781650092016033906830) (lf 9298276018015710412876) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943787) (lf 6493992579054663139336) (lf 16040943787) (lf 16040943787))) (node (node (lf 1279055281267048460) (lf 3408249) (lf 8707908128071660404772) (lf 1279055281267048460)) (node (lf 16577454263) (lf 9371954882630858309662) (lf 16577454263) (lf 16577454263)) (node (lf 8117540287063797563540) (lf 1004399483456716814) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312605488510992432) (lf 7010501415318493364236) (lf 13577312605488510992432) (lf 13577312605488510992432)))) (node (node (node (lf 4630683653) (lf 16712130793) (lf 7010555459613533536270) (lf 4630683653)) (node (lf 97318121808009) (lf 7600923328666862616592) (lf 7010609522600271380530) (lf 97318121808009)) (node (lf 12953460897) (lf 7822284277342989189172) (lf 12953460897) (lf 12953460897)) (node (lf 16980353229) (lf 1062965521677123622) (lf 16980353229) (lf 16980353229))) (node (node (lf 5167521805) (lf 3375377) (lf 765702107344224292) (lf 5167521805)) (node (lf 8707709976289488437388) (lf 116560312827956) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551710789) (lf 131955623329876) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577847527) (lf 1098994320709419076) (lf 16577847527) (lf 16577847527))) (node (node (lf 114909770817677) (lf 3440975) (lf 1044949473497514064) (lf 114909770817677)) (node (lf 1378164161628233746) (lf 138554572243056) (lf 1378164161628233746) (lf 1378164161628233746)) (node (lf 53331750395921) (lf 950356287525617672) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127639725) (lf 8707655911099364409352) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 105014166282383) (lf 3408255) (lf 7674647266661679644710) (lf 105014166282383)) (node (lf 16711688361) (lf 109962437656616) (lf 16711688361) (lf 16711688361)) (node (lf 2023641) (lf 950350790772703252) (lf 2023641) (lf 2023641)) (node (lf 1085498367919587504) (lf 7231889365801174908940) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 4765048839) (lf 68727329366077) (lf 747685509006147604) (lf 4765048839)) (node (lf 128654404575370) (lf 9298086833846011674640) (lf 8781587031169715273788) (lf 128654404575370)) (node (lf 954875284611965060) (lf 9298086853637220974644) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 123709890896033) (lf 14966669354) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 918828891648401540) (lf 3522847) (lf 1071947981517602854) (lf 918828891648401540)) (node (lf 7449436175) (lf 1572928) (lf 7449436175) (lf 7449436175)) (node (lf 130306155323589) (lf 8855337980866691924032) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807751488355205353373736) (lf 1071986468652433516) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 12013723795) (lf 3318163) (lf 91270471270436) (lf 12013723795)) (node (lf 64325524299813) (lf 7822230222052832739358) (lf 64325524299813) (lf 64325524299813)) (node (lf 132505178595473) (lf 116009215295500) (lf 132505178595473) (lf 132505178595473)) (node (lf 9298226494919463764140) (lf 134149546344456) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 123158188531856) (lf 131951059927056) (lf 7010555475006696325162) (lf 123158188531856)) (node (lf 8389107765) (lf 9298023796645367906344) (lf 8389107765) (lf 8389107765)) (node (lf 6510288969) (lf 122606956314666) (lf 6510288969) (lf 6510288969)) (node (lf 68727597867061) (lf 6936777489418304241676) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 9740205152083120300038) (lf 1139548161054572732) (lf 90169885884436) (lf 9740205152083120300038)) (node (lf 33538393350157) (lf 131951999451166) (lf 129755526299716) (lf 33538393350157)) (node (lf 57729259970569) (lf 131953610063926) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990887) (lf 14966718512) (lf 1990887) (lf 1990887))) (node (node (lf 927820697673220230) (lf 3309875) (lf 882802294725836848) (lf 927820697673220230)) (node (lf 7583703057) (lf 136352327729216) (lf 7583703057) (lf 7583703057)) (node (lf 100948774286038799349235726) (lf 9150539929242110165056) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150666052579048063176) (lf 6493893499862860808200) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2080563219) (lf 3195245) (lf 6936777502612443775012) (lf 2080563219)) (node (lf 16443154597) (lf 131951999451166) (lf 16443154597) (lf 16443154597)) (node (lf 8855446076609772716176) (lf 1062965519932293132) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1144046262788374758) (lf 747685508469276684) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1368103) (lf 8855193839290336739344) (lf 8560145027595900534826) (lf 1368103)) (node (lf 8523358271) (lf 98967589650476) (lf 8523358271) (lf 8523358271)) (node (lf 104576584825608356753915930) (lf 134154579869812) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905641074869) (lf 127552744914956) (lf 136905641074869) (lf 136905641074869))))) (node (node (node (node (lf 1204359) (lf 17114783975) (lf 10738581518) (lf 1204359)) (node (lf 57727649128457) (lf 105562780467216) (lf 8560145030894435418160) (lf 57727649128457)) (node (lf 1441187619047702576) (lf 9297978767246163886132) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 794717) (lf 1071972720797663268) (lf 794717) (lf 794717))) (node (node (lf 11476770955) (lf 3318163) (lf 9002857866071852417044) (lf 11476770955)) (node (lf 103915728511117) (lf 113261241024556) (lf 103915728511117) (lf 103915728511117)) (node (lf 8560262138234951729288) (lf 138551887888456) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676901) (lf 1044957721847988286) (lf 15906676901) (lf 15906676901))) (node (node (lf 97316511015053) (lf 3342661) (lf 1071960076145508412) (lf 97316511015053)) (node (lf 132503030800529) (lf 138552290541646) (lf 132503030800529) (lf 132503030800529)) (node (lf 62127843434573) (lf 9298276037806919712880) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941613) (lf 6272640657369000624136) (lf 1941613) (lf 1941613))) (node (node (lf 10478164998019837231116) (lf 3539321) (lf 130852890460196) (lf 10478164998019837231116)) (node (lf 105015642742935) (lf 9372062969021915398174) (lf 105015642742935) (lf 105015642742935)) (node (lf 729159) (lf 950367283044712462) (lf 729159) (lf 729159)) (node (lf 13577312604388730732592) (lf 90169349013516) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 11074084997) (lf 1121531563521933528) (lf 7010609502809062080526) (lf 11074084997)) (node (lf 128104447385737) (lf 9298023783451228373008) (lf 8707718984583891894322) (lf 128104447385737)) (node (lf 46734143692805) (lf 7527172400960118521908) (lf 46734143692805) (lf 46734143692805)) (node (lf 1040479) (lf 1098994318696153126) (lf 1040479) (lf 1040479))) (node (node (lf 95117487743115) (lf 3293461) (lf 855774099891798052) (lf 95117487743115)) (node (lf 7449485355) (lf 138550545711156) (lf 7449485355) (lf 7449485355)) (node (lf 59928820162573) (lf 131956428636256) (lf 59928820162573) (lf 59928820162573)) (node (lf 15503777959) (lf 1062965524495695952) (lf 15503777959) (lf 15503777959))) (node (node (lf 114910844559497) (lf 3244369) (lf 1071984265401319528) (lf 114910844559497)) (node (lf 133053122248883) (lf 139654889193596) (lf 133053122248883) (lf 133053122248883)) (node (lf 62127843385361) (lf 1004407179635572744) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057823917) (lf 8560136001704948105224) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 8191210140627843104918) (lf 3539327) (lf 8560136018197622521894) (lf 8191210140627843104918)) (node (lf 136351657132200) (lf 123156577386536) (lf 136351657132200) (lf 136351657132200)) (node (lf 1728663) (lf 950362885400789012) (lf 1728663) (lf 1728663)) (node (lf 1085497268139327664) (lf 9002776796880513089548) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 13355786375) (lf 14020088513050138345532) (lf 846764700808478740) (lf 13355786375)) (node (lf 33538393350187) (lf 9298275985030361579536) (lf 9003056046445689634876) (lf 33538393350187)) (node (lf 1630279) (lf 9371954894725486215220) (lf 1630279) (lf 1630279)) (node (lf 1013431976714764448) (lf 1004407182319927344) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 5301739535) (lf 3309861) (lf 846770199171924010) (lf 5301739535)) (node (lf 7449600015) (lf 1736788) (lf 7449600015) (lf 7449600015)) (node (lf 130306960629957) (lf 7600977398250670227520) (lf 130306960629957) (lf 130306960629957)) (node (lf 136904835915977) (lf 15839518828) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5704425491) (lf 3473761) (lf 7010528450110397169700) (lf 5704425491)) (node (lf 11363716799950764670996) (lf 9371756724247253647390) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 132506252353741) (lf 1004393985764278284) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523751535) (lf 6936615359831718608908) (lf 8523751535) (lf 8523751535))) (node (node (lf 10773348927599370633253) (lf 6198817656675055681552) (lf 9002803834970951778346) (lf 10773348927599370633253)) (node (lf 139101174472885) (lf 8265060171711282511912) (lf 139101174472885) (lf 139101174472885)) (node (lf 14564368585) (lf 122607493185586) (lf 14564368585) (lf 14564368585)) (node (lf 112434528969722038816768052) (lf 7231970430594467725324) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 110512261111943) (lf 2089087) (lf 6494019607249497178132) (lf 110512261111943)) (node (lf 59927477723173) (lf 98967321215016) (lf 8781713142954398154832) (lf 59927477723173)) (node (lf 99135754527527676485877768) (lf 8265060179407863906358) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315726437) (lf 1062965522482430002) (lf 7315726437) (lf 7315726437))) (node (node (lf 1187857) (lf 3424567) (lf 1071953479075741744) (lf 1187857)) (node (lf 35737416605713) (lf 113263120072776) (lf 35737416605713) (lf 35737416605713)) (node (lf 131405666967755) (lf 9298276011418640646208) (lf 131405666967755) (lf 131405666967755)) (node (lf 9150666052579047833768) (lf 8559955857719852957704) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10671546503) (lf 3285391) (lf 7010609514903689986084) (lf 10671546503)) (node (lf 134702322458773) (lf 7379562407478526738462) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990867) (lf 1098994316951322636) (lf 1990867) (lf 1990867)) (node (lf 1144045712696983758) (lf 855771899526365196) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 127005875314855) (lf 94567664025616) (lf 107763548586026) (lf 127005875314855)) (node (lf 69823216672799) (lf 7822230229749414133804) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056413) (lf 950350791846445092) (lf 2056413) (lf 2056413)) (node (lf 9298276040563618513108) (lf 130851279847436) (lf 9298276040563618513108) (lf 9298276040563618513108))))) (node (node (node (node (lf 872488965) (lf 13872496543863466164312) (lf 8707601871202370748430) (lf 872488965)) (node (lf 128104447402149) (lf 116557896908816) (lf 8707746005082144538672) (lf 128104447402149)) (node (lf 106115691421873) (lf 112162266251316) (lf 106115691421873) (lf 106115691421873)) (node (lf 8389369933) (lf 14966620196) (lf 8389369933) (lf 8389369933))) (node (node (lf 13624270987) (lf 3211529) (lf 107762072190996) (lf 13624270987)) (node (lf 130304812884133) (lf 138550008840236) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302231115) (lf 131955086458956) (lf 5302231115) (lf 5302231115)) (node (lf 1892455) (lf 14966833214) (lf 1892455) (lf 1892455))) (node (node (lf 114908697059465) (lf 3457353) (lf 1071961175657136190) (lf 114908697059465)) (node (lf 1080961228892078224) (lf 136353669906516) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 44535523123217) (lf 1004380791356112904) (lf 44535523123217) (lf 44535523123217)) (node (lf 68726792233005) (lf 6494019600652427411464) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10551960982613777399830) (lf 3391869) (lf 8707628905994274553894) (lf 10551960982613777399830)) (node (lf 12282405033) (lf 7379508369780556333096) (lf 12282405033) (lf 12282405033)) (node (lf 778263) (lf 1062965520066510862) (lf 778263) (lf 778263)) (node (lf 132507192074449) (lf 6936723446222775697420) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 13221601413) (lf 8523833451) (lf 8707709957593427836942) (lf 13221601413)) (node (lf 15637749897) (lf 8855337954478412857360) (lf 134152364916786) (lf 15637749897)) (node (lf 11953940565911115702276) (lf 8855337974269622157364) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 2089183) (lf 1004406082405629994) (lf 2089183) (lf 2089183))) (node (node (lf 112709673787525) (lf 3473693) (lf 1071946882005975076) (lf 112709673787525)) (node (lf 4228259855) (lf 112162400469046) (lf 4228259855) (lf 4228259855)) (node (lf 100344827885064449117683724) (lf 138554572243056) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 66528037642341) (lf 14161674320) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7674638247921714299016) (lf 3424597) (lf 15839002732) (lf 7674638247921714299016)) (node (lf 1482805) (lf 8855193846986918133790) (lf 1482805) (lf 1482805)) (node (lf 123709085573325) (lf 1062965519663857672) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104127590605) (lf 8781505937789120135176) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 106113677910161) (lf 98965710602256) (lf 104464745218086) (lf 106113677910161)) (node (lf 35738221977645) (lf 139649252048936) (lf 35738221977645) (lf 35738221977645)) (node (lf 2023623) (lf 1062972117538930708) (lf 2023623) (lf 2023623)) (node (lf 16846332147) (lf 7010555458514021908492) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 11208417415) (lf 139105067245757) (lf 1098966279941685268) (lf 11208417415)) (node (lf 24741897609229) (lf 100066161770526) (lf 129754989428796) (lf 24741897609229)) (node (lf 13490512007) (lf 9298276004821570879540) (lf 13490512007) (lf 13490512007)) (node (lf 876645) (lf 1004417077924724784) (lf 876645) (lf 876645))) (node (node (lf 87420906365067) (lf 3244331) (lf 1044928582776586282) (lf 87420906365067)) (node (lf 4362477613) (lf 2064508) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898132676) (lf 9298077853035035983936) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789388457) (lf 16376291444) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 117110136283283) (lf 3162467) (lf 93469494558756) (lf 117110136283283)) (node (lf 16443154611) (lf 7527091324072197799966) (lf 16443154611) (lf 16443154611)) (node (lf 123709085524113) (lf 950357387305697292) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203907735787) (lf 78074720927756) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 125905692598437) (lf 9297870661063897497616) (lf 8707664936990316838954) (lf 125905692598437)) (node (lf 138551351550132) (lf 8855364989270316662824) (lf 138551351550132) (lf 138551351550132)) (node (lf 16711885001) (lf 122608298491966) (lf 16711885001) (lf 16711885001)) (node (lf 136905641320629) (lf 8781496932788888633356) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 756683911430455428) (lf 14093884494345342271550) (lf 6936768486617095995412) (lf 756683911430455428)) (node (lf 103915728511147) (lf 112161460944936) (lf 129757942218856) (lf 103915728511147)) (node (lf 128106595147913) (lf 109964048269376) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852630117) (lf 950367286131720252) (lf 7852630117) (lf 7852630117))) (node (node (lf 26939175854089) (lf 3375425) (lf 855781796473192498) (lf 26939175854089)) (node (lf 62126769446953) (lf 138551887888456) (lf 62126769446953) (lf 62126769446953)) (node (lf 131405532717255) (lf 8855365006862502707272) (lf 131405532717255) (lf 131405532717255)) (node (lf 7315742763) (lf 792721504474628104) (lf 7315742763) (lf 7315742763))) (node (node (lf 1269787) (lf 3482023) (lf 103365099356196) (lf 1269787)) (node (lf 11437512784544503578646) (lf 8855364983772758523934) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974726248130400632900) (lf 116009215311886) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946225) (lf 1062937482385784844) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1035927981128999046) (lf 7084360451406527102992) (lf 129753781469226) (lf 1035927981128999046)) (node (lf 140200686117023) (lf 100067101294636) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826971) (lf 1004399484933111844) (lf 1826971) (lf 1826971)) (node (lf 9298262528114529304756) (lf 9002677718788222386190) (lf 9298262528114529304756) (lf 9298262528114529304756))))) (node (node (node (node (lf 1409392645) (lf 1693419988264484952) (lf 6936741461720796839950) (lf 1409392645)) (node (lf 11342766217) (lf 138548129792016) (lf 9003074054247129382960) (lf 11342766217)) (node (lf 106115691323553) (lf 131953475846196) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101305037) (lf 1004407181648838694) (lf 15101305037) (lf 15101305037))) (node (node (lf 1155085) (lf 3195149) (lf 129752305074196) (lf 1155085)) (node (lf 8707709976289488486564) (lf 105565196386356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772278987) (lf 131955220676686) (lf 15772278987) (lf 15772278987)) (node (lf 16040927463) (lf 1062965523690389572) (lf 16040927463) (lf 16040927463))) (node (node (lf 88520417976457) (lf 3490125) (lf 1062957274937262148) (lf 88520417976457)) (node (lf 1466419) (lf 136354475212896) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 1004392885984198664) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091627) (lf 8781415865796572561416) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 88521357615247) (lf 3506557) (lf 8560081975002093977638) (lf 88521357615247)) (node (lf 16711606441) (lf 9150395800859894513704) (lf 16711606441) (lf 16711606441)) (node (lf 103367511432038938879508502) (lf 14161133582) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507057856689) (lf 6494019602851450667020) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 7231862348606289805445) (lf 17114816755) (lf 114358739402766) (lf 7231862348606289805445)) (node (lf 129204227498123) (lf 9150503874056812068880) (lf 8707746011679214305340) (lf 129204227498123)) (node (lf 117111478853765) (lf 8265060178308352278580) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600517712) (lf 1062972119015325738) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 918813498284261508) (lf 3408159) (lf 792724804620124198) (lf 918813498284261508)) (node (lf 2886000655) (lf 131953610063926) (lf 2886000655) (lf 2886000655)) (node (lf 130306155323595) (lf 139654889193596) (lf 130306155323595) (lf 130306155323595)) (node (lf 66527500509225) (lf 1071984269629177960) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3422724115) (lf 3359063) (lf 7010510435711887654948) (lf 3422724115)) (node (lf 29140480991253) (lf 9371720695450234617886) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178595529) (lf 1098994316682887176) (lf 132505178595529) (lf 132505178595529)) (node (lf 9298240007368016167116) (lf 114358336749576) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 105563922088080) (lf 109960827043856) (lf 127554489745446) (lf 105563922088080)) (node (lf 68723839311917) (lf 7822284270745919422504) (lf 68723839311917) (lf 68723839311917)) (node (lf 1777753) (lf 116009483894820) (lf 1777753) (lf 1777753)) (node (lf 9224480056519836713138) (lf 8707655913298387664908) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 40134926016521) (lf 139104664395965) (lf 6567779561946705330196) (lf 40134926016521)) (node (lf 59926403964941) (lf 112160789856286) (lf 129755123646526) (lf 59926403964941)) (node (lf 1646665) (lf 112162400469046) (lf 1646665) (lf 1646665)) (node (lf 1892581) (lf 1062972119417978928) (lf 1892581) (lf 1892581))) (node (node (lf 113810124972175) (lf 3309873) (lf 11409817642) (lf 113810124972175)) (node (lf 3288670225) (lf 113262583201856) (lf 3288670225) (lf 3288670225)) (node (lf 8707854107422429315212) (lf 9298086860234290741312) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803273) (lf 6936606350433440595976) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 116560313360530) (lf 3211625) (lf 8560081973902582349860) (lf 116560313360530)) (node (lf 12685058213) (lf 105563719991326) (lf 12685058213) (lf 12685058213)) (node (lf 8265082710607389065360) (lf 1004407179904008204) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140203907735759) (lf 6936642381429482881036) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1026919682631073957) (lf 7379454313390888255504) (lf 8560136020396645777450) (lf 1026919682631073957)) (node (lf 4362592311) (lf 9298239969427482083368) (lf 4362592311) (lf 4362592311)) (node (lf 680011) (lf 127557510103144) (lf 680011) (lf 680011)) (node (lf 139104933028053) (lf 104463000387596) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 900812294115631238) (lf 1148555360443678942) (lf 6936777493816350752788) (lf 900812294115631238)) (node (lf 95119232770189) (lf 131952670539816) (lf 134156391448686) (lf 95119232770189)) (node (lf 128106595131529) (lf 123158187999296) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564517) (lf 1062972120223285308) (lf 7852564517) (lf 7852564517))) (node (node (lf 44531361882121) (lf 3506497) (lf 1062947379332612146) (lf 44531361882121)) (node (lf 106114751766697) (lf 131955086458956) (lf 106114751766697) (lf 106114751766697)) (node (lf 8781650092566125297862) (lf 9298276015816687157320) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726091) (lf 1098966279136378888) (lf 15906726091) (lf 15906726091))) (node (node (lf 86871821664394) (lf 3277173) (lf 104464611000356) (lf 86871821664394)) (node (lf 12282388631) (lf 9298113863140357341214) (lf 12282388631) (lf 12282388631)) (node (lf 134704738771093) (lf 950350790370050062) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129722695761) (lf 6272631652368769122316) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 22542605918217) (lf 8855247882485865283600) (lf 7010609521500759752752) (lf 22542605918217)) (node (lf 1144019871287656606) (lf 123156845821996) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2056395) (lf 950363985986175012) (lf 2056395) (lf 2056395)) (node (lf 8121147447) (lf 765699907113009166) (lf 8121147447) (lf 8121147447)))))))
set_option maxRecDepth 524288 in
private def p38821 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f929f5c9a512914ece31793b2a7d318e41f993e782e206ba9f2c641129226949d9c8bd13464eca9dac61b27694f3631993cca7c705f406b81aca7c34a2c20693df92a24f764a988fea7b725249ecc9a513454f5e313873110d14f561e09390a7a718bc40083e310e54f46317880107de21ca9dac3e927694f3e36f87aca79b174430e864ea79721cc9e4c9a3134a23dc20653c790020f8c9dc53af8c664eba9e2c2e5081d4f0e2298490a7834ad442653bf9332265a9dec99b126e15ea49ac935122726644894937931624da9ddc5690b8215ec363928aa77318bc419939110e64ede4cb8999134d4ed631788332722265c4cc88bf134e4ece0cb859d10e54ec649a8999117d4ebe2ea939e916b15ec49b898b116a062a9d6c69f10fd4eae4268641256b4ad44cb53a9900a18dc364866b10821d5c43f53a78ada1f8c960866aa74b1f0442653a38fa61f7433553a192a62312459c99911654e7e310864ea73b25444a9898ca7370f849499399881a4e5e45e9395934a23da9c9c637100a22029c8c83310994e3e17290f2a71b05e4949818b271722f49c4c9a511611d263198748a70f05f40d75385805207429c1c6230872161a955c4a125554e060478cf68d5f1abc35685bca6ff1c1c3b3537d90222202997c6af265d26064c0838b26a716f43579352930307cc1d5880713014dee334814906654de63329377809a07d29bac03301894dce04780bca6e3238c464536f8d061ba29b6c68725961bb29b5c6830e85091e0478283048d4da608780bca6cf1c040478287048d4c0e98188caa6cb21743458746a6c7026430240c78622030e0618009018d4d862eb85bc89c31aac38384e103f14d7e3808242a6bb1e7c34186a5043a1ba29adc6910fe14d66352821d26094b6e2d285a725b54d5e34f8766a6ab18742c4535380b207d29a8c09504894d3e2588436a69b001c071490d928e243226ac4c509aa18129a5c145269300cc0ad534784f24d160478240a6871bdc38e534188360c6a99fc279048d4c463b99310a67b115c009533b8aea10d299cc6650cd207e40078334a66f003400881f90cce0cd299ac67f068e073a999c5cf0b794cc63c886eaa65f01640fb49818d5e16f2449c89313014cb637d8740913f264c44f532b8c4e219a994c3f50ecd22264448004a64f014c122866503f14c963478740a64706ac07153218d324c7e3bd86c0a63b1c24302531b930625a298cc4d308994c5e33e8575086d4c5601c836b03c9130e26784c30c0922b645688e39322238a989c5ff09b94c4637a86990e3221b632e89651322255a432c8650bde21b2987c0590b794c3634f86eaa6171a7c3745309886e1f444bfc90b12df25bc4bf5307806a0a540ee530580a607d2981c99311b54c060f881f3001a1994124496d912625b2469c99111a533c604384b119e208f297fc03d0d2a078a97ec677004612c421b87cd0e394bee02a84fd25f31aa422e46ff8dfa1bfc30252e984224bdc0f0865f0cc24ba297bc007001207d497ac66504894bce3808244a5e304fc19052ef807a1a5422452ed807a22be34a844a911f223c45748d593222352975c7010e854ba60fa84e1801a091226dc4e10bda136a973c49d09b949fe4b588a3928e228a79bc98312113ca601e869503c13c8e4b488cd9306233278fc67b004a074a78dc70b0136091a681c7b9066533de383824499e31c6c527c8d5132225923a4c61d0b9a19323a2c7450cc21d22524c8a7148b269445e4a378d1a218a075c59f1182262c4a040e981d200340754a35946a340c78d85210a16291251aca491e3628dc2878a3494932924679851119ed2926294851d19e128065008a490f9a293a681c52f0a46145c6814f179e2e49e278dca3b147a14545194bdd97be2f743e28bda9e2f49f43b9927e9e273c4c78b8f23058a3ca278bc2af05563cda789cf171e3e0ae478d4f0f9e263c3c78b82b11e353c4e9738f1305563c42973c2bd05523c8a972c66b0eba1d0a971c0950e020922970c6ab0df61dba96fc7fd103e4b762088989131623ea96dc6330c9221fc2ff84fe922f25dc48b52d98c66174c2ab864ca5af297453386b914d14b5600386f18d22112a377c6f10cbe1bba969c6330ada17342de4f0b840a07f478552d18c66175432752cf8c6614dc24c8500a55b18d495652cd811e09e405e52cb88fa11cc2de52c98e0e1da2729ce531ca216f26aecd5d1abe16f2963c70904894b169608764a5874a740da849382fa004a246c4930b4a123295fc0cb257d4b0638287030c09141e24f86050e06141a95fc0cf14c11b1e4a586c5933224d232ac6c70caa1b1295ec17d01394aee49b898b11694ae630781890c7e4ade45992b59332252a959c49709694ac6858822521cd24ae7b282251ed5225644a892aa55f174c319853d255617b432545978b3a165c43945358c6a114c24c85350a014ab62298504a557114c319853d0a014aa631985490c3e192a953c49909ad4a963de83328edb1c1c124476b8eda19943b552a390e64a86462895313594a7e04c8246a53b05ac0bd81b4a5371a1437352998e4a4a5e39b866aa52b0ef45ff52938c6205e494752918e4e1ce4335528f87c24a1a946c7790eea492a945c62b0b8218243205289835e05ec0ad528782d2065a942c60b0a4e12d2941c08d01221812940c033017d) (ReplayFast.packedGroup 6 0x1aac96447bf8ade1efa0a5c5710295194631986508c9f18cc327464d8c661932325c6330c9516362b6858c8b0f15b42c3458b8ada162a280c6350a01194e31986528a0718d428144ff8c6a13fa282c6350a09221e31b888690ff18dc43f48838c6e220a0d9c639036506b631c81ac835f18e40d741b18c7206c2440c6371101221631b8884aa1f174ca87552f90724e4aa96c3f528dd4f7640593dca5d309d497452a98ba64aa294ec639253906d631c81b4aa5711542de55298a4a1c44938552788a615042485525801e0582a91c49909b954862eb951f8dbe20baa30d46110355476096807ea75b203c9d6551b8fd21f649f6551990724df2a8bc71f28bd545631a84530b794f8e31c93e2aa2711dc2de55118aea398a9dec7cd2779543e319861f0a92193298dc6330bae15543294909a6362422a86c7cd29f9542e0bc9422aa13267c48fc953123d4ef62b4861b078e4ef2a1bc93b133d244e319943688db1144959846d1226246aa83c6890dd54ef642681532779541649a846aaa07519440e550181ae036c00954ff891a122c34286a30dd122f64d288bd289953f630d83c7298519063158640a9f71ffc40d4997932e2132a7cc4990c3e14dc26b54f7930e205a3c4c82f10c61acc3878788a9eb0d841d454f390620f8c9e99395082153c60a6940ca9df20f441d866a922b262c48a54eb8e5653aaa04c2dd0c5a502245dc903117553b63109444a9d71c7c33554e985ba0f7c20854e78c42516aa04c0d5281153961b083d4a9c7207c4c289a3934a18bc4d18872a9c318cc9cf48e593062392a6fd39d103d4f969f285930b224a8aa22c63303725112a6ec6370ebe21fc441881107f5504631c84530a825042a6dc2df03d242fa9bec63907f24df2a6cc6390ebe037c43f85b72871244624b850d0b9218ac35f842d08a211ac27389231221535e05b80128af315a42bc54d5814e06322c2c5271fc910f62c2940b087a1d0aa69c6330c9e192ca68c55b037d042602f8108a8db18c4a3654cf8c62104447b88fb134a262c45e8989032e167440f54cd916623e2477c8c1131623bca4654cb8df6517aa64c6bb2439531e49188a68b1317442c448b58c2a22d2a62c2f70821530e0a988b4a983054c0c554bf86860cf40c5488d800a251c44654bd8d0619aaa4dc3e5293552ee0a6818aa50f18c41f79286a89b18c4a26493b92a624eaa5cc6ef226122ae48188aa9247269449154b785ee0bd44f854b5805602f2a59c62f0ffa52caa58d4b10f1952ce3a7878d10ee52c69ec8970a95f20bc9ee93a8a95b17942ed818aa79f1d2c9e745898ada1622a55c5930b220de2a54c5690b8a054c3e586150af5502e2b6940aa94f029c2888106a70715b49c154a592aa528e4808412a9430b74a4fc3df08155276315944927be51daa4dc2dd28b925d64bb8974a933189c3988862a92f181443194350e62128a8dac8070d9220ba8d2d1a5236a0d0489f54958b7a20bc36f845ca927189c431545d8c5651722c4c7df0b11524647b8410a91f189c43448d992062362a46c1e906f1522e29f92aca8bb5174a24548985ba10429ccc631273151ce3fe883307ce4f2a4cbd473132d521e31882e301965026a04840ea90b4efc47c52a38c5e4a8aa41d46510354f2e31793caa9031f04433547f90664eaa0abc15902ae004a9d5c3c70f8e4eaaa3ec62510d551ee24c8604a8f31f64335547787721032a23c62b0c1a20cca23547582a618543e588b4a8e726644c354719172254c4cf52a3a546065aa37c81128ab18dca2a546d832e4e5e9cb8410a8d74e5420753e78be217a49f3546987ca1032a33c633288951963628986a7731ff49dc53ab8c56172430693aaa8c715a42168576a8c34f644c2493f934a24fc2cf545f9016203c335545da7be10429e8c5e527a1516e31985550ba6192a480c903120151664d5892992ee24a2a2bc7310aa61372a2ac8391101514e3f6862510cd51461ef840ca89f029c7be54238c620fbca11544d87d64a1aa25c0a71eed51262e4860f0c81511e43993db0c8151162ad8650a887172ca20c6b9103d18f62e3852b0c7950fe06f8534a87b1a94375543b8ed63792a1cc5470a0950de30f854f0c9550d638f883d10c54ece34481dea713062c9c493b2a86718e41f993e9270e05ec00954239066508c94354318b8e14b431f45898c4a16229fcc9a513464f4a4a8c8f711fe26944a988bd12a24fe40cb542f8e9e1e329aac56d26a9231e48188c6a85b187c2a8864ca857180c4335429868e45b2a13c98b11dd509640388030cd5508e95093d0a7334e640cb542190660f049e4541f91ee23fc4d28953117a25440cb85dd0c814f261f193c927a54e569ca89a2a83b0d0485d541b8c6e0fdc0d7860311014fae9f588bca83313d43b45417908220fc33554158066056ca09c01101894f762b7883f0f7d231646293dd081d504606f8500a81f15b43118588a81b15b42c4540b88721612a04c8ff27420662a03c2e5082550162b68584a807254c4a84081828a0cb203fc07f000e0202a00c62110cd4ea636a93a8a6631a7c3419330a7ff0b8c20553fd8c62032c0cd53fb8186029c7ed53f98b2619029fbc2e524194fd61cc83faa7e71f5c3f2866aa7e30b9420853ef900a18dc3e987dd10724fba45ac56911694fbe43f93ed8eae1d6c33553e58c5e)) (q (ReplayFast.packedGroup 6 0x1d3c8504005814e0284219890f00095a3e01a80bca85f0b9ca17568d80de004a993c095264d5a2e3418864ad1320cc9de56878cba2412b42c8bd12914c963809324ad070fc46015681ab9613aab3fc5ed0c9559f60478244acf756c44a456798a72140ab3bc03108994ff61f893fcaceb182431f56738ebe13fab38d3eb251559be9508876acdb1074a97566b8d3e505a478c8f1284e4e849e8c9a927a159a601a81e4accf1ff440d56658cc2091236ec6d30dba19aab31c68b0fe95986345965f8df619aab2ec8410ed157f606695fd09d1596e0f0800703e9596648788d0acaf48642ba907cacab1d8c3b0866aaca71a3422456518ffe2072a40c3b52901593e0a98978ac8321fc440874b07ba5904275528782f24a1ab26c7452219592e0bc8196ac9311742de564782a64242abac5772aea12f2b22c611256655d42bb5643923e26b2b20c92d118e0662b1fc7f32c7b1f340a9963b878e423ab00c8b1148a248c0cad601032958e60658198ac6f199c3f856358d221112b19d621256e1902b18c98d2c5f500c320562d9bda16f2b15c7310e561122b14c08b0179589e4a2881aac4b114c27f556b91664efcab556238bc212e2b10c1790315587ea018642ac3b1d7c43f55178e56545ab0dc7310aa61ebab0cc037088d1bc601b86f0ac2f1144a9f56158c12170428f842d2ae555e6abc857aac27112c34684dcac23014c0fc52a78a724a9ab07c10d0a0158369f5863eac1721b438e56099072581e402887eac0b18e42db85ab110e068430256038db619aa893c6950899431689390c5040242cab00c59b09cd57fe3a684eb09d2166cafec5e3032957ee2298562abf31bec3a153bb8b9a4eeaafbc5d30aaa194aafac42b0f825012af9c8b3031157c630f92d0ab7b029cade55ef87f206baaf6c929135621daaf5c69f0ed157a6a41857aabcf00dc22455e589ca516443855e38d8a15eaaf0c5bb035d577e215814d0b0d57762ff84deabb707bc40986b0abb303240da55d7923a22daaeac6e50db61122ae9c04900f1571e41987fd2b8d574603c95cf801e056aae6c88110fe0f743a5819b09d2572e49488c2ab93167440d55c78e9a21c2ae2c0310056136aae1c5ff09ba570626b8037089556fe310864aab7b1864459891b031256ee2f184b4ab7300cc05e55b7a9521f2ca414329901a0ca43df55b58bc221c2ad9c5e510e556c652293d927a34f4494355af893e1d6427f55ad8dea19bc361871b2b57251c4af55a98d661ea2ad3c8332b4b1ff443855a38022056aad0c6852536567e33387ee926b24d42bb559d812a33daacdc7fd10e556663aa8876a9e31f04a785597a58213ec251559588a61402ac9d1b529de219aac8c7fd288d563e22884e6ab1b1b044a0c94112bd562e0188446ab131a2c3a0558789361812ac2c08b01894c260b99308ab071754325558190662122abfc6090f8a4a2c3638576aafb2164302557b929229140ca552780ea175c3729526aaf31b144a58640aaef10b42bc84b32aeb247449c55738af21b14a82c94b0c7d25e6308842d2a0a15e244ac89512f155c60b58012aadf1ff4ab6c83310e555aea56884ca0a710b482955698d221122ab3c49909fd1fe631086508fe71fe433187f2aacb1754329530383a24c0c17e5563892e139aab0c63f0d8e15eaaafc6ab03f155769608768aab71c3c4325559911a250aaabd371064955563a78876aaa7204444055518ba6192aaa7c6870891551eaa38816aa9b18742e6864aaa9700f434a81e4aa934e7431655478b3211aaaa2ca45129218b2aa1c75f2a8320e443f551baa3621faa9fc49709c954f6a02940d02b21122a9dc5e1109d54e601d8448a9bb1d3c43854c38e9e0fb443b54b7897e1812a24c61f0c9550e63a684e4a8671b9424654318d0e1112a0fd2b90f594f562298488a777187432753b5805a00c42c353a7809e16f29c2c44128094d3e0a6858aa61305b400952e5896613944918918a5871f549d3443d8ada10f295cc6fb25c933c633c8cf0a5135364a6e4f0b8c2a530a4d2c17128652666315941e92a318ac4a849938cfa4c224c8c6392585262e31592b8931318e4944498385ee53224bec609277525de1e093b48a0f18d4283496785d252da4b1c6352871256e315943092b31a049c249578c364f524a9c62b2891240e33c934e8c8b080c78541998c620662316c62b0c89139e31684e68af715a42bd45778ad215da2bec5690af9190e315864290e718bc439419d8c6206720cac6310329066e318819a90eb18bc43a48718c5e21c243cc62f10f113b631684ec89d718b427544e58c5a1392274c62d09d123b648188ec9173254c45c488b9306222a44cc983113125064c98940920f264c48348cb9326232a4a3c99312cd24764bb891c8b3f262c2cf4945931626223d9c9990f6522464cc88909237266448d45e7934a179a47ac8f512c5243e47a890e9263251c498489b928e226a32ec9910cb922264c888888f6725f43d9465d92ae19724a1c95b0cb925064ac865c8bcf250c2f34891928a179a2cfc9410b3d001644880049117222c002463d8c5618f2a9bc169032f18c40cb463f8c5618faa9ac3570f72051c1bf8330a817173c311940a90ef18bc43b528f8c624a3a9d6c637275950b6319942ca70f18e49c35533837a519a9cfc637273d4c5e0139316aa63) (q (ReplayFast.packedGroup 6 0x203c3558886acf705a43ff85c907de5abcaa4d67b0c81546e434951b10cd51062e4852b2a925102ba3c9750f152fd65fa87130e222faa5facc410e2a2fd2ba2c3c90319177e4618929118218c406684510b3e177c27355f3917e029c30c95f2ae8717842725643892e1d3425c964310e15ce6a02973928195d06211864eae7f4a44434573d865e1ef43dd8880ae775034a0281452e7300ec0ad566f87de59bc94357378ab21b8c2484991a53a5cd40da89910c02116c28057358b7205bc28097338942004ab98c5050a0616e430081b4a707173c9c1572f8b9e1242b96c2450e0e1c043d5572b8566431ab94c033006e161aa80d0532a015c06ab881acaa3720e4a8b951aadf71a0c11c531d848a3c6c98e5501aa02124e82981b3036205bc24956f9a8be2212038c07100d6004ab66c0352d995b4e04580e6ad931b0cb38c8f511a157a60fc823881470e840518a9caa0b10b430492b312365412adbc5ff09ad55e604a876caab759c4a9b54fd88b6037428054bf84ca453aa40c6690fe9511e3fe96c8a1eb43d4b7d833f067642b287ad04d21ea0d1485550579002511a829c17b02d606ba589c7cd12f92aee3049578917b59642194189865e1ef43dc886681472aec0c480a320a60e6c0bc8abd162652a445e8932958300441224abb8146183c82981892da205e41cd86411292252c52286c52952513455d4189874e0e6c56083a72df20e8482b83a70146064cb6994fd0c1e5c040bc8b170b8252fc5968839289a22fc0c488b30d8a2c040c5857b0c4e52020c4c5c10c1e22fc52288b30d8a25240c48579095a18faa5fc17910020fbc94388bf118222cc36294270af652fc1bb54fd874e414c58f52978df64a5a96bc6270e7a21a2051d4fd0145262e2e086150a4e029c31f898b1296178c48d86c50972556c2bd5057962e5c043f98b2b25ae1f34211905681470e9c56a400581460012a7ec39b20a656dcaf48acf2d8253f2af4c3f714b156de82996d12df20e9c1d08acf0f9618540a995e92b6d5c9e36180632e4b226c4b0572389ea158ab90c08f2e3f00ac05f571d892e13a2b8dc29f2e270a9cb81c08f049157a6af490a30ff651543f956bf82a64162adbc39b20a65b44adb8abb0f96054c55e96c12d9156de8298acf0ffe53f6b6895b6a0a70e9c1d0839b20a6108c20e81bb15aa5c14a7e8a570ffe5c6453154fd95aa5c4cb8187f329fa5a94b5f8b19078e496ab5fc7ff2d7d53f60bc8abb2d4a2b0c2e294fcae272b54b8996c115765c662e295b6ae2f1ccc4345713ae262b52b8ac153211d5c4e56c9287117e1b14a548aceae1f029c5825627ac4e2302b81c6212cc7515441c880b10ce598c43452d7ae021fcc96b8b16ae03054c58b557182de55c2a1cc521092e1144a1c5053874e414c56a563b8c3e5c0296bcb2b0f9a58ea829c6332df20e9c1d0839b2e0a2b3c2e287cb02a652a449986c5148a261cb89970d2e1e1884a7088390ca25a9c2d085a72e06515443f83dd082a21a434586fb0f261fd433387690a6e13bc222860502ee414cb28953725ad414e55a9053156d5c3eb8283a1074e2b3c3e581532df25c3ab89c1530c2a1f2c2e29712ad7f171430a81532d7d5c4eb6095e8ae231514328570390725c0ab87c7f321455c36af0864f2837169c2d4941aabc317c42f783f72bc25c2e1fb8880a9071f14a4156a98c3e5aa2b84c5d30aae194ab83c7c522755c161d08a9caa071714a81857aae07219c20a9454ae03154432840eb88a203aaa41d4830aed5bfe3348742adfb128c302568181aa5a040ce55758c2210b4aba56fba09e0ce482256f98742057a475c7f322750d362bd88eb06995bde46688a0adeb1c5c42756f38b52193ab78c733054d5baeb7596f32de247141368f9eade7093413182611f455bc612a82571f695baeb75915b1f02096c8a456ebadd63dfc133914caddf0934132826123c15bb612a8259240d5bae128824f1f095ba633387f4adcf482c7e1825b239d54960039524adcb00e4b71c69303c95b86b6e96df87e22d42a59c6b929655b761f583ed16d95b462e496d0adb71ccc14f56d980761132b6bc80115815b562ed8640a7b721dc9ed863eada705a453456d18b8a2c4a23ac48108ea16f2351c6a30d4216f2b67d6b7162e17242e58af0ad6f17042e18af0ad171a14b4556ad84aa09848e85429ad5a5adca14922aad6f0cf41a09176ad5b4644b56925aad635ac4b5b56b58d8e18fab58d6b1067a5ad2b66c68f05320792b65c6390c6e1012b64c6092bd15ade88896b722055b1e2168578ad8b50dc9c84a038f96280aa30c83328c221cab61c81b273a18fab5fd5e92d7e1f2c55756c18ffa1ffc56256bf8f8a57a2b5ec00904895aee2a3813cad7310b4b2256b7867242e2b5ac34721555ac6b5890f4ad67150c32856b1868242b2b32c08f2cc95abe2ee85db25455ab619c9236ad570bfc15348eb927623aab54c54f0ca15a9e2e9864ead4b1f2c3e38b18ad4716a40d756a19e923b9407e9000ad3f14c43215677acee1222b4ec7eb10c9570ea7386210a9e1cc4ae193d6ad371cc4953569991660632363c9a31291059636394a882bf0594005815ead2f149c053898aad2b1f1440d56938aa604dab48c00900f14e8694393a1135a5a42aadc7c12ab55a461f788012aa955de2e19576a763065c9d8857a8143) (ReplayFast.packedGroup 6 0x325c12d826d22a5325e7d582551f1523ce18b80bf05490f2e91587f506ce101c64f9197192e48cc19b83cb11e625b48d3922f23520af48eb51a78cde1dfc38c51978ac63e661828a8a993f092c8a59195024a441264bd22d234e0af48ea4beda8aa28dc41c888328be1bec64b49ed946e515441c88832a5a2fb437d89ed192f21a431280a297db5154a2f883928aa169c476880f2a5a028c0f946078d1e21921bad4552a5a325c4f683751072220c303977086eb28dca978839110651544078bed192e45e430386fb29fe48e41ba85b7193e219c31395170ed246545388f9915a9465606183172dd53e662f68f9b228a2b4c35d91af232a096c7cc5145821e04a42804f9b88525bac093960e993f20e4441945517da1becbb387eb28bd325e1d0976697ff0024008815c97ef001c007815c97db0dd441c8a372ece514c30394551016220ca97952d10d2219431086270fd62fdc0618bed13de441c5fe8bff2caa4fb429385631fc92fb63038a37107221a4313952d2a5e5154441976728a60dd443286210fd62fdcbc08607146e20e443486272a5a54bca2a88832ece514c1ba88650c421fac5fb80c317da325c1d089ec992f3e6c7c8825d1f2d2fde5f687c1101e202c2db85a7074227b45458bf727da1ba464b87151752326435d91be97ef465c5fb91b0992f325c6538cb5195e17140559655193e1434a829645191610ac2478489025e04b42144c698b921494b614bf784ba09541b3914493db203c0f94375907228dcbb394551016220ca97952d13da2fdc43287eb27da2fb4407837507421ba45d18c6918ce1aec15e91f297ef5d9ca2a880f1072220ca978bf7074245e25fbd76707425154303883911061beca7f89ed06ea28dca97952d2ee2479c5fb925123e609548c451e786ea2e8c63495170d76319a8bcc79126dd27b64f691e7247220e444186fb0c0e28dca2a977128be5a2c3479178a473181c54551e793da181c54594551072220c3038a3710d25d9c43287eb17da189c407880b2a5e3f7406191e727da0e84bbf81e122f1479e51b8fdd28aa203c4058839110654bc01a93ed17e60c2cbbf9179a3ce45e412a923893db181c51b88391106558443486272ee227b40618fdd01863f7c883c9ef014e2ff27eed1072d9e47a412d8fdcad9f09741398fa4a20f48ec8ed825f1f9927b641c88830c0e27b451b95612ee25d9c432830b2d9e441c1b3917b22de09748a756cf972608041b3917eaac327b430394551072220c37d96cf2ac20c2ca7f8b930402109c85756cf9072220c30386fb2ee25b3ca2a94ff22fd558641c888313da1e5430395612ecd5c0e0bf8604ad9f20e444189ed0f2a181cbb391072ac30e8418b5107946e55848ed82571f9a0494883556184da09547d2812521a143168e3915d04aa47fa4f6d4550c0e5d9c19b8a372e0a20e486288830df627b4a7fc68f28bd27b651b89ed172648548bf826124794316432836715162fce5f990c522f609a48b750c584c2099491d4bf3a2ba484413791fe97e300bc53ec68f03c127b6100820522b9181e51b94551016203c41c973f2ece28dca2a880f1016181c948836710c9181e41c888328aa181c37d873928bd181e51b97670c4e1884312860728aa203c40587fb0b4e20e4441952f2a5a21943e087eb14fa001ca2f93ed2caa1c1c14f82a52d5e0bfc182802b006e5dfc2b194ff146a27b253eca371072220c53e829f054e2fbe383970294fb5d9c51b88650fd620e4441945505fe0c1c1828a7d054a2fb6383945e94fb54b4a2a880f03e654bc51b977f2ece21943f586270c4a1134310880b0b6e169c41c8883259a02fc04596550ac6122453e4be98b82558253eca350ac647c48de82bf207d27b621389ed218a29f24f6c9ed2d9e5b0a4f6d0c5176524465f789ed17e22fcc5f58bed17d2033c488578991562552bb3d76729955e1e29b864aaf0b3f6c12b91e4af071a4c0ef578181560294509434f8f960d3abbfd68b0dd15df621381aeaecf54b4a979766aef73da412a8f64aef309c48a657678c4a598ab4cc03503b9598e05183aea99728dca2a85a71072220ca97966310d223b4a65541d946e51542d685a7107254bc31b80c30c4e5d9cb31518bad3222fa123c707048d28de211941c91db18943f48a3728090d3ea548153127a23b41a75155a2aa462c1299162aeef0d048515775a2ca3e3c135918caee73df489b825f21bd5076a0e952d15655d9678d8707253f4a7c302541da83a5c14bb257718e0e090abb4d72902795076a0e94550b4e5384568541da83a5d96a9783cf2a5a0ebaa0ec60f2ed21724bb294550ff6446c3208375129a43244a28213283a206abb7c3d115155db6103913ca9bf172435d94df0c815da6a978ad4a2d3089c0ee514ba29645a412c82571f9145a68b4825f1f05452e8eb914b04e23e828acd76922b247f41269168a2b3094c12c9158aed700440b15769a3ae470c132914aaecf4a0cb9480bca8eb1714a3a5765aa5a0f3cb9e9104aec71a3c0ef57618066058ab08c6190156063a0c8c6ab2c21061e0c385dd03215b5e43796c12dad5d7e56a87c715ad5d762e48640aeb7189439587e910c55d664418885101e505ababc60b0c7d5d5601b9753811602faba8c08f017d5d3e3d784f50f4d5d3601c858cae9700e401e8586ae9319843b456af83f2)))) (q (q (ReplayFast.packedGroup 6 0x36da3bec287066e36a412586350c720ad415d82b91d62368407480ef02221df417e4eb18c6e18e42038eb11b023634b67c38308053ac631a863901d204345eb8dc48efb1df43bb8eb0ad9318d431c9544ad5f3b2cb579674ad8719d43bd86992d92073ab5ac6990d855abe31a8639055e0ad415d8e439c32360c71dc053011603b26d4c24b11ba23344ac81cd039e006c012866d0cea19fc33d8db7050e0abc71d8da91c86134c2c196d89b6f36dc75d56759d960b4c316829d2c1f0ad415d8d4f17ae350a765ce671d9609e46b94ecb9cce3b2c74b86350c6e18e4af68305060e107c074943b1c8e0b1c6d055ed8c6e18e42005561821603a2765c62d1d96558413d82790c6e57b4b078bb707ca5aac643560f87e257b631b863916da2cc41f396ab16bd558676595611aa92ea65988ba9176d5586047876d1cc254a61658e1b17ae0b3c6c34ecb9cce54a41628e469d432cc41f48bb69b6f34e46db8ecb1d42160c8a55529aa52391c1619560aaeb18d431b87950ed5558631a86370c721dac184954581d23682a94c6350c7235b472082c31b36541608780e8a99718d431b87910ed5385e3168e16a83318dc31c96e0a3531ca43354bb38c6a18dc5d94de59be20acc6fb4bb38e0e50625d6c6350c6e1c1c34f876e8c5b18b413f8d7297530fbc5d1462d9ae607543198baf051618b46f281d5175a18d4a0e8bab13b6049c05c8e570a1a2ea25d6c28b0c5a379431a86391b0e0434074462d9bca075431a94cb0c5a2eb44ed8127017204345d48d930a1a2eaa5d6c1d50c662eba316d4cb1c8e18b4a8246c78b8259d2316c1d50c6e2edc0ea8633175e0a5414c81d5055618d4363859d033629144a48bab0b22146c31646c78c6a2eac28d8bad176a183441986c70c852eb631a8bab0a3617d42f4886b0fc21fb45d98bad0b9218248d485e52d6954160ea94ff8c722cc2a65c2ad1c8d507631a8639166203345d554198d561dba9a6c2b31c31039602480e493cb18d431989e513c614344f04de583aa352413f828b1b8e372c1578de51b960ab41548d791b8a4c463559304a52f00840e652398eee3b3c14282af1c8d2f5e31a863917ad2f8631a863905560adc7208d9b17af025402980ec966f18d431b863917c22cdc5eb83f10eaa3a4a919ce4f1c6a0b147304b3d87e22cf2917c5d700f948b600d81d0a44f1c0413d9350a3cf19ec8df91d99e461c6a8eac6990cea5b248df51d38df61aac3c99418a37f00840e851b188f64bba8d5c90f113946a6066851b2a8a066266cc02b02165d4a667c6fb0e7d3306a948cc119b2333c295874d24e5468e2e886250fbe50128cbc75d08b213fa8cac44109ad452e23f86870062112a8a2c5c32ae943f6341868b105d43062e385130c7d3e6e33793109f33014cb5749ab82e20fcc0db81b28b1f26ac4d68929280613942c7863e9f2b1d34a1c88012bd93e267da915b04e2481a788d71304853c0e018868708fe11225f6c7010d1e0a043a14b9d84fe00d40624b978c4a189c2264a378d1a1a4443243cb973a1ae45cb435786ae082c102820f1e050d5e87e820d04023c42063c839146e0d5c7ca86612a5e220ca2a880b101e031c1e580a317da10a42db85bb1f12219c43285ed0be2188494895170ed22a2c7cc8f9b270240b681690c1241943f6bb68f06a18345941368fc4a103458c1368fc2a05b40b48bb82631fb540b613082671f1d3e660e09195036a03841224f89814654bca9687eb075d0dd69a680be86af54bca2a8839110628dc06383cb17da0dd4405945f0df61c1c432829f0fea2a2c1ab915897db202c4f688650df653fa4f6c69306ce1fd2488c00b017d23ce47991711fa6098c90248f391e63ef41308f8891e709b4133915e879728dc41c862528a6532a063c9ed146e5154407880b0b4e20e41e5968b11da031c479929105fe21943f58693054a28dc41c8375110654b4b9e876d001200440b18911172a45b4842834524552446213891091e72fb44794f958c4e1cdc4344bed97da3e627c1c02d00f9244685590c1040243f2479c9ed07962fb406388f3107251542d388ed01460c5a479c83928aa169c4768a372d160dd42db88832a5e54b49eb875f01461e5418383110f362e4c43488650c421fac348869309122444bb8973d1f2a23cc8838f829f2b474c91382bd234523ce1a288f30402057c84048f3a20e3e52063ca37107223cc9eb8307018d23ce41c9455079628dc33089ed101e202c2db8883229621a443285ed0fd61a4c8a282ff060a09e43b488f309ea54b4b9e837523b254b4b9e837523560afc81648f3946e20e443486270be217b4a2a85b70b76140404588f3000e5df4071514b8cc21ce494b868b0186219c08781290bda14043b44bed8796198451b9455101e202c2db88391106092c8a592972a2e1a2c43385ed232e2fb40615197946e452c3479197234f469c8ab8fb104da47928d3d1a704b609547c751a7af0a45da8cbc83904965dc4441514b849619841ba8a371072220ca96886910ca17b43f58693228a5dc4b9e914aa28b515440785b71072220ca0e831117db45143b443cb93da0dd451b9455101e202c41c88832a5e2114a2f965527da1bcc37d870710d2219431286210c4e1fd45f686e906ae0f2a64fcc9f232e3e8c12c8f84a32f097cbbc4c9f9faa45cc12b91e0992f) (q (ReplayFast.packedGroup 6 0xac415c8e1925c239025d5c6350c6e393c71a82bd24664b8470d4b77883a37b259bc635175508fe11f82b92a5108fe11f8e4e946b0fa41f18b5093cb357474b46978566387a316c74f17b1157e3198ded0c72070a2aec6330c720712141c83327c909de0ea8a7081cb0d7c07283cd0c6e18e414183cd01ca09dc2ae855f1bed16ce1f78b5e8abf0aac15c82b11be638445d98df08abb18d431c95ed1c0203a41808d5d174909de07283cd06be35f42ae82771be618dc31c8401058638022aec35f01ca0f346be8df70c6e18e415b828388023802072c3cd039e027c0e482830c5a16cc14180e5066e092c0e79297119e226c4518021079a18d431b86330c720a4434b80870aba07146bc8043058e03c403180ad08be12942af89e506061dac51a8eb293cb27946ee455d810e027c12586350c6e18e40778309015a10043b584a50aba010c6c682c51b351576077805d0c6a18cc31c806308be15740e181348d2f092c31a86331c7e360c042804301e202b403184a5095e117c71e855f061215722d9c28301ca017419b824b039e4a5c467889b114600841e983cd013e18d431c869705222f5c59b8e19008a03a42f986370c7217a40778301023a0c24031840109ba117c2d98e38966f18d431b8639010e2cdc07483090ed60af41628e2c966f18d431c80e9049618dc31c80ef023a02b42008b368d2f0a0c0e781c9079a027c316c2a10d2e18b45bb4bd780a6027c12586350be616c431b86390bd2168c1489359080203a407680ef06020474184808309ba124405685b3166f3a442578e8c8b6718d431b876b0c6618e42008d5d166e2f1c6608bc08507039419b824b039e4a5c46488d3079a09dc14185b28d2f18cc31c8d4e8b6718d431b86390802393cb6e95291cc21c1c3b78bb30d2e3a8470d428381ca0cdc12581cf252e232c46d83cd0c6a18dc31c80fd0802371417e8d5d047e3a4c3b68bb3012a387c1598d8c847f0aec15a8d8d17ae387a072c337039e07241e6809f05061c3c70b8d250b660a8411f80e50106021431b8639080236dc3b68d8d0572366a11fc23f2bda34bc15c876d1a7908fe31b8639012a345c20082b71a5d03960e7809f03920a0c38783cd00420cdc1259297119e228c70b8d25054216cc31b863901ca02542008d23094a12bc2588d55056e3a34745847b0c7218dc1e684010c6a18cc2ae82b71d163c0c11f4d55812a18d43198d931b223c0c23d823f0ab9348e3198639015a03bc07981c51af1039619b9297119e228c01086350c6618e469180ad01de03cc0e280e51af1348e19b92971196236c25284af0962348c74d8f0300623ab43c08d5508be112433082489aab47543b68eb29a4712c42528d2308be121423d8e9d0f0247543b68ea49a4718d431b86330c7215742af877101de045c200876d05fa35746c682bb1d2516ce0e783cd00420cdc1259297119e228c1418e171a4a18d42d885b30c6616d42d18d291aaa348c25284af0962395c729847b0abe04b46e5423f8c6a18dc004823f0892197c3b787a69a4718cc31c8d230159355604180851b6e361a692c2771a4a35546e34e1784964a5c46488d50dee021c11e4d51843634e602686ab03e90a0e1e682831aa2397c69c8de31aab18cc31c812b0389354614183cd0c6618e41488d4f8386372a691c0ef038a372a141c1cf03920f3404f82d30c5a2ddc15082831d8e18dc31c840117663a441588e28850718dc31c82b905052dde31b8639050a2ddc72082b9080238e25bbc6350c6e18e420092e11c720ac470c462d839e18b4155809f03920b4c11d82a10efb0abc31a86371d260aa49708e1e8c5b0f34af6428388023a420e7c1cf079a16c42d986370b6a18e42d182830efa0a0c0e7862d1aaa09dc6a882c31a8618d431c82bd058a03a46a78d6d06024c42141c62d039e0f3431a8639051e0a0c71a95ed1c9e0b0c15e8d871c76386a316c1cf079a18b46918b769b8b1dc491c876b1da9348e31a86370c72100469182ab056e0ac47214d5d8c6e18e41f383e516d9348e31a86391c720ab41548d8d1c76387a5bbc5b10b6618dc2da86390b463544155877d88023572316c2830c5a583c6b6462d8c6e18e45d984011a9e0ac46af41cf9d96073c31a86390c5a03bc07b95448c5b092c765877d039e0cdc70b801b039a232446988cb11b618b45bb805d05a618d431b86391a461c1c5d9876b0ede2eb43b8869704720bf42038dc51d2e100c1b98e331d4301140f54dc58c6e18e47504d238efa3b525bbc2d3053e2ddc14e4d13899a5c8a5bbc6350c72344c04580ed01d2014c0868dc50552371a0e7c77d1d960b4c31686350c72073c14f829d1a26022c5bb80ed1a4a014c1548d229a2718d431b8d1325c23ac46c182a91b013ac6156934c9a2739041568d9a96ef18d431c9560839f1df476581cf050e35b45bb8d129b432ecc6a74b778c6a18dc31c92e11a9e0acc6a180951b41073e3be8ecb05a6385c316824b066e18d431982a7011e073c46588db17de34f47638db71b360acc15b8e2d1d263ac45bb87710f021e0c75f8eb3090a048c2b24b77856638b416986350c720bf406580cf166a088c3d38b769d6318dc31c84072d9d36de31a86391b43012407641cf839e368433d8e7e9b5312142b2477d9d96385cb3a877d2d5d36864ac81cd039e4cd401286750cf6) (ReplayFast.packedGroup 6 0x485c12f91c89d9f198433286ec9d973ce492e820d22fd3b1e900920b0aea41da75fc49109161a1c2264935809200ac03d40698ad218444484067926a11aa000c067000201a240cc8190b222082759c3e1140d3ac60d881b30be25bca756c5412b293a962d2864c9d3b151432685a50b52140474dc60103593a4e30896c69d231aec35c8a749d1f082cb614e8d84e2479a745c60f2a913a0e3ff94de9cff5e048834e758b92511a730c61929a937f62f68dfc92f3170c4bc4e5f87ca521a6b4c7011ad116ce1f185b29cb72004a614be98c122fa272bc24d2dd9394eb688b169c9f5b7c43796dc9c971704abf47b38c1e58822b5c56b0f6525de0bc89769c8f20cc9e94e438d3e45e2720c61f2f0d2e760478b9c9c7f00bc8b44e3d812a090271dc1712bdd38e613d935e9207008c4814e378b821824ab94d178b9a345a71ac1bb2e1938ce1b796e49c5b1884ac14e29a5a65534279c4f325f61aa42aa87689c3f17146f94e1bacda4eba6f8c1531be1386641983e927c9385e46281989c231414281845b2e653836407880b282e4fb44414e098ada4cca272c51308a2139227bd2d30d5213dc3b44e018c0a37f604b95969bef125c9724df3aa1a17949de4df18c121704b194de58fc221926eec55309b1374e28796429b97173430e94049b1b089c0f04c698c0621a2322c7ff0c1631a21abc3571b1a19148a182091e29371e2ce81969b6f072464f826f192d36a645d818e9adb18546b64da1874e078a6cdc73307a621926c6c3571e4a457c0ff919e9b0308a46c84d7d8ba2161a6b6c15302f24ec26afc3b91abd35a613d87429abf054c30a938c9a97023c99f44a181b2128428046fd999e1cfc37e887e9a8714fc9ea4d178c3a161a5ebc6d12c051c0e34f87030cd5214e1798bd69097212c2ed885297af1c4c3c5428382f20a0a5d9c8c7135e56624f5c9eb176638dc1308df29767093c6db49eb9c9637dc12a8e3493cb35cc5eb455d806e1a3498c40e58c6618e40e180e513ca2fe42ae8dcb1ba627ac12782691b8e4d9c6f149eb9b96374c1338d488abb15744f583951a2d2cfeb6e8c6c8abb157431a86391a96363407481191bad157659f855d01ca357c6a182c71c722eccaf64d5f967e1574aba8da89a87390474182bf04b6095412e8e2d1ada3844763821114f92cfe4f280e517f2106c59f4d238d4a0844344965a967f157471c80e513ca2fe431a8637058e0afc7498e1f0ed60c341ca8bd88abb03949af8e891d9e15746af8b3f01ca09cc1378d428abb357c59f855d01ca18d431c809526a203b46ee86610742001c0f08d229a8735a46be8d4325d24e046c082cb1b3535a616782c91ad24e046d04d699c224ba47164d5f9a963a5a59fc0e50c6e18e46af8b3d167d357e07286372d0515766f680e513ca2fe46a5855d024a27ac1218d5f1cea1c041398e909ab7090412180091b29352e31b86391bda107c2004b7b8196033c5bd4d239a46356c6a5826f1ad1377631a86392a091c36386866a99834dc41934bd799822f5a6e2c411272a21da4f2c4070c6e18e420089e49b6f09346fe4da99d12391c12e8ece94fb00d453e4d958cc207826c9cdc11b9609346e34d918d12361e01a81e09b070fa456c4d79809a04d26b9c6a503e535763d883269aab1a941c181f29a9f399c6b982511c8d34d63448d349a7b227c0564d35845e34be01781e0966b088c59a4d239a4609c41368e7e9a53226c4674d258cca1d0a691cdfd04e6383268fc79f063933066608d3504123822660c20b19812f86242807a97af37dc694820d1cb52eb635281f696ef1ec409f8324966b1a9402681f68abf1ec409f955703a5039607281fb17ae157c5bb81f303e22f84352804d2d962cd25bbc55f17ae039431b863916ee345c70f8205056a0aa47478e93175a38e268bc6370c725b74a0c8c6c97c30ae45ec8be096ef2ddc201455f872a157a660c20f1a3d2f5e5eb95ed17ae27ac74b4bd78c6a18dc5eb8e67060e109ca1d4bd98d5607ca5ebce670c6a18e4182841b084e03a46bc82cf1bad2ece20f8dc69677014c0f84b3785722f8259acd2f041e3a3a4f5cd5d0c6e18e45af89cf87e2321a46dc6f50e35232e352866a8c5b01340f84277809a08fe35281f4839f17d42f4971681cb073c13b80e4839f2cec11f855f0c6a18e41828307083e03a40e7941d1af1073e31a86370ed618e407489eb139e278c4f3874f01aa366a072c0e5039e027c153829d25c603940e7809f053a0a9c59d855f080e092c19b86350c6e18b459a8ed50ed62ecc3b88de5252e232c46d8e6701e60bf259ac24b013e0a9c31682bb1ccd18b62038d7d1b0e4a5c46588db0c5a040459b8d931b2a2f5c59a8d9a97af18d431b87930ed518b631a863705fa1dc43b58d9b0ea218b259dc3a10abd2cde31a863301de03f40808d171b261e746d44b35880e1dec17e80ef2d911df60218062847f157c1d0823e8d2f4a8443c423f8abe1df45eb86350c6e18e411f8d8d166e507459a8b3b139e1d541828e931c9e2ecc34b4b3781aa2cda11fc6350c7203a404a83050eda08fc7494bd78c6e53fc5d5c3f1176d1df62af86350c6e18e43be8305060e03a43b58bab17ae360c1678e4097af0b141618d9a975718e431a80e91c7236341638e928efb03940e7809f05462eac5eb877d1c712f5e31a86370556))) (q (ReplayFast.packedGroup 6 0x259c972929713cd1966193865903a5528e3a894a2af0f02940c6570780a6038a9dac42d2f0e1f0a21fd729017d00fe21f93b52e525d2c01f48c5918a065ab0bd2db0ebe150c2f685ef09fe16dc43f5239959a142c56448ad8e22186c0538529031a22dc45d891d134248e23e1c50b2c2d01ae1e0939b00d60cdc889835106c20d8c1af910520b244ec85d813f0f8a1f0c0128155115a0c9270bc3e501aa0b9470b55d785c60b944e353c5892e575c25a52e196162bcc24b845101aa4b840cc533d8b925f9260dc0f708252f2e21c85cf267a01b424545dd8bba33cc35f8bd08bbb1aec35c8bca80d701ac2ee8c2280d7205403587f30bba5c1c60d48eb92a24f12035d7950bba23ac60b8623032630742e497e512aa24041f297ed05a65fbc17182d705ba27d45f38b950aa61cd405c84dd027a04e424e849900d603b2bf7c2e5183d5fb61e0840e91d717749dd88eb0f8a306a752c61f0a6e3a94ab349ff85ca0b8c4ff48eb902a4eec475464d8a6e1932bf5c22b260d5fa62208dcaafcf0ee49cd57e58c1a19022eec5dd15ad528e3c6889509d517761f285dc931f528c4c757e3920224f2bf0d7e10a3a14bc57757e1937e14544e1534d95e62c2c28b89c68bbb0eec3e3840d11f62514ae4934d0bba4e62ae4c5932b915e86bd09398a6ab11ac17d9354afbf13c42de5795af2a308c1e097d3880e5f461eb9112af2b5f44bca97d319614d6e2c3935b28195f469dd97d0afbb0f940cc57db8c2e213c2f084b2afb351c40c6499d92ea2672bebc5590f5d5f568798f01041242eab00c0cd092e58040c6579587ca0eec3e39795081a5e8647d85932f415f4e1f2949c88d71ae42e5894508d61664a214e5f82f2397abe8d7d32fa220543f9840707ae306c3e383bb22215f4e65597d1902a1fcc20383d72fa21f141e09110afa322d461157cf8ab6194a48bc521122d22d62e287cb11695f361e0939aac4f4a4c3ff9626916b05e40a983b911695f2e3fe94deaf930fbc62d5787af0e5f22645c42d2f91245e308842d0d72245a5d3cba70d76322abe4c5c50c2215dabe3c70f0f55030613f80c0af8b1a3422249178b96245abe1c8392f830fec44057bf87fe446abdec7eb0fb619aabddc5432a995ee606a9640aa8f0d5c5c949878ba614f432549178aee24e43628917130e551a96ed2dd10355ede38584a2af6b0bec20957b38a224acabd8c2e3020d5e864a295c889775e8425d57af86fe16f2bd6c65f0ed14d5647d84129a1b17349aa4c499a1a312462957ab8ba6114c29e848aa67f14a4173933eadcb1734b9496deacef14f422985d32cee4b7aafad3092dca5452410c89f112d11ae4a28915104257d423553b1a7622f7abd4ca49020d4b6e3af85432d664b6c32557a7a7da21fabd2c81110fd5e8e2a294fcaf4310ac3e08dcaaf3f09348bb579d8d061b9abcdc2e524295e663e2884c81bb0374009579787e255babcac61726995e4e2a092acaf231ae4290878caf1f20e4b8b40dda61207b403580dd2f1b116c02d419d8a1e03540ce95cb26695e2e03a8490af0f24a449c578598fe0fa4659577d806a55d2b1bc65f2c6d343662487cb1a1959d632f9674aef3022cbb6c04901c5449e01e9126aecf1e4c43f5757885a2b3aba9c2df21e55cf651b8444ae67198433286e8ae3b0d94b89c03903c55c3624286eeadff00e4abf56f38116038a421c6610cc6210ab76c14506655b96409880d25215b860f881f300ae1abab6fc5cd26aa55a468b56d98136092222bc4571c115b3e33196fead933c6c30256c784c2463225ec715226d12de25b85d909795b0e65983ef18c948c691e833b24615abe3b886bb0795553e23c954ead1b05141aa8330ad071a3c0f1473f8e021cfab3ac6650e7d01be22b806f091d59b651083ef140d596e0248076ac871ae45645633963610b457c555387ea554ab11c6610cd21fbab10c6930516361ab07c38d0669580e13c80c0abf71a4401b844cabdf204444255ed8b461812accc6371e36023c30288410489565e345868d0b19163e24b850d0eaa163c43b55818a1a5d5aabfc68f03c9030604780c0aaeb1a4c0f155738a8e140aab0c68b0fdd4f4646093d0aaaf47948e8826122ad551620e9112aa5320e443455058c6a114c70454ff849a42eaa6ac7c11b35530e3e287172b01521e12790dea903143466e5447891e57ec246543b8d1a5b62253c453094101a69df86c50c2e17143e28577094e01a2a0ec6930fe131263e287c71891129e2538848a8331984a40443d8b9e10f29eac5e503314ec617b82fb13d14dc61f08c6c946b28d45b6534d877610349cc88f90bca4efc1dd87c710994cfe3a89335112a1e2a6e2c2e50ffa1d3c1f38dc4a66b1d44b8e5333a90a103a98cc0070012038a96fc5d30a7a4f0a208c3e90822164c96f52e592ce0bbc5c952e1ab96139a94bc2f705e22e4a91cc84f0bb6588a919c333072510463fe83e9082251b447b85e5134547b62e9853d08a6122424880312d19479e388884aa33f29149ec81990bca566a8bcc6cd0dae505a616d1611cae4732613cc2d0f8e1f146134c2d985a1f2c67451699cba3ae43bd8ec4a04340dc80b825520414556122866103c9450e05780b50025441e7f883411f953c968aa8f2504ca09348fa4f25a43e09648e74f159f8615d47ae4ed59daa09ac12891ec9dab) (q (ReplayFast.packedGroup 6 0x5a164918a452d09622630585270c85531e24b8511019e13a4a53d4c7294d621e312883910c558ceb198b04b10b050c0ad58838ada15bc3fb555587ce5552c40c40703cd4fc61ef93f0910f2044443587f89d613a42cc95b4b0fb201496895650bde1e6c43f4e9d90220924384887e90f3037c74e81b90bda17c428084ed8b7206b20ccc19b0332166c2ce85e30bca13b4a2c8878b0f7002c004827d048a19a41995879802e19bc258987788ce10cac3ac21303e1587eb0f8e5ab09303bcc248cc50a5e33aac39c15307863d7ac38c3e102d205e446250e7885a439ac37c55b2ac961b63809350b0d7183c32056d987f654bab31c6d90d9e505aafec923148a57f29c2c60d0c854ce63f185d127094cdeb3183aca66b143c99a4a35a6e228d274ec1b91d3937f63008dfc8c1317043044e938b863a4a49ac10b12691c2e38596d8871b0e3499b9339049152568da94949c33183470c45df8a2e177ab9ac16b2e69593e2e1964e88db142c23658698d9e20bac33c7df28150d761ae87b90fed4f561f893d499531f3465453fd8d564dfa951c16925454f5652293d527f95c1e04a9706a7ab032c9ea5865889e13b2c31c7350a961372b6ac6cf08aa12224d1c9a311ed371e52293d910ea21dc2f28dc693331a4c3fb459787d223dc47f899927b2500cb6a8596b0c320cc1dd93c8b0bf0a8cb41829ca7fb4f6452283f10b2e4ff2c2ec26b1f09616e01c81e4b0b31a2c3fb4441adc611040f250299066213a7a9cf5301fa40a2c2bc5710ade0cc2661c805105e1b841d445139986144c6634cc38a56330a951c80125456156389884ea81f1744a0758538dbe1232b0fd61f13591a4634884d6931b17244c657b181965ec2253c541094d030601a80c0813b127404e585184b64742c27c73509b96126c248a230a62331ac26c6a90ed1612e8ab918d04be3e3ac24c52d0a5628aac21c60d272160a639e886aa56b4ad442746098c1215dac0fc71324ad603e17782f5172559e624c9678a8f718d4a3d4195924629142f285e10329291e06a8a46abff0334aff580b80fe1bbc1ab57f58d8610ccbcec90712bd5e5624d8244abfb0334afe859b09d51e3e38982f30f1d5b0651b94eead0b03340ca5673893214e4b395611824e04943d7546588b2258aa2bc7cb2952519440c51bb8c4e515a8c1d6850c7d144e29585129e7b3cf48c181ff2375330e28c8cc2ab930f54a3454d5878658420b2c1652515533e35186e88b1f182c2c7549ba7ba4fb2a46c7ff291951a641c93d6a8bb1cf405c83d33015079e0f38ac6a51320e494453d18f82599a970d40d0b1a173c9774e0d9c1a2202289c51319b94026346844c9b0709648674abfa17607f48644a89a79660bc20645798072058a0f3d80f03ce05e42bc85cb07ca2a2435c8abe9513519c56941e7a93615e40f386b92f2a44c20f3d2e1151205e4a4d85790b96603c42283e52d82517455e8b1d164605a49cd929311e251b418793d125460ee41de88c706f2251441a8aa9152226bc0f3881f0e66075443b86b30566360c7cd8239022e4022a2ed6c112a651744a48a4527b2607c94997f515894b86a4d8ad107ca612294dd3ad2f3a4a6c4314a898af22a2435c81790b960f9455fc2e5299d2a26c07857908be2a2431086510a8a1424c1483dd28ce18ec0bc92e130852a26568895312922914949984b157e526cc07830f21e6254c4a48a4525262554480894d128a05e440a83ad28d2065c2068a8929aa5722a34c40928d1612e408980f1072526c44083dd309352741cb8a9cb08f25d4bc8584584e243b2c21cb1d2c762bfac20c951081d60fe3a8878cafef1694280498d930a5fdc4c65117856a445aab4c5872ad25032b18d62f11fd538e3fe94e3103e176cb1854e38ffa538ac1ec03903b9526e2bc845f301e2054a4d94670dde44c435c86bf14fd526e568949b14e15d5ebab8acab0770afc86f58398d5619aa627cc4f2fce31cac1bc8f9082560d678090bb03fe4322c19c5c911ee23fcbfbd3d928065fdac18c3b928ee1ff49e5982f91f222cca56537187d24dc2208c2f70d761042c16d4ff21bd519e31094668af315e4c07862125b22b22c15c7ed1a1960a69cf85a728a9609e3e08d0cb04b0e5c0c845798af22b420a8c1512ab1608e12f94ccb0430acc864581f948a56a60bc81989b071ff443b881f0e9656a2544c3bd151115e65648193303e360c2bc581f92a62524522817907ca066406480d5159a150429a92ad15961d7c5698525225951f63f6947cb03b0f949f8581b87ba51bac0cc8392931605e2f78880b02b1cd418482a6b0270fc40cc548d82d20faca4658118d1a1a2ca0248ef82d20fac477944cb01f01ac563580d80660572c05c1d506020a9ac04c5ef2f81601e30d83c90e2e5fbca38884eb00b1ae435f8bc2b00719943a057ffaffe2632c00c945102d5ffea01933caffb153421c84d8aff7012400956958b8a5a52bfcc7c5122d533620794cd0319292e0b48ac29473292c51c842d14815fdeb6a959aafeb0aec43b5613ac261362bf9c5d9031951b61f0816928d95fc62a88748afdf1864055818c9b2b00d4047827f1b2a09122bcc401223510be217857880d701ac56b57a9af520662bf6c55309b55e86bd0840ca4ff49fc38d444188821632bcac2e5046643ca972c67503a54a5e2928aca92cf) (ReplayFast.packedGroup 6 0x41961e9978ea09b0b94a59504790020f8c544500d90722014bb393ef10c5400e9d4883f2c0d3be648093f08b2f23dc2cb895127b21644ad94de98e9e371a6e7d25722ee09648f246918a9e1cc4310886910ca570c2ff86909b9b1cb43354cc1900a221232bc6570cb633040e94d55ab2e1634a0684d30b9e579a447c6a526091c362b785f90bf61c323bac6870895039625584650865020e841916b21e6039404187751aaa43243528dcd111e0cdc6e781f306fa43d421083b29b9f1a94414882d1df20d2c8818de91b9d3be66e090469b9f0df4914488f8d4a07cc4478dcd26b21a941be83891b9e42ac801847526da009433d90fb21f212ac0fa800d009a3be423280f90866243479b88cf125e3c7c83281550496433467b91009bc711e42224d559aaa43224bfc575267625fc3e74d559bc637346aa900ca08f48a41be90aa9aab1a946aa8dce9b9b1a946aa8dcca01b20b435295512451378e352935d21fe35561be81f28eeb4134823837d1ae5020e041905882ab1dd42994083a10645ac87980e521921a940aa808303e6223c35286850dd21e649ac8373070635546f1900d1ffe434416790daa01b0cfc09f90651192238c1904de39ff642bc16190a69aab223c35286850dd21e649ac87a303ea013478086a503ea00341c486850dd21bb422f8771225a42c400c8679095610cc79b892f1aaa3fec85b80f90a67138c2994d55921a233c19f8dd51e3d020e0aa888f26b21a9409f88e51aaa379c85c900d1bd2348c9b680250cf6448c23a912b095609dc77f804308ca10cc482890d1112233c04180891e3e43746eac24b048111d63d184750ddd35564728155111e4d64352813f0cee07cc0fa8d5506e60e24003800d009a0c9447388e3121a23246ea8de3004a3c7c12582451d9e117c99d90b19bda37ac9b691249bc737046df8ef126da0064c4890b1086e240c2528f6504f203126eac8e521be41947fd82c3215d348e2d483892451223e41686a503e607d41c48059111d239619f83432171223e6f5962c82ab1a9418f8d2321ea07cc0fa8d55071201640aa8dd71baa44542de882d26b90556472888f02a923969ae9136911f1a940f9839d1bc61e7c13d831482ab4d646aa86a503e60e240d9815507320e745a183e5182505560aa86a526ba1ba43cc911521b20b14899465991ae2334472865882ab1a9434386850d06447c89a90b5069615d4013813f03e60dcc19288e7111e0552691cd23226d378e6f18de10d4a20b4914839913030e244c04d2388421e7c1488314975b09bc78f40e5a0b2348c0728bac9a471a24b958d2321855cae144835f03bd348e691828922252eb634490c90d4a1ba4691879925d24d6414581851e923da41638f7881cb20b4b958bad07460d7c07290c90d4a37ac9144bad8d12078c0038bad21915cae344839903c6001c11f90c8aaa30df4882532f8e6a136a914d32f03ee015c2de516ba1061a84864838b03e5459e1a58f1ea10708cc11090bea01711fcaa84ffd9ffa43bcb95900a9ffb3ff415d82cd217d3ff680082b51ff9419612c8f1ea0bf0034004807a867b0cf4914907f068e0ce4841433d867a417c8ba834322cd417e19d834922d50cf682f9061067a419283fd22920fe0d04847522986960d1419f9228b1bf03d47b54c9f801a002403b4c97992e327ac55cb93315636dc64bcc9704e609747bf58dd8eee236ac6dc77511b563660128029212d635e243807e82ab04fc0aa4481905a120437743258f620c92c6ad1132236105c879488782e2221c30181b4abcb06e4b84419b81aa05a40cd55518d0e1bb2a1cc5572aa124961fb80c691230124b69459582f606b20c1c711092e186c3a688330c5e1144a1c95e5124a165448d93bf112212e40c1884ea78b18646868dcb029a10ac9e2818690f3151443c549187d24f541719490b1a710541d658d184b24d0a4c9c5750f62264ac67c37b065963360ff82092341632e82c833f22096326c6498cb20ce0cec8b658cb868a0ce484258c9a2ee424419f922ab18f3cd423392409047115424747f18d0a208c3f858c5801e004407358c383221aac074876b0ed24df43309416b1831dec3c0927ab17b0024c5e4da99b5224f2c5fc14302fd5c563e69714aaf705e4abd8642b17b0254c2f58bb8eda1eaac5cc7f510c923be3ff88ee9a0b186430d8d0493cb2794b7058b783724b62c5ad789020d4e969d28d0cb1675a0c15181dcb163172435c863d273a205a79cd215236e081410181fd24ba3ce48bf98af805e5abe34481e2aafb15c42b68162986f2184abe43cbad5e0f2c35f8c36b15b1ee419754798c4a5d6ca3c8862b157327c1528b92ae270dbcb8958a98086005c0788062b14f19bc34d84690efe1b0ac52c0950491628ea548153127a22ec0c3585d8012039a7c4cf8930b900fe2e7803eb143268442649a390660fa40bc83c1118a103c2ce89a2b0ff248c9ec987eb04f0534c13589f8ebe5822c4ec4ff0a06116c071589b8fee35f43f8589986b209f4c3d833300224552c4bc3672ae9625610591beb12702140564f89b1263e2413082631fa93e26c498fbf04da3e22c49c26f04e209947da585db12661747c082731f116176134985cb12745847c5826722e5624685c90450aea42c2b24c6af2c91623e41c9400b11b20041bc588b8e12090a6f2c3d31bc9))))) (q (q (q (ReplayFast.packedGroup 6 0x63f40b1991a83d743741af867908be077498381df000e002c01c802f1ed2197c331868920923bd425890d70aea242c48288d311c607ac86e896f040e42f40fb837306fa2ddc866496f9732502c5cd44d1804e13420b1c95f209200d40b1490b804e4cea3e8d919214e00f4125869503ca3ca4112835f219609a48674441b232429c22082250fa1058e48381628fa31104c8c90a70e1e092c3e890d7280e3644c9147d1b232429c12587d1115f00e41b281dc8fa33ffc77a9919214e092c79490d308ce0074220870f20921344c858f69096261e448288d3324a002c1af978303be437433185750fa207ae1a190cd06620dcc1be90bd008a1a6c10381ea8fa330cc61786232e99134679490d30cf200d4b1081dd21ba0cdc2ba933b121625bc1af90cf108e1f443d8835321991106c8c90a70e1e092cc7f90cb31fa09a401a90cf324a092cc8c90a70e1e63fcc7e8035219609a4867990121ba19dc7ff8ef508824c541b586890d2a435c869992b02c700742338435235e15cc252816300224dd2220c24b3232429c38798ff31fa00d48658269219e3ffc77a90490032434c97788af09a20d7c220401984966464853870f31fe63f401a90cb04d2433cc8090dd0cee0064c95c90d12c2646ac93c6892cd1646e0fd8213045a42f486b869b08ce1e0436140198032092cc8c90a70e1e63fcc7e8035219609a4867990121ba19dc99d8467045a435a7ffd919214e1c3c125802f323663fc86598fd04d2433cc938215217a0acc7ff9929821658a2c93c24b005e64961af81dcb2376464853824b005e1c3c71f82273236648e1af990ab2370484c8d592184620c4ac8fc04b00ed01e603c991d801a02f2c8dd05f017950f610e943c9abb04fc6ae536981164da2c8cc25921bd645e12597830d2659a4c8b822531fd645e11298fcb217642c7b68f6904ba3ddac8ad0a7216a09748564d83b22a09bc6c15915a1b20954886591384620eca6c6c02f1b196446417880910060cc2c87d90f214e09b4867590f84b6095c856590d8cd21fda51fc0a5147d642ec8590d904b64432c85c27304be433a51fc0ab147d6426c848f69049a3d92c84c26304a2429ac83d9031efa43cc12890deb20b19a43a359038496030ac80c36d2dc563fec7f826b04be432ac7fd0d904a243b2c7ecf6b1eee094c7b44a4f847a19ec52798d0afe703340bc80a505de041c45388a92d0a22ccbf958fb82f258bac20c1790782183cc2058f987d2371ab2cd65912b163de02980e6926724cc749574d807a5d32c7ac3d12e2d63ceab885bcb1e3114428b84eaa95f2014a575003900a400c417492d8ffa163a46cc8d9125951862e287c50ffa5182c77d5b51cb95bd68b495b51d7b1ddc3c08ebcab6b39244238e62865320ec19450c18c360f24b7a44e5a1821d544a4892327b256d427258ed8c4a15b42c487df2346218c01d84c32ca563ae0e181e695771f1455d49339266248c3e158e9837a4b42c73d4592a7d63960de93baaa13542442744bb916e22ec48e89a1109e212c2f084bab1c70ac48d958e18bca0632c5ac3c1082561de3f3940eb0ab003405f584d8baa06ec329583383765382c01c5172b1d5ff631286049c3305e470c57d9948a592abd8d7d927215ae62e587c52d7104261758108ae8b032cc0954a5a94a254ab95c2dd08155c4e35186eaad3b62d4321568188561f043045601814a2926b178a492f6114460bc80a70a225802b1cc0a52e8958c69488864ac5f0f94b1c562da5822f5aae1c705094556ce343882eab23197c34f87f7105d54562eb95149797564430085f10a9a4e0cbfe8143310a02c45e58156ab2318042f8854d087602dc26c4bab89925d52598cbab1661533e34494ceab131a4cb8954a7900a605c96851af8ce661da8a0c2330dd540d68ef91af057e40d279ed4a72282081c79e54a78392083479e44e7892e529c27355518ffa21daa8bc2552151528e92c91e5058246ca170c6130f8a4ee2168c2e10ea20b42a36d6eb053a2fe294fcf1b0e024a7a654c17928d92df66548cba968f2df45a353618ade0cca5c6c0cf2945259e4b38bf9171a2f0c17989dc971b0bac1768a2a96ff2df45a54b47968e2d3204bc09701cd2df65bf8b8d0f9a2df25bfc7c70f962dfa946cf6b01e23bda907c3e507be2d42685d20f24261dcc9084b478f8a2d1a615cc2b215133be12f914899cf197cc014c2ba196095c7b54a03ac465622500ca011406285a613cc2719de339c3e68c2a989331246878c510f9a342a929c5bd25826132923d2c109de128a501c7c5140549161f4817910660f049e5859d8b3a4e62921d833081d45cec45977110fd1a8635086a32596112c2e886ee8dd31bac374880926c1456e8ad928d24861dcc922515ba48e49343bf9252a29b049408781ac9caf4534b778e57238945368ad917304a64532a60c0df135552ce3cc9002a80f08a49d9538d8e565a729b6c7592c494d7630a94c0a37f0ee4307938ca2d71e5c8015135851238fa899c02d04620454b2d498193025b82891c67b04e246fa806c6212019166649193d92a7e1664438464d8c3e193288fc61b07926152881c02d02c544061e497eea1ff1144b4050fbaa2e1e54aa050f98e66379285cc9551202501a85bc5c92b2142c6b18840ea1071644b1749578f82255a462c17907822312806d00d1c59) (ReplayFast.packedGroup 6 0x5ddc833511d83be077433096bc836338f40d85117a25212c488e50ef8cf648b20d8c1b102fa090286dc41520a5431e86382b1222d431e87282cb21dd42f686d90c7055e42f286dc2b50552436a861d0c321c60ad4887597d85de65ee1de840eb2f317049de57dd81aa5f72cbbc62132eb06fc32859738b4e5502083c0a5020d26a63d08652924f249c4d4969a86df50141b78586b2e33e245c9596f8aea3d8acb6c75507ce21dacb5c9490c7d65a63aa95a6b2cf033c82142e187ce0b82814c99d20514f1e1e093c6b0df06f4c3757f3837a5c22943c3bd2fe51a5e1f788010d2e4a1acb2c01521d936de30f81b925a11f0e2e387c3124636daa63c2e3298d262e4c580a7076a061a9f5d3eb2709658e06a98129afb188c6be5961878240a2cafc3c91e9d65760de963ab2b71f14a7b5959a31a3fb412b91f6b2af06e4b1d5955a3ca48341299256a65f154c05c932eafe306e4bf859538ab606e43a4593f9a2e38cc6e5488787f2221aa7bc84d277e53daac0c05f1e7d36de4a49580992f36dc64b564bb27e45748a782511f0d5836b06964ab2a32014be0594f880e5b62ca6c8053011652e31085d529a565262ea8912b28f0fe4a974abb8b922aeac8ac1bb0c9d62be11798ae9b07360cc8a59458b861f34785428387e20a0aaf9c1792be6592aca1c5fb0bea16f2ca0d0f3040a432238cc6f50cf61c64791922cb27f64fc1318257238d64fe7db824d1f4931a62f88c6899c31d4467055d982ee5762c9ed7292c5164eeba596aeb2731894a025937824e030a521c0ab014a290ac9ac6850dd164ce01c836b03b964c63388467121564be2ea882ea12f490484b81851fc50d76349835cb25b09d46c6592b8456625ac94c0f31db5649ec4b882eb0bb001cc2e5925afca1644ab659238dc21e9a866c5d12199181e1b3860703c1513e172944e8b1f20041f6858eb24324a43e154d18a525342c8dc7df10cd5d0e310974329a56466a218985311b4f64aaa579187fe28d488d57438b4e5f0a94dc83925355a6e22885150e9a5d0cad243298fb60ca2278c4f10ed541361f3904cac1700240f2553f8772104aa35d69b31114ade0539889256e061aa25d83517252256228850b05ca1d44bc888952a7d4e660b488f1311930260538a4897f71e2c41a88372c152a5e0bc83b9273123161f08169118916662878711106640a43a68599132926d65fd85d318125384a878a8d0ee21d1454b87112e122a34061944b1369513ea358874a82700cca09815c981357dca878c092e12030ca2789f0b22f150c329589d837261bac3cc3f92bdd5eb637d97ad2bf14a3eba596e2a3171864053817923164a3abe3c1a701d15926987964880cf170c216850b08a2019aa68c17901965342bd4d54d1a1a372c343803b2a9e11e42a786eaae4b05e43d9938b032d5c4640485bcad374adc730566b8c4e5a6aae8c8510e965f1aac9c7af2cc21eb2995c83b26565b3aa8dc02d2ba1460e3078179230506760ce850f0b3659028d7c01d235d534617380a72f514f7e3f6988683370fac0cd53758a9a137299dc805198259ac44052dba336409415f91c4a56320bcbc18356a1d74bec0da50d78c6e2f64b7085fb2c0d433e1c18bd8a19b468c3ef8625146e564a85fc1f317b2203caa050a7836606c42dd86032e15124e59d81f1000e124a3f7c6850fde199c37650a5883a031a7ffd7632f0621927fdc1bd2e213dd6bc1974d03b93bd62a7954c9de718642884ef190d20d8c4314d79a7765344aa64c3388164f7c3634b9b8c4a20e4a8d4b998aaa5532273c2e3019e11442734b778faa4fb24b7c0cf09cd258696d875f125717bcb0347d185c61d54a634655a8a60d84c1544d1814610749dd41f78086119c03197250ca907ae1a8832e82c7627407440658992553a00cc6872bcd005600a801904be094c12e99190e1e092c03299152212438c1128f2880cb42ec0328f7112563ca2032c35f2cd24c1c34a92b0802b006412f82533232092c0b1801521760d7c0328f6b324e43aa032c35f044a501c9838f74802b058c00c825f04a66464125801508ce118c032835f03d64c1c0ee802f1db507ae112822b1ded01968548f651de21084c90812102523bea00ac1630032097c1299919002a019485481eb1ed5019600a81630032258412f824b03d607dc7b7841706260c542688f670d360afc7a481151db60074103806489a307dc7b784411e920b1c7bc86ab0f3635e40fa444187062cea0fbc2bd058a0b0c7b38f7926223d220f5c35f260d005600c825f3232092c0fb8015003a110426881eb1eca3bc40909629057e3fea0f5c44109a2097c1298227057e07aa220c25f04a642a477b821508820afc85f41f78032094cc8c81f70d361f44112991903ee1a6c10c90a483ef0064129991903ee1f441128961b23242ea3e8d0a9042642fa268c4d11de6084477844d18436089c8524441849642a47b59001005e64a20fbc1fb0032097c1299919057e01940f590f3044e42ea0f5c24b1de23bdc76d8ee5006a4da2032c04503d6258444d806483d7011433c86c30e2a46bc487889d00c9058e00c825d22250066c8c870f0496429c220845f0fa2434c00c990b219e00d413490cb044a13440ee8365209100663e890d30cf21104c8c90a70e1e092c1af991703d608ac112822d1dea63fc86590d70032)) (q (ReplayFast.packedGroup 6 0x37ba68ac2bb1a2938964238ec09c4717e42b685eb224e4bb423c84dc9b1715bc380868f0cd510266f786a50812083c1af81851cf510266f78409030a6732204c65f03f6235c0e48e450ae200bc02681e100260a0404a84091d8a0aec6cb440983f60724722865f005e07842b8804d00264c0404a828104fa17ec2f58e231b120d9c1c1839510d636746c588470811388e0fd81c91c8a197c01781e104fa37bc46b818505763a026f7c8d70392391419b85711b7237bc71286a51b66083c68c802f009a004c04a8e229c4b0cdc0e48e451bde235c6dc81fb064e34641078db3111e388e15d8d749bdf07ec2b7856d111a3694131820b041236cc68c888f0d4a452c6ba8db1010a03cc34081d3119e228c0568e731a431c04a5e48d79b7a0724722957911ad08f60fe823c91af0614ce788d704964bc444681c91c8a0b4c04f960f050a1c1c1b199311bde38bc6bf8e27010a03cc8b388cf1146226c056835b094a12c47118e211a4200241244d218ada553c2238e2508be11ec10599a91a4164c6355876d001a66b40fa560f84961c1c19b856f1bf6387415386ab2cbe19ac32c8e7b0cfe1a341b88e85119e39dc1be890d326207cc10f8d2aa5e30724722835f25e25984ce48e1d2af2583ace4c1c91c8a6724abc99cf8566367ace4d2f1339e598610990cea5e30d7c0e48e452af25984ce492f1339f06146d359c9b3923622b30c7070ade5982ce4c2b31c39667e1259770b0eb1a24335582584fa5dc2b30c6ab0cd6076cbb8560f85663622978c2b10566362a972c6ab03ea3a56006876c9ce736d42588db091af0724bb88e448caf098c1338dfa8393072415482ab1d2a195c718467fa5ca074c33f8ec0911b008400f8da4911719d43388e128cb712b4ccf41c9839239c232bc56f0ae2583a0e4c1c9030a0abc6dc86570552369a32bc65711a919662b79660864f08549bb4323834e070a11ec2051c0d072619381c9047a0d7c1548e1c847b0aa46f741c984a2021c19b81c9004208f409f8322864f0c9c1288087066e0c8c00f813f047a0ab46bd8657055e383a32bc6ab304a4c1211ec6570cb208f2191c251010e0cdc6d78da506c600846dd867f03a6232419199c8864f0c9c1af8dae864f021c00f813f064e239c155888d008261d41af83831ce50c9e09f801f04a2021c19b832725e2196c11e88d71116084c1b9804103e167361af8d2a91ab0ab46ba432391aa238c11e82ad0cb60aa4191832706e604fc6ba81911b4d301e04f85eb085617e426f856d1a6e301c68c59cb908e34aace4c2af1b71671e07780f300f601246ba59c5af3a1b0ace1c4a5224d10262048c84b383044cb2d59bf845a5abacdec56d0b56168424784910992449a2bcc56d0ae215e2cddc02f337315b42b8836502c166de33a82010d361b0acdac6830f3a1baab2fc69f2cbd301e2ba84b1180d66ce2b6857106c2440acd8c1310c9566be2b7856d0d0a20a43fa59ad872e07e2b2fc56f0d06597acd5c02b0b56168403e807702461222cd4c04301ee018a13bc21b04ed5fee019957cabdb15b42b8802d02b9481e015857101165fea8e2c5a12bd9055607c84ab02a93f561278fd49f173e2c8e28f9f04ba3ed28e2c27304be47127c5cfbf239a096c9034f7f9efe098c135825122a53dfe7bf8f8b049a3eaa7bfc25304ca3dfacd3c26304d6382acd2d2ef2b125012cd1c4b11d31668632f86610ecd667e2578e9eb33b1fcc19e599b834e107c08c81bea8c7170ca315999940214bc6245271a4e23f8c93184af24cd13e631a85ab09f21812938d99924e212b47f65999895612c47f25997812a038a79dc5231e7566561fd97a50801664e665842d19d166464b6871cb213187c3108cce925f005c07f806282ab03942328f37125e055278acf151f7130aec848c2ab31f0a4418c5635874a0e7c1974a478196291aad9c4452c6a56cacb0d6552c11322e3e28c8a820f0bcc083443588ce10d2c97c54b0a9a27c2c7bc08b022213d4c7b4d238f365c8a2cbc3e90b2d16ee2dd8d2293270d0c4c958bd811662f2abdc60f2af5538e2e494e2a907184ca4148bd805222f2c6bc61b32c1019e3088066a14f0fdc85358d1902245ca072c67901c9625633d98d0b0f7098cc4a4cf184be33c2b65c6812d954c961409324aef32014c974d5d868635720f5c37b03d52eae0888baaa6db042cbbc4bad868a2eb2485c49f26d91fc611b98d68cfb19f4485435986b261ea3dac7b50fe134163078d04b2571884b59406b908a01aa6fec5f91bf95ede017992a9b030a2c6c04a7d853229f204dc09b2f6d4ce63119338afc30b8c16c8bf8a6a34c143329350abff1474aff55c9aa5a5722a61c6172985520e2e29482a69b5f849a6533f819e4cfaabbc6112aed33c637b8cf0b02b02e4c0a573780ea5cdab8bc6212e2d5b9630e96e4af930fa4be456cb805210daa2cc87128b263c2987d6cb03f2015c987560d8c1e58329d2c14d274966360bc9638b31723fccc4d4032d3d5e1e1de9786b30f00acb145985845a625a4acc6f7010e241446a823c917b1a0445e8958ae5f00dc2ae84d32e5e594acc1c67b03a15bde1ad96f722450d6e01084af01ea02b20a4c35b0292340a9bdd37b25816606132826b1ec965fe19f83432321595eb2b9224ad4717c4b51497f8cfa25fac86c62707b55dde330990ca253) (q (ReplayFast.packedGroup 6 0x224e0058333111b0e4c98895ee9117638c90648898d1e5bea436c9810baa0eca340c83915ad196e41c83b92fa5195e420923d070621ec8d9925929460b341248095207514ce2b89360895b14dc24c95c12a4511163bb98d6881310349e5908311fd0c960af96468417196ccd18eae83b32cf460141cd834e046c0e241c98ade15c41bd83348007000c09fce87030a36f2001c1c91c8a000c00fc28526bd000e10588d7066e04fc001888d003e07640e688d112da3b342048ebd0cf60b4c19b856d1d863b4c74786f5064a117c7468ea9094a1114223958b0cbe001ccd6823884170cdc09f8003111a007c0ec81cd11a225b446b81c91c8a2e4c142820b081315b47698ecd0cf61ddc37a83250e363aa425284af0d0e378c75b420b85a61e9c7618ed303ef1dec5d841d98006385200fc2630006072472299a70496235c707986d0959000e46b81c91c8a0d7c00f81d50006099c34084091d01000e00f81d500060d7c105813f11ae072472281f71d020764204d86d057636220fbc01f0416235c0e48e450b5616b4299820b11ae0b4c0fb8ebd22d107de001813f11ae10241058ec2803f000c1af820b027e235c0e48e45003e2e4c14081d90cae235c09f820b06be000c0e48e45003e2e4c14081d903ee10260c28db91b6a102434c866f064a56ac98f44098ada36e46da8db10d32449c97684a508be56b20fbc2d30f0245a20ecc56d1cfa3a0473d8ebd0dea1a6433786c112be251c192871b338639da00fc5ab0b5a092c13386811e5236bc7408e7b0d1e362c73b801f0ef60784358802f26a234ac6c480fd03ed000e1af820b11ae072472285ab0b5a000c0ec824b08121a020ecc00306be04fc0e48e4517260a040ec855f911639f20ecc1c91c8a04fc0018b93050217ac1af820b11ae0b4c2fd8ebd06a60d9c43581d90abe1f3e0c28e848abf20542b687a717b907666dc8db31b5e36b46dd87b1108e3e6a001c39706be157c34081d503b217ac105813f11ae072472282d30bf615c43e78095264e004c024836710d63004b7a886d00062224445c1851b69000e340809f0bf215b42f580031a56449c97680fd325e1372444c847056a38ba436ce811d8a211c76847cf91ae084c3e78e2b056636623e7c2b5057635fa340c2670cff09ac73e455f8416235c0e48e450b5616b4299cd8b04261ac2204c68f1b16078497b86b0847b36d476485751d3d082e1af8e87047a027c1058e230812061473944099a6a092c117802f013e17ac10585f91c46137c09f88d7030a36e46da8db11b4619e4192802312d225ac79b88a30866117cce389e1015a044c0428d74847b027c1058e23027e235c001823d030a346211ec09f0416388c11e8ea909623b3211ec267013e082c71188d7030a36e46da823d1b6219e4192423d802e03f44b588a3056a02b46d38085042e1a949828d74800739f46958e811cee09ac07e80170cf212c4192896912d6226445180ad00060182105c689039239146c5828104161b340f0800925e5082e10581c91c8a2fb42529325108a0a0438086890ade15b4743989906da4bcc00481e10dba4bb46de801f1d523b5c4c98e70841707247228281027e099c1168b92827f235c0e48e450b5616b409f84090406082c11e8d8b05021ac469a8d40847b10240fe8e148417082c204820303fa235c2b685331b4a08f47078d1d1c16452c701867909620c944b48f37262e384c1b181851bf514ce299820b0812081446b835306ce157c32bc1851b65157e04f8e231d9a06146dc8db11b5a36ec34e86f50cf20c943d8886c8a67102410288d7013e0d7c6d78e7d1d0239ec1a983670dea1a747118e691d0a39dc3d886770aea250c48689028417099c135820b334e0d7c73e420b85d6099c1258409040607f40fd81c91c8a15b4299888d1b4a08f468e865706a20d8c6fc8e1322961a0c380809f0bf215b42f58e030416264c2ba8845142e1d1c6ee87408a672fc4ce64409827e38c2192c7770dea12c438d413f83f6235c0e48e45066e15b46f7801f0812222409f888f0d4a0c94cd38533041219fc59a914b06e6157c78f87cf119e366475188a3010a03cc25880ac8abf0cdc74f835106c61a04737855f1d911f3e2b6914b066e19ec78f87770dea23444b6871b0962196c74c84852a3a376233fcd151a7514ce0fd888f1c1e12b615d8d7a864b15bc690420b894a12b42588e051c161e74380828526d504fe44484091bde07ec46b81c91c8a0cdc603820b0496098ccd382eb05da4d447078e071af60d441b18df91c26222c09f87b10f9e0c9447388e9121a24c4449867f1c061a3429947cf83f634ca33fc67d0aea1afc3e745338ada00c4225900908be11ec25285331c09082e2048c07111237bc00f81fb11ae0cdc696820b06a20d8c736867f1d8204fc46488e3064a34ce1b9862c9a5b301c0fd8e0f0c5a0e0c15c8dfe911310246f788890d4a06146fd820b1cf5301e603820b041234ca603cd1d041e381a444c40903f6235c9bb81f3180e0e0c4444c07980e0ae47074c0784120ae469d48899bfe0824696440988120c9c8b381c91c8a10246c581fb06ce22246958d371a7e09f41358f29180e34c2444d16706ce072472284091b1637bc0fd820f06be007c04f8e7d1d0a39ec1a9888f1c4639a46c48e77027e02140218575111224144815167830a) (ReplayFast.packedGroup 6 0x1ff43e289972d29247e05388b9123e56ec7304e15881e23dc47f93d928066492484c61b0a52029c38884b91cc11c7633c8db312121c7220bc417018d384ec7f98fc9c1f09c4b7b4e078bae2014a8f4e058c3655aa701cdcb2a7234326f7c5432ac9378e1dc815326ba377695d8e929b73108c8794d7f809213d408b8d7e91b71dcc46d4db38cf2008c2194d998ee656b26bfc09501cd35ee6bd8f3f200e03dc8744d7b9af603ec0818ee49af73bdc07c90009a7743a477d80fd1ee534ceb49813d034e03b2696c68f051a3634263828d25da3ca4114849083a319d410681d09a4b197c6924d2b8fa61efa667c62709b92e5e08796d290fb20bc373c3a5310506ae00a8f7721b2095c85a41a98ba216f2028c69f0df61d9c43e887b29961a1c0d481ab00a24c64049860509862e5c66741a98d0e4b2c2de86e70ba2112cbe293190352130a690c5bd00a301449914d1d8bae122a68ad1171ee533ee3478297262912e62f185e52a1212e258fce532da2170458f4c078bfe17bc8ca4947928e446a5f6c5cd2e712fa641f884127da5be25eed629000e5b4a5bec8b10b265f624cdd20d20760acc8d9493d800e573a49bc7350172137246bc6ef24a12236ac488d690a31704a8646a182a62b82288c0092b4505b60b68ac70d42144456946818ba22232288c8510d022a741e3861b0bde2b445f6953328b6585c0bc89bb15922b34288994515963bd456748518d022a745be88510d022a741e385ef100a1744446883f073a4fb466083a70836107420a90d72185214654e868110620f1c30d85ff0bde2b3c3e681530b8215ec5f4893d126e142445d899b030e214404f870f095e137456546a18d422a72474c3eb18191a860b68ac7180e05e434083c717ba1a842ea839d19f62acca9b88bf11664d744748ace99f72f74603839d07d62aca350cad1180e1a041e38df1159e2f7434083c719f6444c20a8cc108420e9c1ce87710d4220a45ec9131328229c267dcc070d020f1c6f88bdd02f21dc430d8423084e483456785d10d4223a4414894b24a21e143214c0799f6301c5f6488d911a1f8c4174c07980e33ee0b68ac6980f2f743018a5907ee33046038e3b214e446cabc819121be312615e90c8980f1a044188bdd036e301c3e687c10ee21a845674c07878e186c426899f331226ea5eec16d17ba2b1a601c5ef0c9d2fc6a268c0c97bb2a743408b7d078e186c4188ad50f8e21344cf88b9127652a45ee8bed95a238d452c4bdd878e186c41f88390bde05e45688acf29762fb25becad510624eaa59ec5c90f8e5ffca7d46a1900a17ec2f786370ba25034a02882f2e720e9c01d9663111a050435086ea9327108c82c4947884648f2449d8110f4e223634386852809222e4a4895290db1f2c65d47a98b6e221232bc00b00f513ce307895a881b662c9ff41efa666213a0b6ca9d1072101c1eb868102da07bc32b83a909e620141dd88312456103447c93bf0c3621343e083430f5242442e8815e8f5320bc11694288cb706941fd465789e620e420383d70d0205b432d81ef0776195c1c2923c8caf0e7c402883907ae20fc42086030bf617bc31b865707f20e0c0e181bf0baa192ca1c994329a604b409881270a8a15443d4886d1116056c464882f11ae0d5a445c0070012117412486a32cea0a8c958486d90da001c004845d04921a8cb3a82a3105e5e0cc55486d82b655a446495b3105e235cc4d90fd11251ea600780110016052c22e824902be6694351967530be325caa346578bf618dc1c9888d10d913ce41c840707ae1a040b683bb107e0cbc1bd923c83df05b434083bb1072101c1eb8657075905b6203816d0d020eec41c97d082db251c279839f07ba251c408816d02e2180c0da84f31072101c1eb883f11161ea4b76839303de08841098219167a071c08d959328511ea644583dd128e05b40b88603036a13cc203883f107217bc4c9935b0b4a17340e3811b023245e45be95db0f52565ca0b4b7d907e17bc9f695970f5d264e34083bb1072101c1eb8992911705b4203883907ae1a041dd83dd128e222c5ee81b9102205c430181b509e621042fd86372bde2cf45be92a51c5263143f984fd09ea496c2de92490f8e1f34ccc85d319f52f760b88603036a21040e3811b0232037caf7920d24921da43c2869f24a1222e4a3816d02e20f7430181b509e61a041dd8839080e0f5c42095ef17ba071c08c80df0ed207bc4454bdd928e0f743408839080e0f5c41f85ef167a2f745f6c5cd26b52f761dd87f31892496a5bed5ef1022210441c8393042638a4cce4b3dabde05c430181b510222104714815e82db251c279840703860e7c34083bb10720f5c0b685cd13271fcc4c9416d880e06fc0e185ef07ba251caf784f3073e204434083bb10720f5c2fd86370c96534c2a28b3d2c6e1aa42de816d2e72264a59ec3dd2cba57ba4c9d25b0f8e2df2446c60302e222340da44f387ca13ca449d71b32e12236408888c89e7251c40883dd1072101c1eb883f1082180c52c8171036a13cc0e398a50232043444998b330be257eb758a8a89e70f744a384070766180c0b881b5102221042f785d5328657bc279864a928f0f7c5594943832246ca498c407075923a630d88310bde22cc9df818b29e22132473d439037d235e97f86933135232641486a330ea0cf2436c86d0385)))) (q (q (ReplayFast.packedGroup 6 0x2514b338aac934b0c449eb961b0e6220ecb4598b88bef092c2f885fd0bee180c634929f2dd602344d2817e9e271cc438f935f2dd6043495c94650cd53b3e04181bd15a1036e1ca80da925b2b64566892d1595147e28f960c9d97151ca0f4e4dadce39347ec825123c53936133824f1f5d036e04180db0e663934b0880b5337d3936188808301b61ccc718842310ca0a8c1cd9575001239342ac8ecb0eda1e9a765c4230e660a8c1ce8ecf049139361888e009c6304b4c5787ae9c0304dcabc87aa81b7020c21180da9bff09441278fda9baf17fc8cb94ee81b33e2c06c8dd704a23f526ebc0d923c2099c7d540d984d209ac1298fa28107020c20a80d8966300444d2c00b018916c6831905c8a672174a8640d9872a16c404180d906220e6c299873310ca5edcc4b80b50265036606c83110736020c1c1837b072a16c412595470a66360c188824b2a8e5bac39889a5282a43d24d2c24b2a8e29bc16a92db2a2e432a2d8c0830b62092c2998e3d082a0dec1888d830e625bac125941521ea2a72409d47902bd2036bb193b303be1e9cba785b58cbe19843b745b181060fcc18880d90b621ccc1e88865072a0e6cc5e97b7312e001c05a96bb01d916c606c80830a6710541ca80db87363ffa06cc0830622036c1cd80d881b70c4439983d1039e31a4432829f072a0e74b8d94190e1620f42b697fc81b32e4c1c18abe81070c4421483cf07a20e6caa380d901061e9c3d593b301b6044408b8cef06575f545c940db86220e6c21483d1079e036404187a7276654b44d595890b61020e188842907a20e6caa383cf2a5a218442e88590e625d8c04189ab0b6252fc1958b310396364c6df80db18550cae188964b0656375c06d432b9c8a37fc1268e4c81b70c4421483d125060314005802b02fe04ec2a3949681070c4421483d12a5a020c19585b12982036c06b85328b63076488d4533934a03b2195c31108520f441cd83cf2ec6551c39880832b0a30aa041c31108520f441cd83cf2ec60364aa3832b01061a943d68111022e30ac5c98ecb1e2614cc1068209243914ce8c782c522ad020e195800b062210a41e7885d10c2204c2d4973902be020a195c3110852216442e94eb101a1efc1be832b01070364188842907a20e6caa383cf2ec64ccc61581110f5a42f4863808286570c4421483d1073a0e6caa3885929d6217440687bf06fa0f3cbb1872b0e6221840af9415005a38c4376835718562e4a0b9c3410686419a06cd37b246616c4188839b08520f441e781730a8e0364195958927661eba195c75d0c6a218442e88590e621cac195817f1c0216b4299953886574ae4406832b0f7d05cea968311073648cc9bd94d50b624c4421483d1079e1dbc32f869f03be586cac4886110b205cc409800f002203b20b9c5af0b6a05cc700809301d95356188842907a20f3c330871f03be56229bdd23306220e6c2d8931108520f441ce9547079e54b431c905327d24f9c0b894c10bfa204c3b7937b286a5064a8083930b4e5352919c311073616c4988842907a20f3c99948138cce204c9195333972643cc8648abf040a4ecc8984abf957e43ca2d8c31108520f441cd83cf2aee16c49999589862210a41e895888b63218442e88590e621cac3c98791027204eca0a802b1aaa1134062800d011a024403e99ab238a18142d88488ab13551ca865577a60e07740178132aae7474413291f6aad7455c9919164a6672e4c85d933317cd54e642e88592a71551e9a282411c7a04e4099800d0012156403e54d58c4a0f441e79729297a5ce442e8ceea577054ca5492bb29a954e63df94eaa8f353bca3c4da982a618546d494a8a5ef054c5675195a32a4bdaa86c01521b25434876551f8f561e9c2ac8ecea1b3005486c550d849a42d2a84d509330242d41318f76aa1342a4c228f6aa9e3037cab94f7f884630aa677cf7f19dd52fe1e78a9ca97b1894aa5928f327152ee312858ca81b054c58d51f5a0de09ac7ad51cfa39e3ebc13591f4a7974f2c128825f20f54f2e7ae82531ec14eae12182410cc2582a9abd28f28094c8e126825323193e7e12682631f613e0699191649c471bec3c8935699df388c7c0827119dd3e067c082591f3d4bde97b915ca6d71cc40615063a22e094c8315361948a5d129a8d75d15a94cce0e58a8aa64f004400580bca647474412b8fc4a63f488498ac2711f894bde9088259238d4bc6004976aa5633e3c8b2825122ad4a964308859253d4736016815aa32b46548bd824d23d1465612994bea2f31a4cb345169805e0772560c32f065a19a456045e98bd217d4431516784b241ea88bd07320de099482d50c3806e1dd2841c4972aed4026169810301ee3d4a7dfc2d32eea09941318fec9f37197cacf4f1f8a226214b7e4efba26e10949104ef78ffe62c2772c3672f053b4ecb994e09da36684985876b334259da5e6cbdf0d722f32488c01112213b164f389e10e2227a275ec62730513ade4cf88b9030d2ede0b6955297472e8c1f68bb69d5320140b688809d4714c48c14e999efa061482c4e9385fe29c2747ca77085a29ea740c3372e0a01fa739c3ed216d39c60b699509cdb15043b44e538a521c4425c4e318b9e01cc2ac976882130294084498b83724eba363c5270d8e054c4a588b3131538ae2ea8e409c473dfc8b091cd04ae3efa4cbc6131066) (q (ReplayFast.packedGroup 6 0xcbcc56885f865a20ec008800b293203122f4c0ed101a073c1888cef297e0f3c04185e910be445c19f9149082a0ebc063914f10521ebc8a881231e0a083c5d1485f81da217c42b83cf0622057ca0a85832eb6154c26b86af0936204a2f4ccef0bd23c941a0834320b60ebc019815f310a5054c3385d1236a63b499c94ee901b03b421183cf06222ce4abb8415018e20325b2cfeb06863f2259ccb3901da0f3caa58423039e0c443b8822d0146586c5b291371efa437c678912496cb189438f957f26ca5d3259cc0ed079e552c18893072cd245e4344961b282a2d92076c0ed167200d44af938d074207824afd57f2dc6219242dc31102221ebc358ca7d07425b32251c007001a0312195c0450d365c9a123c071047103b60e7831112be0c441238c2d0d26318c0f2802f01da0cac188871f094604f405182130f2617dca5e866b0b4a169c35844a386220cacb0d8c2d0d26318c0f28009005e1c7c251885b10aa03b400581b702fe37fa251c5f30946151c3d68dfd026d37fe8e2928f0145318e1d080ec985b03b461683a12a9530b64328c2d06ca5bfa5bacb75241a61447e24c2d81da2d96a5d80a281db0cac7ff8f29271a07840038009005e00e45b28a8b271a0c440e780d90e3e1e4c09e8137036e4c4407694ef2f7a514c5ba848d083a318c7878c2d1913472c7de825b2409318e9008fb904b64722616c4672cae3222076c75d01d92d967ff938d03c2001c04181f115160c440e78b7523a22d947e24b9b84a2099c8ef4b6584b64824160919a8657073c188968b06562ce469a8b65036e2a2c4c6822d026e03647ff81e10f220e8c1b38007001203b46eb88670bda465cb1286ec96eb37fc8f282671f612d9669a898d02792cfe59f91b70556466259fc2a9056247aa59cc311039e2a2c366d5570d9a5e7c90646cdad5a093c8b24559962e2a2a195c1cf06221e742ac812702462634366832b162f395c58b8b39049e09a48a94b39a2c209748a44b179cae5bbc1378c2c8d9b1e74b4580a30d9a18944f5d4ef10d126361168d908ab30c443ce8247839e036454541cf967e073c18889eb048e2cfc5b281cf16ea0c44c9b93810f55091e5b284232d16073c1238a8b167e21941888f891a6a38042ac8b17167219944c64b65839e0c445cd82478c4a073c12387029613023c9b392c710d12bc6b618b64848f108c1e781cf1e3618945ba83111612217442b82470ab22bc2584c625039e2c2262ec6670d921fd25cdc0a32a8d2e3e3628b8195962b3ca318ac894ef29d453c87c314ed2dd618885530e623c6c3d5938123752d3e27f959d1e36140259fc1cf0e3e090a59cc8650d2619ac3668b37ad7a078258bc6690fb65af4b714af195e20902584d43504852bf67e68fb704c23e1a123c7ab2b3a091c09c4af18012026428891c52ad127aebb887a6931b028c385c8290dd91a5e35797bc839f0c441e8873318d221940e78697036e1c2c4c680a30ada1894302883d2e36629413f97b70265263604183d10e660c444c68697036e21941d7930106ce5bc478887070f5604447fe498d87a20e9c4f5469791961a5c0418e4f167d232e1e8873310ca020c18893ef17364cdc051938d0fb60d9c9f6951f2e351a5e1e8873310ca1f0404183110d2e028c4f583af11960d9cc0a96f1011e1db43d587a70a12156c2ac85470d662c7c578898d159d2bc6307863f129a2514b288ad493d71ccc43288290f4e1c1c3b6971b125b0024c4b48cb8d2e028c1e8873310ca1f040418311075e0d9cc0a96f1011e1db43d587a70ab2151c35988ca8d2f0f44399886501060c4431298e50fbe63d441889eb0d66586c3d787a72fae151c3a58697156e2ad455e87c318c11a5e4968b650d2e32ca496c92d15a927ae5688ad529c62b624d2d757159126365788b0900ce2bf2465cc6118ba318c0338c5e8e074d7cc4588688d5f1eac34f87ae8bef189441d87d910cd076693982c12379020e381873326be020a06dc5110022002431297392976173cb2940838e061cc43998395131a189406d808308460c440ec8867107615fcb758be728525bb4b9d83332976173c00596528aff50546aa41d98e061c7c39587310e660e6c1ca8083083a2634312856d01b606dc211952d062221543ec81d90afe17dcb7589eb2506181478984a28aff1f642b68be711960df41c498c90afe19ac3578e97166e399a465c9a5172507664c687d90e06215438f872b0e660e6c1ca8083083a18942b680db036e108ca9683110f22076438f872b0e621ccc18885f72dd627ac30292831d96128a381c39b072a020c20e898d0c4a036c0db84232a5a0c4443288690fd21f6441e8f1111965bac09396110e061eaa465c29f119607665c981d930723ce2465cb930f4e232c4d2c1d91e71263606d808308460c444c68a8b0e665bc414f80af024e62ea4c6c39d072a020c0de8ecf01b606dc211952d0622057c4d2898d16722c5c0db841d07362d3c1f88a54969f29bc16a9214962f1f0419e841d06fa0f0c58b81530696298c1f8916e96731f040af8ab1067a10741be83c3281a2c5e83b9087056241aa4c6cb1f2a5a2d3c59c81791f160f0c78583f1162e2634b334b3982be295453183c302a639d4830839b03962ce25a7cfa3169e2e3c5ba8b81078602acc514fa382f23e2c1e18f0b16353e2e558986b129a) (ReplayFast.packedGroup 6 0x632443c3f11bd1203616c8fc48f7f0e64754475d8f821accbbc47598eaa516239fce8f14e904d627c81348e472f345f1471f854e1c7c14e46d790b61b5c153871fb0221cfa36bc74532e117a69a28f8887230f34b8d438f871e0e44b2444f9a5de0dba1ddc7fd15f62bb42e586b93002249a1a3c38b0712592209cc74f0ea2342209ad74b334a55d4970409780aa16ac30284f9012d0376b2c96ca816b345c264954c80e32a1c3998aae80b7151c06f805b026a06dc09c8347061e0eec36b80dd00e204dc2f4875f0f2208e438f9143016a07b43ac471f81be01c418782390a8e04dc391871f03f20df4c6445e9861e037c2a381370e4659e4b9885031c2217b42ff849f016a17a4335874710ce1ee4c6445e98cc62224345838306630cc419e40dd8a8e037c09c8347061e1b5c09a8723036e01c406e83ad0dc208e42f480df0e46151c3af81f9000e1d661fe899081bb0d1c18780df0a8e01c409b81390dae016c06e9367016a1b345f346d7ad9a01c409b45e992c6116c0fc4347826a06dc1a383a88777056c8e68033026d0d1e09a81390776037c39181b70a8e0ecc40483472e62140c3d6837b0bfe127c34188290f7e19aa1a3c05b026a04e41dd85e901be1c8c2a387910eda1d6436b875d068e216c08f8887101a1c7c009488790b602d43668b9290b75bac14e8b92868f0d5c8e698c905ba340c9069225068e45923aec75d17291b5e36b96828ebb0d5c08f96eb053a2a1a3acc1f5219e001c4c847238eba519236bd763005e20322f4c135036e1b5c2f48bf88daf04d40db83a9076620240b8805b02720eec06f85470c721c8c36b97310a06258c3d6837b0bda17e42ff85a510525ce43df815f11922a7a36bc13901be04d40db805b0776151c3b686d7026e51b4017985e8daf037c08f80b5101a433c4c845e9826a016c09c83bb04965d8c97986cc877706dc06f854706121e543cf96790a06258c24f85a50b6e11641d9882f21fa4e8c3a34139826a016c06f854702721b5c1dd812506121e64a0385031e3613b664b8a8a8777151c3d5885b01be151c09b885f036e1d743ac84ed27020ecc2f483ba90bf00d4b5743bb8eb21d740db80df0a8e13b442f8b930e3e2fe460081f5150e0b741dd485b836e04ac08f98af1f120a9c5c98bf9150e0ee416e920c8daf04e411b830f01be151c09b81390dae216c10b880d2cd1216e18780df0a8e04dc09c86e1026a06dc02d885f10b61d7c44383ac90bf092c58b8f1b2702140a42dc1390dc2037c1878547026e1acc09a81b700b621e442d829f016a1db4708485b97f22a4454a8a9907ce538a364c3c1155d13b6184971a87770eec96d4139826a06dc02d80df0a8e21e4b0887a50f5e1d7c3ae82d302560c241878cf7027213b464b8b93150e0ee42d1cf3522ee083492844ed9ffe552c0ee84db091a49c400381f509da31046218beb077e0f9c70a8c3e89db13b46008c050776631c81a44ed876e04ee7ed925704be479209ccbf9192e552c26d927115b904d602d80df0a8e13b43ae813b000e04e442d83090f2a33dc0fa81350b4517a69d18864826b04e471f80350269168e2d18135192e00c4ae2927117f9168e0158d83289504ee2a385a280b7037c02d85e90a8e168c3648139827600ac09c485b861e01c409d480d81be04dc05a91432e6a5e3238fd4fd0932128a02dc5e901be151c1ea83d706121ccc02d89912e6202d43b68137005e0a8202dc5e907aa0f5c39983090e3e037c2a381a5101a016c14a8e31026d016e1fe876d07aa0f5c39983090542047c8a1845b0706016a406c7330612151c3d5471fa5120f5a364c30907a917a606f8547062206dc09d81390056168a276c0df0a8e140c4b1860109d9168e06f80132e6a3a6ca7e453396625d820e7c1cf0a6609841318fd88a67420490541cfa2ea458c1338f8c81db092cb3e8b1681070c4407683d1039e5b6c39982a3016a219404199852c21020e18880ed07a2073cb6d873310ca0a8c05a80af18d2020c21488cb330a216cb80840481db03b45454173a2760d2c82c40ed81da20340e783111efe05cc07683cf0a66168c39888610afe028a2d1c08301da0f3c299885f02e652fc40681cf06223c948ac8341068616c405194150066154ca4c815b0d5e301c631453381da203421181cf062214ca0b9c0ed101a0f3c0e78083062205cc42e8cef082a0ebc063919510521ebc3d3812317b22ce20b9c0ed101a0f3c0e78083062205cc0af8625286a168ca0a85530e6252643578c071025168e0af8cef075e124e39587312346509401d95212ca505ce4068173039e0c447bf80ec82e70c44364961b0bd203b4a5f880d08460f3c0e7808310be2cc420a83af018e05cc395871f10c22164a128d2b105e3b2c2d085a325060314a4b802b02fe124c1ab8ba3234a0aa487246c981da52fc4068423079e073c0418311185a217c1d786c9104e54e40b9cf2502e64562631cb3129de526242fc85f065d30b6677879d027a04e41d7882700925484364807d00160cb4a9c45e981da203418881cf084617a46154b3986ae2e8a2f4c0ed0bd22164430871f0e624d9439581cf1c8a203421183cf01060c44598832d082a0ebc06394252a721efc36491b51d96168c94180c5292e00ac0bf849306ae2e8c86845e9901a03b41e781cf01060c4467785e922b2))) (q (ReplayFast.packedGroup 6 0x3e483b82311dd9013e003800d009e02fc77680f11ebd1f5e2ea94ae8f3b0e641d28c330f3a1f043f287d706c62aa42ea8407100a24ac4b099490c2a15cc4ce97a707ba17bc968945b034e56cc53c82f508162e3c47c4a798e7e29e40679030955317542038805125662744dd479d873217542038805125662743e189bb2ef21e742ea88050ae6652470395b3074a52bc80194b306a20d4c3ab971b301e595a495d80929a51e763ce87911256560a3e1c355295d0ba63ae82e90f862aa4038c3b5077a0ee41e086c900e24fbc4324aa9880e064c0e1857302be5afc75483dd15511f0e1748ea90f860fe452c47c385d21d743ee84070752325c9f786e102da581c70398190ebe1d2c203857302be2b443e1815321220f5439983030f5e14244d28e368f872a9455087c31545325e203816d100a5f041d496070eb63aa464b882b080e0f5c1ee857302be2aa40a98daf209e4c3c0e381a720d60c3c7fa82b320ed325e75483dd080e0f5c2b9815f15525c5456b4aa9a7c22aa2174c2e90732101c0c981c31f450ba61748399100a101cbe1920f1f5e3c2a174c75d05d230ce1de8faf082743e454542e98eba104ca97989f2c121f8464b90f907ba1d2c70383a515162b4453b82e918663dfe91c8aca9a0746cc8d0830907b1104e20987e515a24f841ee899c88272b5c70396b7100a101c30a8ad12fca4f844a5895507ba4efc4808881082620c4301883f05a6213c38793a9105e1ebc2d48d03035d3c8e9e097e49e174f845324b7d82f22df270bce1713f92df69ae8b7d1e1537ce333905a9bc707a48d04b1da82e581a589c64112aa2404a4f4a53877227d24e2cf23312927061e08cb092f70f0465b48c5880e0f5c364911290974eb42fd86a28f1751c4425478982a62c4a3aecde30f162b4c2ea84070f1206fc9cf94a725a20f742f7861f2c0e1d2caeb88c50782103c47b875d148a297cc7d89c0918b29ac4e594d116051f761dc8a9c8f13575c462952f275e069c3c483b50772623c3f08a9c8f1338b428496090e9654bc1ee862110721754402840f11fa25d43c487d30fba1f842b9815f13762a74b2a8153159a033c7fc48c59f5e101c2b988c502be0f5c484cf8b21212316aeb87bf1f5e25ec1ee840f11fa25d447c88b30baa101c46286b315ae26ec4848acb1c824aa4566934d307d25eeaeb85d5100a101c754888511021d2c2f7864b0a122314359878d12f6240481a48c5aef20e941b1831b24191efe1fc87be8f17378c6f9878b080e071c7c6478babae185446285c10c8225244aa894f148a24044ba89c531f6299c52b8531163a3ff4b0483bd07721d2c5298a550f161c3c6f24b1d94ae3dfc53548c5b29e23124e2c9b9252626c2462c9c514ca2c7455e8b2105f623127d1c3fb241e446a6f1cde31f4606e4af2905ca0c3581cbbc83a5275a5d24375505d8baa3eac40285732b662694892505b8cd21da2815c73d29253e8e6f18df39be62b4456985c10c2a19044a7897512aa24047d1902b206b3ff4559502b877a0ee456b8a9d151658246f282e50e961c3c39e92970f153e8e5598f7f87823ff26f9cad107f254bc56b85c11be63dfa6f1cde320563e8c71685450aae14242ea8fab10722d84402817915da2bec22897b89f1b15cc7c6502b9bc62a442ea8fab15953ff6172949e9fab2af47dcd7e715512a4652c8ad315222b427d7c3c115ad2a465488ad69f571544a244b4d87720f045a6459b892e0354b20859b2b993e1e9498d5f1f5d067606a819c9bc73e1c52c81791f464ebc71685570a8a04c408d8fab1f720b945558de315e53ee62b9815f20fa40ac0a980d515493ebe4618aa532422a827d5c6212c1220e43f0977910c60e949984fa3aa5e101c2b981c307f63e361cc815f20b23e2e0a98a9c8ebb1c4447c88fd277e25d48f3875d0f0d07be172871103dd3e1e52c8ad715a60f041f282e5118a103ca4283c123ce2acc3e68f7f87322a72364c3b90d913ce62a7984e9e4b5fbc9c592929e27033cc784973878232aa473c8e72d4d13a63c5897112e6248c9df953b09d13c3e5e683f902e220442a4864926fa61e430190eb32853c16ba8829e9d9f001cc2a4ecb8a7a194a0c1c50f03053a6e28590fe8dfb201487e86fc9d2f4efc45991010bca4302747c0cd08a2145cb2045398a7259ac51b8dd69ceb186c1e387c729ed37a635787ab17d212646f44e6782f23836ba292a12f2d214e3a6885297d31ebc26b90c309b926765f48e0c90a7447c4ce88529caf483420f923c9c631d34a2c4e01aee2622cb034dff8c36447ca389638971b11441738b8c9a670e545db4ccf902218dc41c98192a8634cc6678880979b2f3471d4dfd8c1e5a7a6e6c0a505de5332699d81928d20d8cae44ccf8e6a154c18480b9265e333c6e687af0bf2127469992cb25a937a624d876e9b9b154c39a932f22961eba681c1b50236071a678c62707a21cf4a944c978fc26062634c30707a210a2631c16d2c0d31061d18ea88e431c846e64c3fa73a53ea616c2592441301e9ca8e5a980b0f9c70a4c0185ba38525fec3bd05ae490a5f5d02d17cf4d9c3664be38692599a5e6c60326f90426296810896731d5428c987e9533252cc354a95878e4242548c3e505ca6102141c60f05052a1e05894d6932358e42f2911e91970bc4cbd48c98a62587a444c0a50786) (q (ReplayFast.packedGroup 6 0x2014567856d0ba21f9c1d28e07105e435c36a953d0bde581ca6c88810e961e5c3c8879914ee2f3c00c87c30b152f3e41786d50c7249c42248f03000e04f40d2949494ef101c5e78a7718662adc0f48d02979f101c4e08bcf1ffa340e16e8d02909f055c6828f8b0ba236dc3648ad115962b4c2928643129622cc48d93bf109e2b5a7fecc6f03d22f3a6dbc3990ba234145688acb1f5e2b4c292864312962554459891b277e24046db884fa3ce1f044274db79ffa2b0a427c7111b6e213a7d1d4e9150536debed94ad08564d3a0abcdb702ad379641e85890fbe17442b69739028253bca1286a3105d2c4e39e8de482f705b49be8805010221fc2e8856d0c7220bcb9c93dd075205ecb164157809e055c56c8acf267217443df8407162605b46618b772c0d2c4e2e898770fce1f0a0abc04f080e055c5678ad902fb16243ef8627107240aca72886682af2b6431c8f8b1f5e2b440ab816d26fa3ebc0be87d51f462acc3078faf16253e8e31193390ba215b421c81ed0cd62f2cac3417d8c1e502c5898ab282af183c2e8856d100a61dc3f3940b16262acc0ab817d1f452c4e5698ac905ca171c58941ed8a9a5b520abc56d0c7205c41aa815703da4d4a7d1c63902e20fe41aa81b501be59227c5c04f159d3ce61dc83c118b12fa637f874088871cc434889130b4a4aa42a7861f2cd612649679523095a110c5f4828f2c51385630f8f38809f013c56a4d5fae7a10b49204c979fea319a484c59500b521c675e96812cd5177e2f8942a8b2330bc4fd85df1879104e5a1878916d5100e6af9086809f2424201804f080e2b642c8994b08260fa443883990fba4f84203994b15a121c67c58ad08b2316449228ad68827101cca581c30ae6104c52b839902be5afc52a4413880e652c53283e31f464f8452a83bd0825164653583c11066508452b839914aa1e24b448e15192e29942c885c305a6269c52e88710aaa4f3a5c2cb8528422d6a806ce1915853c2e1388f6c980b30144ed4e15992e60da602c2dd180937761f393fe9213100c0278e153292627448494e71e160e643ee8acb1376029c6ee4f0ba9ce40344dd80a71e161f746eeca9d02a637745644f0b93764034716850929ce652487c8c33074a603c7858ac90c2a10b448f88ff21622aca785cf0b15894036ca48aca9213013c2038faf15b240341cc83d70ae6057c484500d9f5e2b5c41993c91565400e4db89bf1f1b170cb444ddd9bba061a785ca85160a273430a857315f258cc291891f11fe528270ac403009e385456c8ad11f160e643ee8f0a9f174a2c4a588b312924f648018f8d0f821f847c5897ca0072acc5658fa327a62a742f290f918665fbc5454f8da93220c49e98ab29c2b385456b8ad10f122a7270ac04f1f1a38547d78f0b87ce4f8270ac04f1c2a3c2a7c6d0bd1c2b2b646ded42115ad32ce97684da89e30b8c70a440395a63e34659804f09e238b49d78407037e1514098876b080636f4172874f244536f62b9815f20060b9483e4403a75e101c0df83990806483c9d78e2d02625e6a278cf8d19664ebc71685d50c66013c2b98407201a057c56c83e70e9e3e2c6de909321420ff40d284f12e2142e626080c2a01b32cc7c6898b009e40344dd4cb399662b4a831c8012cdd3c2e1cc8c649967418c027861519661f747858ad09967422465990b92515418e8318399156542f61cc8c6ca0c70cdc0278ad920c62b42858c3e30815421e8c58c428a3b1474843508987723092843c1070e9a61fc453500d8c420bec30a87e107322b6480683b510ce53cc559500d87321f845598621201a0f8c1e9840f10ce23dc41893f8a1030ee460e506987c6281a831d28b12aa240454e83e3298a0e9453845df8b86177a82ed4ad27a5416e538807f159214bcac04445906622c445d8444a09f508450344ad8c3e12b26e6cb7d1b9a2a2a81ac5372acd40c647c97b4a01b0f8c5be8a8b081e373447b85e527f13ade0528eb7223d325e0a98c96a007054c558459995a6166452c4f8d9f1a400a2ccc87903722b34a1685991595400e0278ad89f1b2b5c43acf8d15a511169ec89a1088a21d27fcc3e90b2616440cb92a12aa93fd617283e71dda60bc2074ff3ad8a15ea7d1c1531f3b0ee48234f8d90660f047764b41a8422d0277cce5b1df226ba785c5c11e153e1e3a783e71066513a785c2e507ce42c2776c74f07ce513a71dc4510a16248cab14e378c4e40ac1ea8866992f1f34702440d87be10320cec88107ba06725c7c3d325ad1cee39d91a896fb0ef4545497988a2142c4bc4aa9857a3e72027c04f15a92a6e0b6937c94f305e45b4435582e20fe44088355072525860dc8bcc8fcb20441fc81711102180c71d87e5036924ae0e38bcc8fcb04640e347d7a09e44242ba91108f3b5504393945e8ebb3fcc83782bf20d10ba6015905f017d066e2d18b9280e30a7cbbe82a2809f1d7417485d512c265243ce8ea907ba01c4027819b06f61f5c3e08b7d1539066e038840702da581c3a58ea907ba330c1d487c116fa2a945518a9b0336035477984971f0e230c4db892930ca5cda027c04f0f7e2962027c4070f3a01c40b696070eb61d2c754857302be65244b085d5100a18dc49583a9313a26ec53c87e5009d29e680683d68fcb054c55294c71545013e6d7904f034a069c2de8ff5009e11742aa908901f6) (ReplayFast.packedGroup 6 0x36c7c585d10c4a1f7c2c491a3286a46d401d84f110120e6420495212c56204a278c4070386101cb6c979082fb4464857834121ed036e0bd8097009e165c46284f101b629642c4860f029a2a741dc87b31166252c3df864081b713c42cb8589080e05f406d814d21025e142ce8b2282fb16240a68b4907722e0c20380db1fea2e1a06dc589234600ec3ef86250ba215b431b96091072621c0be88ed2bf21c9cb2980db2bea3c7a278c597194a2d8c55383b902f2183c2788b14918b025c0bd804f0b2e2b3c462884f0b1205344758a35126e24ac6064937909e16240a6887502f246fc7458ff9183d24ae1dc81ac91d7213c2c4814d16da2d0c7ce8b50918b213c2c4814d118a313c8408fb9192d16760bc859d151123165ad8b491f3a2e1a427c5890fbe18942e888052c1220e4c438681105e1bec9d680811a5619aa2cbc3990b2e296456c8ad327422aca2cbc839159e16241b09452881b2014631840d1c0d11c636f84391a8510365bb84098ba21f8c36a882e82f7025c2068f8b02f611c21f1c553126d05ee204884f02f60e7c462860f07c638641f4859715061b24b9543e3918a183c0bc8f3907c62a12462cb23248a2c820bdc409169a29945368a6b0c1e20cc0bd48ad8a16563a427c84f1faa21d470c900d2fce2aba43acab12fce2b12427ca6d14d62d04c308a56881b0e647c5809708e21024206884f0c1e21d41e08b2f1586165c1d28fa290eb21d49cd8ac290eb38649cd8ac4909f29ac2048a57284229b2206c0971f1611c4204884f13821034922939b18e5213e5c28b868813101c20488050ba21f9c1cc882f236a1b54a0b97c08f7f0f942c997248cab101c73844f787d22a5a278c3e511d5124ea108b8a88e3025c548440da73631c2204c407038623120d6c7b32e4a22cc0d643e387ca2544b9541ad8b262a620bdc3e70811055e1e08e04812f013c2038157012e17540d68621159e1f7c2c491a309e210340bd99492f76516c8da94351c0628dc1f183d529ea0c0c3b78492881b468c3ef86211c5a18e4404839902e24b4c340840d08e2380a0bdc589234600ec215814d080e13c43ef8e2d0a1218842ea863907fa213c0ad840d001e05ec94e83a92a9e14f4ae9882f25de1fec403880309ee07e43df8ad904720b4c32a484f880e0f8a3dfc3b52c622df232ac84f18ce317cade903089ef28848348a53151110363ef933912550f8e2c491a300761f7c71685d507c6553c41788070caa0e94a7a96c087c7468c2c487df1626131ca728864835b2b5c04b8f8b0c3a055c20383c10c3606b427884f73292516c1f1880902e21a049698e03089e1f043df840d27211efe30e95830a861424ca482e3160a25bc58843e389ee1874ac185430a12652420384f1035a0f8c56c44f790ea101c56c84f189e213da0d6c3c10c3a15b42ea8639080e22b4ca4958328b6150c27881ad101205c41cf83992c9204d403f83d7236645dc79a81ff13b513c630e85d5100a1efc278868102da330c3ea97a6915b0f0427b8a2110663bb450d44f78c3a15b431c880525a213c40b68ea910fe06840d292c109ee1812278c61d100a1a04968856d0baa18e43f383a52ef25ea435181a526750f8e1e08ab3159a2b2c4ab80a70f824f120d6d04f144105eec62929c812f055c027817b07c62b4431c8407038e2b3c2b685d10c4a1f7c2c491a3007613c4b9c8511310a003c0a081ad012e16240a68981156513c62c4814d234610ac3ef839913762acc3079047076a0ef46198a8b15a614c4b4f894912964f64ade93d3159620c475e409781ce20242de8459012e1a04a7743e382f6055c0278ad107c622b436484f115ad22b61f186c9115a287c503839f18090f8e56789bb07c60e6463583c109e10f8e3f385d107c522b650f986113e90f8e56b83e3115a415c56585c728162b224abc61b278d213e1f1884f081d22b61e09889115a4adc4a5842b029a4efc4ab858a89e30f9c278440d934224046ee417b809e10340bd8ace892716243ef8625286a124cc91417b880e05ec56c492b9bca38da456c0a7311251ac4a585e312364a12206cf8b15b2055c2068ad08f871e6c924440d880e071c495840d115a1f0c50348ad98ce0b945038c670c1e5a7c4aa8901316a31aa206c407038e10344dd87c3918a20142e887e7105e0b8ca5990f2881b26ec3078faf081a2b4a314c0a71ca622b20abc04f02ae18a40dc898b313a4eec4b98cab1f0e329a314c157009e2b3c3148589029a30043e191a300761f7c31285d10ada18e43ee9739310a003c0a08ab310123fd45699521292a1a04c7685471bad30063e18589029a26067ce8a9c8f870e6455983e315a2183c4c083bd18662a2c56987c314e2301ca6247c3a8ba1f0c56549818b120534823484f91ee23e49ec88b320b918a656b8ad11b7a3ebc559839f07ce300453844a1901217442b6862880b7128402d47c38a4a587a0abc1570f8606e49dd47c382ae013c65681b910f2262cc4e95e5277625cc96885ef118a444c1b190608c530e4c1cf898082af2b640278157080e2b3c0bdc8390c4a1f7c2c4886706c205ea0abc1570c72013c203884f0f7e1f0c0b683d70d923aa4462960729b2069c0d0875b207618a42e88cc30faa1f8c9f64bcf857e4792314c3d71d0e18a430295c3013600348f281f914ef0afc8d947c38f7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x69c2834187830e036c6e28354830f0d5424987d10b9a18744e38aff15e6148c4e383b92bae0f9c0c3435587721f4457c83551399124e95484070b9a055c4b984930fa2036c4bb8aab1b8a2ac24bbc4070b9a055c249844501b6371420385cd02ae124c56c44458fa2299c2228b2892e7013c06d81570fa225ccbf88407138e26fc4bb89cd12f754641d649778ffa64624b9d2a912e50d561aa8b2892e71f443ee8ad315920d56297835492630ed496b8b7c8fa3101c6bc99531376101c2e68157122635e4bdd89312a322b2c56c87d1159924c620381570b9a1874489945b12621fb4c1594052a7a366ca728a369263013c498496f8b9a1874b9480bf0a225b924abc05f14e1181e30381dc92a3009c4bf488d8bf222323a1c74316fd0e3e058838e926f197c62e48db8cde236a495c4211b71055600e8154886b19cc21a4929810a383a1adc27106b5247e08e8d228b77529406d45af8b5e16ea485c207314d074600d81d091ff12c46d948eb8216661a072c01d01c9231e33a987a916b22d406d48c5a93a036a032c03700c922b629f890a8c2f254c06d404f902a013a25dc6170975181e1af8606911b17b4923435b810a0d6a43ad32b10c9206602e8f3c9027142cb5c4743902a2d1a37fc6991b31165e30d998c82af055c9dd44f7ad424a3407b9928887f18742e682a7053e023c21f44e78c36299c3148a5e89434a0c21f415782ae2b5a1efc3e90b2d055e0ab83df02ae06e406d83c115b220cc1f3959b135e24046ee89ba87bf2b6427b8a5882af0f7c0ab954d0a122e64b0b85cd122612845818c8f09ce3282250c15707be55342ad8a1e833724a40cd43df82ae553428485cd1226101c6bc84a10dfe2acc1e0861d0b9a0b8c1ef818715951bfeaa6855b1375166681d82b3241911161f480db306251dc54b814d11f6164c686894527a10d5606d861d0b9a4d520f7c3df25b9055e0f7897b02ae32dc06d9473197107be0ab8faf15ae186c06d954d0a12173456c84f70b3226ec17d862915964aa47208ac90e862b320abcad315ae3ebc0f7861b0c52055c56580db080e03bc0df835515661ffcbda88f911f62514a2186ff15910d562e680ef0c6615b440881711e1e0e5c9a983552706416a0abcfaf0c3618a417d8acb01b62a743e3953f11f223ec0ab8945029a20649c1964283df2b4c4098ad7088a3ebc56581ef14b111162228813837226ea222c5cd080e11123dfcab32f9a29623d9cdc501b51d0e35c874d2962571a38fd54b327d1bfe9c1940b029a1f040ab46d78fda4eec30e85cd0ada18cc41c93df311e23b41e987432bf21bfc0d08882830f029c30c818708151b260678b788cab6644468459daa9a1fb49ef84c71b95165e9cc8ca9056a418a1b1c36106c514a6b9480b5264e056a1b1c3631a1913e605385290c325ed40c3c8f911fe22cc0c344f78782186c0bc83e912ee20cc3e08d0d029a4e220c3c91f2bbe061a278c5cd1f5512860b8881107f24df4c3c8603108238a40da41ef87ca0b9430d81ef081e179447c88b3277e062cc1391e689274e7c222cfab037d05663f68dcb3056056431093df11ce594a204c7551e250e3e2a992e68337125c4564143855a479206dc04f15a9025e40284090fce1f541c7404f809e025c06d819b02850e3e402816d2f4d066e2038d7932960e3c0cd8a62871f101c6bc8b1b0baa101c6bc994b29a617bc4b98445073e20241c7961711020f740bc8a7b28122c1a222c4071af22c6c20385d5329a534a1c7c4071af2298a0cdd2451631050e04b80db1f16050c0cd861d0ada17543198407092611143e087e70fbe1f542508b2925a23aa41cf954d11ce06fc44683d7024e046c2a8854502621c7c36b838f31a225ec16e92da894325dc5934493812e036c7c584930fbe1f9c30e840725a255340df82e502620f5c364920c89273e2c06d8097028618742ea8633080e3434249839917da5cec0a084010941066e0cd8b668927202430e856d0baa18cc278977911ce1a04754839f08930e14b89419b833611143ef8b6a888b202430e8407277655344738681037e1544701419b880e0f049dd954d033606fc0988845080e0f5c9fb414381b63e2c30e85d5012e101c0a18493088a4ebc71687df0b12468c47381bf02622fb401d83a91f5604b400784492baa4bbc32f95e8888b1114633865509ee5f9c62944f7a526231c4d78e471651111632a8445149613e463a84f7181d13e694988c7135e5f9c72d8c58888b11143e0897710e9111630d83c102f234340a6818b088a21d2249cf8b01b6025c0cd444587d211144d1414381b63e2c30e856d0baa18cc04b840709264ebc71687df0b12468c473819b037e2fb401d884f07523eac2a281310286594c22495d50cbe4b141ff8a3516ce342cc60925c8927025c53384931f16036c04b8407277655340df84f91ce229b227cc4f916ba15142ab85510b2d13e653598611681124e7c580db012e101c278859d1712124c633419b8fce34340ac8dcb0c3a175420393bb2a9a239c0df8fab024e04b4098954f09f2594c1d28361054e3e245be819a8b3b025c06d8f8b080e13c42ce83c116ba3be45c8459d880e13c43f38d0d029a3fd4536459796aa2d640c18b5689e31f9c68681591b9618742ea92d12ef255340df8fab2a9d05ee40285d521fa642206dc09702f6) (ReplayFast.packedGroup 6 0x3ae30a80db0b8a15a40bc80eb2fde02ac24b88b1116e291448e9293096a10b450440eb8c62282c0758a32869b036c0ab8a170b8a15a40f78631063e27cc4fc89fd01d74a4c0b480ea85df2884002c00505de07bc0c982e1080e65dc284881102f20d341bc83e105c220e40f78193080e65dc40897a5069a100c194862107a6623c3f59655080e239c2b044038a1207bc0bc82e1171e0f86b008a8a86f30c7c60f434d8a120b8441c862129ce585cbb3854f1de20b8441c81ef02f20c7c6048c3d1d1e30ba177c1ef03260b840ab80db080e011c1da8b7d197232b439994e70d2217144329977192232743e085090a86029c21696451945011e72f81ee800b07bc0c982e1080e65dc284800515162df4177928730e2319c2a18c60800b07bc0c982e1080e0d34cbb85090c4205e4318815701b6100c83283d3159e319cc4785690b8a18543ff929307c205a43e088bf11821b144a294270b3e15ec2bb881d06f2011c0a7867308c200145244403869a0c7c60682e1107207bc18f840323160ed4b8b8c1e880707bc0b4929301b61ffc0c982e1080e65dc18f8157183e539c2a1854f0b22324a1a6c40303de4dc40bc834d0c2a373406d834d0b8a31b40f782e108861f046cd8cb8880707bc0c982e1063e055c2038c11189a315484499770a9e100a221d62701b50ec630a80db0b8a05e4b178e5f149222fc0c295e283df07bc52c87b30761102e28a818687630ec456941878d72061a1d8c3b105c2539c56443b186c20b84a7683b105c2539c0ab8acf0c2a036c2e289bb15965d5c05385230772150c566849708da4accb22891912421f0449189011b36563c5be8c1a8773498cb0c8fe487630d8417094ed02ae1a4422183b507a60b84a7389bb077237721b0c31f153907be52c81ef03720b841b08ad910724df476980db063e0b8431098b710f206e4b1d840b009e101c56983b11de25eb4180938e8817307c60c8c17112a30521e0d7bd29d6218a1b0c1ef05c253b452c41ef95b226ec1e082e103de546452c41ef85c6055c56782e106c20ed4c4787c101b617140f78ab286c30b8c0ab8acf05c220e4310831f080e2a7420587c1311e218c1e9998f151602947e283610aba595a205c0db0b8a11121e0c2e10c420c7c54e83c120ca2df21e0d61705c2539c41c8621063e2a748328a8b05de0ee420583dd28aa220c2d395bf0f263bc21dcca8b02ae2b3c30a88f711f2248c45997870bc62b2456680cf300505660ac8c90869f030c7ed42e58b8a1f147f942e195ae0b941e080db02ae0b8456742e595ae0d3c17280db0f8a0f040bc83e52f410b961a7846b15b20b944dd896114b10b964dd87bf01b6055c1dc859d05ca2b4a2cec1b910f21f14be796a92e1251142d385ef10fe1d2c2ce87ff134a520a1dcc3c101b60ee4559459d95722adc9da8ab487731f142e283b888d70b8c235817907ca4e5cb1745078e261e2c2cb44f9893a584a235c46b15ad07be3ff81ee88d72b641a78a590c2a13e423583c115a618a4565446b88d63c3c27c80db0f8a055c0278ad325522b2435c852f24da568493a44f98782036c3e286150b8a055c319846b02e220449be83f9179a61e42f785fb106217fc301883f0eb6516c42681b525f6267c2de893b0c9215dc2158b8109271c8426b446b8782036c3e285c505c6111655983b98ffe263c40d434f82ae2b3a1a6c15719590c7e0ab831f116a2b3a18fc0db02ae013c203831f069a0ee456794572e321ae43ff834f0c4211144738a5c888b188422281b925b22ad4a8c8af8888b1114a8c89cc888b0cdc99b434d81b6055c1a643b9869e055c027831f14b20cdc1dc9519266d0ee651094ed19710d3e06d8157009e2b3c0a987cb07720cdc0af84070fe60f5c847431f81b60ee40ab831f159e5ed4bf194a8863f0c7c06d83b902ae2b3cc5180a715950c7e06d8157063e0d363fe9719159d0c7e06d83b9066e055c0278407159e171430a81530f960d3c1a6831f088a0eb456c80ef080e5464cbb854f16cd111619b815f0fe60f5c83f435587ba51bc759419bafba03540cd88c2830f1d343c6897112464f64b4d41598d7214bc5c68ca282af055c3d9835482af101c0ab8187088a056456c444582ae1f440c3844515b105662ce8158888b167436b4187880e18740c388e709f2061c24985cd0c3a036cc5b84450a0e3714235450782ae013c203897a888b111427cc1870c3a101c47383550c3a061cc5b83b90926173456584f9137511ae8448c4309f22812222c7d1183d061e24987d102ae173430e80db030e11145558aa3154214842838407273e192c0df85450fb111160c3846b10de1ecc222446b86aa25cc56485cd0c3a055c325850901b6013c203846b11f60eb4c0d947692e7036c1aa81870926173430e8a6d193a2be4290846b11f660721aac7d115a5061e24987d101b6061c5558aa315420d5443c87d9912a2a921aac0db0fa2061c5558aa10d72124c551852102ae1874027896f136e029c1aa8507a09a2ac21aad29b1fcd061e24987d101b6061c0dc87490a120d542838ac903721d24284904c8a0f036c3fe887915fe2bcc585845132da1d54c73435582ae17340dc939f10f2036c3e88c9d15f22ca444a8b10830f124c3e881570b9a18742b6818710724e7c32588ed0ac2380c3ec965510fe220c2db945f0342)) (q (ReplayFast.packedGroup 6 0x11847798fdb162211ae4c3896e88c35c3c4e6444587de4a8a1a8c00518f50c962b684a083070bbc56c8183064a2b5ca85839d15650c960c18325155e2ab41a88393959e1f141f8819a86a32ab4557817931ca38344db432583060d441928acf15ae054c30a82e515a90c96c7289c9064a272a1a8cad702f2383456a434d888a0e4a0c7d8e5139a1734aa689130a862c147798b1083070d841a881790c62064c0028ae90c3620cc0c18ae10d4215a4b4487cd0b860d3456d8995133e4aa42f388b912762b740c784a90af9060e002861d277655346bc88e7037e15142a88ae515b62b740c18ade888b1f349ae8443a8e20d32192c3f1064910461ef920c881f0ab481d4081a3461f7c040803b146e3684a1444078e9e1d5466e44038fbe057a1f4d57924b10f86169892b07bf109c88943d3906632f21cbc00518f90bbe1778ad1072e2a2a1dec6b90b9614bc3fe8e31124e11440c3891501ee11ba1dcc7cb0d72540a1d8c1bb08510e5e52c82d707a205621c9d47516550e3e2e586b91ce90de60028c84869b186c9c842ef85de0d345684361800a304a1aac00519050d460028c86869b2a7416b8a5903764fa42f88ad915ae06ec9688ad50c3606ec3e39391133e24eca5493bb159d0c7e3b5925885e3186c3e39391132a267c9ec893b2b4e65a4a54874f14c22b3cbdd8a6685df2b4416b8a5903762b64178831f03762b6456a984d2be24f345678a9d05de2b2c56b8ad30aae14f438889bb267e2b3218fc31f15650c963e3819a863f2a7440a975f15ae0fb40cd42f195b257dc9dd8acf153a0bbe56b8f8d15910b860028c8085af00145634241b15e3cd20f7c325159d066e30d93b882b306ec88941578972440206dc1d5060608e2035d259128640ea027c00909f10016027806b01b6101c00281c303ce2962027c0db009e00141f3815917fa2b42027c15715b254640ac82d7009e05640ab8005077a2b6420383d90fca48320acc04f151501ae035804f0336185c4aa8901151626ec1f3997c80d70564035819a82b3055c0028407038e2f3456c4157809e066c30b895512022df40ab404f81b6013c3fe81590336185cc46894882b3036c0278005080e066c30b894902b2070c52c81e707d2467c06589ba82b3066c569861712aa24044a586c5123625249ec80db009e1ff41f390b7118a566caa8996d29122b5c54e85e110621d2c5668a7107a61ccc0ea830328fa5c6cb788acf093e22b404f887129e2269456592851375013e0cd804f000a101c0e180db00d6620452c406b8c2e25245228a5931f626ea027c06b15b25464027819b0c2e255448093f1156501ae0358a59000a101c027877100d62b6406d815902e20fe4408937d30f22f340f786031082071c0da810d01be0464c5287690d561a7c1c9839713060d4c1a8885a809f013c0358ad903362b4c30b8949148a4a4c559881110725e94440875b0eae0f744628a9d2f7a366a035c0db000a101c0c981c300d605e459086171292079c522962f1395013e027819b14b20904a8c8ad884832b4c30b8955120225344a280db0b9209046cd87c129f62aca120c7dd02ad013e0ac81ef03363ebc02782dd0b7507be56c816d26fa29620cdc00515a105667d7800501b62b444a989551202055ea288ab2800b056406d81ef000a10441ef83611566013e1cb8a70800b036c0ac877102ae013c0f782e10c420014567861502f2066c5458b7d05e24e6ca1c8ad910724a6c559946f2f4a0f74c68874b1196533447e89752c8647cc12f87868337036c0ac815705c218840028acf06c20f4c56c8839311e50e45c787c11592245c565415982ae036c20381ef05c218840028179032605641f4819b15162df456994e70ab6534c56485a504825d5c56597ef015622c41dc8dc7233e3dfc3a580c912c509060ab840703de0b843108005159e05641f4861503362df45458ad30e620e3c437817903261004120925f23d60b5cc11419b82ae036c0f782e1000a2b3c0ac85c515a61ff42ad83090e661eac3d7874b0d6663e44c2881e82b305640cd8ad303de2df49cd82e1080e18840c994d30b4e0bbc1948ad90c4220e4aa0875b0eae0f02177d7431589066e0ac82e1000a2b4c1e9855b2e2e0c243998d9b107a1a5a0acc15703de0b840028179063e1884a1c8193080e2ac45558aa12c2e5d0ca698aa50b52333c0cd8aa2800b26ec0f794910009011e2a19976800b07bc0bc819305c21884203804715b220e4cbb8509000a0ed45be8a531262623c4348a130fd61f6c39392910f3a517c3b1859b142900160f7819305c2101c56c9977008e0d5441c80db000a05e4310831f02b25e943a582ef069a0de41e981bf22250de63b889ff13f6385c207898711fa611c4fc434d8a6e2e3c70b42ef85c22b6441c81592f4a1d2c0f78193080e65dc284804706aa00143b88157159e18540bc8a8b0632634417888cb23a2533447e825f2e8d05660f7939b140e011e0ab8acf03de064c170840715b265dc2848047076a623c3e083b081d714dc2a48158800b0b8400282ef107203ac40897a514361d2c0f7819305c2101ccbb883902ae285c310831f01b6539cb0b854f2ece218c3e08ef113f227f49da89fa81d7286c0f7819305c2101ccbb850902ae285c31094e72c2e153cbe187fb069a41945458b7d02f203ac5068f251475) (q (ReplayFast.packedGroup 6 0x149c2989603109a1c6a0e9d1770cf63cd400d8e871d12119425580e5117a24340fd85a303fe25ac46791b331b6074c35292590b5e1e646b981f506fa0164c9a9428915b0804cdb9671224522a6347828d1b19225613a959c90e3045c03d486f825a444a42dc2151a71214e34f822f2a0d213637b91e48d2f021c042869723c9207e3ec9248903718ec2b3924901fe12bc51e852b14651fee34695e68fd7043488947e58256444a3eec2bb24b11f6e16392588fb304c488947d1897247923e3c2b924791efe25784b1249211ec92047b3851a168a3cec15f31911e3679a91770b4607fc341943d23651e2e8f2822704360a948d98cd90f0f0afc81d46d7859240ea34bd2272075193627a92c88c93666c889462999a2338c2168cc48c2f3a54aaf45e1856a46ca2edc24b0639176616692588b971884a94457784f615da2e1c5d31d9516ee38498a48b6307ec1198231044a08649288f3522ee46cc33a922d2ce266da2cfc2af23c916764de8adb00be29ca2c8ca5d00be29422bec57d01960354513457d93a6033c5b8457ba4b240ec2bbc2c723c9090610281fd0406494412091768a7b1a84848452fb33640ea294c2571fb501ae15482ad055e01aa273d363049112e61579258894302940558a4086db3d647b885751ef50dae1b6836b25c111ae33186690e8111863fe883332b5079e64181e716bd0ef62d89117049a459a1ddc61b2f610ee600a910c8727098c856438fa21a3c2c856437784960c6203cc02b00f1061e125871f030d0d3e213902c830f173430e954d27763eac2ad81270262061a1a6c5112b710bc612594bf07b5063e0e58bae830f092c25041598cc664120abce57222502860508ad081d70fc45d9996281432b64075824b05ae02840ab862102b252fc0c382f115462b3c0558fdb018650e46af8aa0830f0564a5f862102f2092ccae92a9136e2a840528fdb030e2b3c34886151556063429788b12492291449185372bfe2a920acc62102f211840ac82f1159e057c0f781530772108ca3394391ff61fe4284818f069a4aec38a8b0d21062bd21a6cb010f960eea0c7caff25762c920acc159159e057c0f7815313250566954995d0c42092c2e693bb0e3e244c720842322ee05640c38fdb014a098c4e489bf0816270a0c3c5cd0a51056612589c7161602940668fdb327a40ea0abc0a102f2055c0ac8aaf1066061c2ea99491f56063c555415982ae092c0ac834d31ca61bc567815f0e8a13e40a9909e869b092c1de41598baa65249548e2b1f564d340ac818f139611ac587418f82f220cca118dff073a26e20acc5d51f5665244e384b9073a319a0abc17902ae2abc556883302b2061ec038aa282b320cc1c981790b9a639448989b71bfe2aaa0abc53d05e205e40ab834d159d055e2e698e512260564954954d1c8214240c3846b161e055c58641879392272c4df87fd10660e3a0accb27138e2c940abc7c7088502860ab80a10baa4ebcc198423031e2952050c15701422954a5f81588143055c1a7818705e22b3c0af81ef02a6108c1dc87f90a8a1dc43b580a085e3092cc7293bb2f02030c2118fda830f0d3ccae92a9030e2b3c0af81ef0c2a054c17882f3084241f2178c9c905e226fa0c3d2a932ba1734aa698331c8214244d882f3030d0d3e310834f159e057c0a983770772139ca998a6689cf53b456943b984965e040618f6286ef0d3c0f784232d522b4a1a7c24b0b9a63949dd9833084626c453380a512260d3a178c7fd07710b962058c4682af092c0ab8acf05ca0bc4273874506ee44dc27cc577164e1c5c57f4377837a0dda273c2f1049661bc1dec0c32f020f6c7ed42f18baa4aa4af899491f5606ec2738a5514d6299c0a988331d6d0b96567861502be092c3f983bd05e213e43a282e5155e2ab452a8aa315562fd441987fd0f8a17140cd80ab2ff253dc6e983dd1fd62a8435986bb154a414c06184a723da29ba172c24b0e8a18540a984bb05ca42742bbc7130e2a2c0a27cc7f302be2b3cafb84f9155e2ab45518aa1298650dc64542f1959e0ef430a82f12a1e14f45578aad15562a8441987fd0f8a171435c94f68a7b2b3c3f9815f09f3054c25d90a289cf400c4e544bb8f9a5a9459542e5964e0b9459243bd837629545358e1f14d10bc648996a90b7e06ec52a968914d5055e30e98e505e24f34ac181570376142429b994914d626c45338a611066214a178c2f102ad0dde0dd8a6b09ce26c20abd8e52f024eecaa681bb0a1229ac52f861b0e2e0ddc0ab42f1b1ca173448982f1155e2ab452a89b7155620cc0dd950f0c9a2a841de8aa4830f29a452e818714c10bc62e6861d322a29ac1788a68897305e4ad884451162176c44444438886165a254c005014a02ac51244a19f125bacc0892ea893f092c1ea446f84960f6a236c717228911ae0bc80cd020e229c4549685116617644444461831e108c9d743778e2e12ea075c0eb15a10bbeaa2923c83070d0c1bb40eb85de05e40c981830c422a2c16b83d101d663a40c78ab1136e4f5406588b1207639840748e2b1545063e0f7839d010302042c440eb87a203ac0c781ef1539063ec7289bb31ca0f44310818f1596029c7798fdb08d62b320c7d54d0b9a0f4448985490a6e4b5c4188ad515922b4c1de8acc81d70f443108ab1165a07bcc72954d031e273459480eb160a) (ReplayFast.packedGroup 6 0x207c2578d3d112d241e5fc87870e262f1a46bc00504e200848918b93119e0c1444d8bc31782207c79a8115025e40ec4949248903f03bc02280630a56207a44fc91503fe05547ed925713c22832239c1ff000a05547ed91b324ae245452089e911ae2f0c44f8f35143604bc239925091af3f6c92b830514662e4a44fc01701de00145e18bc1178a235c51d8897113e241c47f92411e52092c13a91e5010e0afc056903b0a4a047492449e99fb6495c4f0ca0b17263ca405280ab13ce2784389891b291e27a2520c91503fe00140aa8fdb2366495c8bb827122462e4c467889b141a03bc1828bc511ae290451dc04512c1235e002845f300a235a506c1ff02aa3f6c92b917704e224545c98a0b9d260c6a48ac1ff000a05547ed9257122a45dc505830906222fe479480ab2fda2eea48ac27117260c2418386e883ff46cc50681ff149105160a291cc83ff07fc103917724a21a248898a3b023240ec1669259122a2f3a528c4270635292679a87e5141529063f28f34947b24f403b4a1b8d12260450d4a3b87be0c6a506c00502aa3f6c92b8a0d14160c241888bf91467097c6ad91e4943764b4a514a0da36645dc0ff82011e6a49443cc9259059a40ec08a8a0ba226109c0e34a09900a0c148b94a058fae2b3a4ffc5ef2625246e2f795dc918b1a8454f4871800a334a3c3c8650fc23ffa0aac1550f0e23ec8d9925910e209e418b4787918a46cc8f2810f0f0d23f60028bc2918b05548d991e5268223f2374c1c72225055637488fb236649640aa8871821e21c20aac8fb24b2495c047827901865a3c05e84a522ee00dc015867b24823cd40ff844d24a21e8c924815511891ba6374828b006a4da447591b28dd3528c3cc879b24ae46cc8f2917724a2492412c8201004a246c5c982bf24820c24baa903a80af015c37449fd8bae01fa4fdc68926191c1634f876b0ece66843829595261927e60298b9693e7107cc8542c393e60b0c80d82bd203d0b0e16482c3232527ce81791ad057e476a4edc1f303e2197c00381e0938f40dc7a78271202527060f881f3001a4bd24d7d88b10fd268ec458882933f404c12c901e835315b40d441358b9a04d24cad6231f361dba4c9c61f254d16460658590931f03e481244e78136139a4c3c6670d4e0e94ac842e38746077216ec2e305ba0b7c51542e393ce0b8c5e149858cce5642121c24b0485260e1f78b6693031a24985497f8c7263ca270d8d109c125ee34f86890dd91c2e3858f2d01f63ba24bbd0350b4a39024b9c035007a137a4b8c82f10120ea24b7c5ad0bf621fa4b1d52500ed258600b80629287334c6728cc72c2a33aa49dc0031ab124c689384792a99249e7428e770aea36ba490c2652495246e231847c8f1b19ec8ec90ee8e17040c07b90328d0b040c98145358d0a1c2a02ed1770df61e5402e81ff0b461e348d9869f26b214d242ac855285123ae5e7903a90b747943e1c2c32479010613a8316804b19bc25288fb23ca1bdc0129177006a0a2c02081fb2c420774794925b24821f0c79a8d5123661a6c47547c383f63ca492091af120a22bc1a988e3212235749154041804a45dc14588fb23ca010479a8d5123660afc42d4041804a45dc1458035094a01048d988fb23ca0afc9b4903a808301743558211262207d4794903b00824904c6391af003a243c44e806301de03e43e18316804b23ec8f286f7094a096448b8f351aa246cc1008d51236623ec8f282590dee19bc15f903b00922e5c27a92490efe1c6c4b488cd330600948999090922f19bc25281d1119e2344486896d235e1c6c920877f0992492248ac2750e0e2cda485c45f1e6e226447f892f248211e4924490191f647943c388fb23ca444cccd88fd857a48f247dc7071a951de634c8f35094a133426992492482631c3bc8673338a46ba475c8af06a623ac84848f9889a21c401b9368889b3cd4226924091d748ac98b87b12d0d1926324923c859f4d6410e903b1ae60e0c167923c90e30b3481d41138226444a42dc8eb20750136026920d10b646cc15491e50bc309fc9c0404da41a49642f08123005e013410a807690a701244384223890a214a014d1770052495c90682650cf6088c8d981fd330623444b698dd24b2230c293cd7f1169088e02682230a4d23de15a92592b3a22d229ac5350ed1232e15995792075231671e903a889b631c8d7979d0899230e15491e48b5f16bc8f248bf82520a4c06148b98232444a45ac2b32075214e3cb885283a7046c889401981860a2c13c91e504960b4c31d8f35003249241c581d320760b0c8898e57038d074e061824b051645dc87788d111ea19ec13c91e52eaa247c920925903a60b042b391b308be4d642269250909b103c98884b9897248322d7c2a92365158e37d87ac8a4f00ac0918be088fb12ac45e44738efe4922232c65f03e90e2e8bb8f351d0e3a240fd85a303fe1e8c8d985630ace1a9424085af08a60e2c2de444d8ee65ad20e9c7710f461e6c928925908ce5ad200cd1771e6a3a1c744850903a6490401b844d03f6168c0ff801908fa11cc8d98ebf0d4a16bc704838b87165b82226c0370a1219ec79a801b21de233c468889b12da23d4232844d0cbe1a1c92884690efe242c03191b3008216c40fa444d806e3cd4af3844d08be173c03180410086011481d91b326b24f0c5cb446581de)))) (q (q (ReplayFast.packedGroup 6 0x69cb7942c9834e5c1a072c70b01ca3c8202bc6a5047e016402b4245800a28920abd22f324d0186003991c800346cc000920d00c2055a120c24b0489055e00085af2419000612091b324ae000416982e924a211cc8f282cb0ee64964abc903b0592055a165c1fb05fe0c2c2268fdb061a0b4c23c9177090a225492c82cb02ad121681d82cd2ee2496223cc271224622b460589f111a2117c29680a712da492488988db0aca395c92c84f50dad1136337938101864b3492c84a5006e00ac226447388e646ca012c025018511ce16982bd02ad090600291b324ae090490684731fb609ac5fc8061054511ce2398241241a46cc159903b02161ba2239c473048248348d98001047211e413f88f68483000411880011e6a08941208fdb08e649440029257000207ec8bb827122462fe4468830306020a944b68353207655e492c877311b6029c014424188e64944002925700020904090822700564b348bb91e504b22fe43c58025294509068d98485051600d49b48240890b49448d99177090a1dcc3bf9259249223ec012891f11d51216242848723ca23ec13c9259059a40ec0878318890f3cd400282590dee0afc5fc85b1122e40ec1809755318d121633781fb061e0c0c06184a5004a23e492c447d82864832239c00505d2483492b84731fb609ac0008bf9045a0a9a239c2e9241a46cc159903b08e611e43f5815488f3230c9064473a4ae46cc90682b3207600148bb826517f20a7cabc81fc87d348f40e6911286a7448c467889b114609c400d8929010a4922120c24120750ba61198000848324042ec42238c4a16ec4344155811e09fcb4741138b8e147a04cc60501321db2072c98f2405021604280f1315202b422f84a50acd01ae41c92d680cb27cc7ee404d85165a3a014c005145500060aa925723664834026800124a208140148065005e01ac5c980e51fb60a8c08982b3207635fc429925908be1efc37f4113a41a08147ed92570f02492408082b313ce044c81d40e5a41a49441028b93103e0192035c155236600049288029241a495c032802f0496655413581e12cca3f6a032d20d040a495c8bb826517260a7c030c2b3056a0fa481d4029a41a081434d802900c22e4c15a9259104e08140724061a41a495c125995504d63f6cb328d8680533cd492b866f241a1e0400291770d86099400d8685249100060aa91b3009a483492b800500c209040008f35005262bc03283a3178501963c187772492088c92c402980023cd492b920d0f0e01340308b9322ee0a9c0359249090a048c03282e924821294014406b8f0e149c22f847f08fa4902000c04d241a018492b806b0002492415a925913f6117c23c924106a63f6c07e8a3b235623fa1a9c78700c2039640f8b92800301843c380050f06040c15a82fd24b223744fd889908be0002035d257241a1e1c0308b9322ee0a7c03590ef08be233c48682b524b21a7c986868724820394924864d1169090692b920d0f0e01845c98e891d0e1bbc22f82411e6a5c3423f8487249249043c184ab08fa2f448bb84db2b8a02e4c8f94ce84831bbc22f9257241a1e1c0308b9300d626040fec2b524b101ae022920d24ae45dc14f801b21de233c44d82b500c666a492c810320761a7c326924880c307f4101824122ee3cd419b86892f6e5c741a9925b212248ac3d8806b102a018422f847f12a24902035d09124b61bbc23f87f0809b483492b8771009a205423992510f5e1e9c34d866f040a0acc360903b12ba23d446988e100d635fc461406ba41a081434d80051e6a1b0c750837300d647942f0959d1fb6092c07e82fc88e7483492b80050dbe1e1c0308b9308e63cd444b86af104f232c15146afa41a149e49a88b488e71b7c03087870ee20ad492c87972492040c17e88dd119a3cdc87780e522ee490497792ed25fe1f9c1b2940e80c33a2474381fd040645dc79a802f105a209c03e804b274d013690692570d5e49443d787a7040a0184239804d1fb609ac5c98527054511ce906820524ae45dc1328b930a4e0a7a030d20d0d5e494410292570cde1a6c3d787711e6a1b0c03080ef2fae154c9779241318e11ca030c7710d5e49443d7869b241a08143618f35008a495c002886f1fb603f400b826b05fa237444c806090df00d490682b32076207cb1446c39e6a495c337920d000a45dc132801b03a22e4c98188d1054e03dc47a903b0d862eacc6346afa41a495c00286af10de3cd444b82b32076044c92b920d0f0e1e5c924869f2016490444f802f2cb5227e5c9925722ee0a9c23e845f1269225e92b920d0f0e2e4c3d58485056640ec4298935005e0a9a437c78717261dc402282b524b21e5c924810305fa237446690ef22ee25ec4858fdb103f09fc4614787849609ac1328fdb1b2245da357d20d03fa080c12091771e6a0d9401786892f6e424492d87870d5e402c37687f1a482121c2ba858b159d1e1e7448e87090a1bb443787f1323e1a8a29dc02f2ae911ce00e832a863f209c416991f2a2601fa05ec24b017907fe517805f199505560aa925723663f6c0ff8473122a227c46b9177103e0c145c98f290f0e097c05591e51412225c3898bd317ca136c3a7853b063d225e7ed8305172602ac5e887d909b5207e92b88d722ee03bc0028bc31782241c125827523ca021c15f903b022a047479a9249002e) (q (ReplayFast.packedGroup 6 0x226caaf84cb010a62a400385412ca6631a0c8c599044246ca02bcf35000211cc02b819106221e543d0830d0f3e0c1c92c924924a211a41648b93034e489c2ca91e522ee095c2d88fda834f496481d80f909c6069a164c057000206443cf8307061a11cc2b385a2834f277ca4589e28323015c2398001032238e48f281a726b216548bb85a305923a4c18b42c9821e0c147ed82571725069e00080571c72479481d87db032211cc00086fb25ca12ac42d419188e6086402b411b81f203c492485b71fb5015e79a8001241a015c08d820f24a21e4492c82b905dd046e0c8805708e6069c81d844126224964906888f0f5a046c17e82c90f8d0bf62cf920c834f064402b920d1e6a069c3ee41f785023ca20d3c0f700861dc400280010f261e44924925108d2018c44d88df05fa0ab4125977123c906460c892590bb2069a0c8c1a7032211ca0d3c057241a3cd481d87dd2076483407b81a724a207ec3b8800500021e4c924846903ee47949b38fdb3152226c46f999f05f907de81d82ad2419069e00087910b8d015e90684731e6a015c928820f0a3e069c98881f724b1147e9068f3500ae494410784730002069c0c892590ef6147c9248469055e4794c36856526ce092c8bb91d51fb5147e0008473034e064492c920d1e6a015c928820f0bc203bc07e8fdb0ef22eac28f94470742173c0f797048bc34834000819124b21dec1078005055e4794293d86d0aca092c1c4917683230e6c0c841a7a41a40ec3ee920d207611cc00086fb0d560adc15687670a4e48f202bc47300ae49640d385d9a41a0004971859e834f49640d3903a8b8f069c92c40579d123a1c000822100ad149e8f283f50c2d015e34180570a4d16de26688be80c7000449780631fb6006c53e91768b631de406144738b6216dc000922708e647922dbc5b12366483400082a925c647920fec1fd0df613d4af545b1a366266c81d85af800238e45e7459584220a342b3d763072a276a220c44108510cc6005803306611596140986c8973197c25c452f8d1e0a643a345278d4a4dbc34186eb0bae1becb2f94cb284a48a228fc4cd0acd12e6332874689571aac9948bd885770aec76f4435803a10d2243c5a50b6e43f2242c6fb0d3e39b499844838ade20fc04c888088f3042c448444d8df61a7c998876909fa34721efd32702fd026631b887b0131051e0a3832c859f23144a142bb9e32095c7844279857609e4167438d805e078a1c4c67500364c0a1a9c5d10faa20ba17fc16b0b290aee15d8f4e859f409407a920285773ed407d8fd0801b0034b484279820203cc8194157805e055a11fc93b1c91088e7af8fcf0aea3f6210dc7d310e908568b791db04ae3f32104d90f1ed9009601689628033057c5024001804a0004109800100324b94000802500324964104903b260a1994c524209a5d2069e15d920c804b006401281a703f31c1c78841a78412069c012920d0032000492c82b9057648f481d838d00a6028c1d3839b07425c1411181f92c6e50a2104d17724ae00949068265003200145fc82a7011e1db4012800522ee495c906826517f20a9c000925905720aec91e903b021b043488941a7804a483400c800125ca496415c82bb247a110481d4025a2ee00640008025034e1aac10482ff061a13849bf4209a4ae00640d388fb1fb609c4000821b1e6a087492881fb000a08245fc83012af20d4c81d41a78002087492881fb0032495c92c86f50ee6085424382ff0616069a10ac001043a494492b92590ee61bd410d8f3503f60064002820919d608547ed82711d1a47545fc84a508be0c0440d4215a4b21dcc0028279089a3c6c08781292076492428184e319b908260fd8005061e0c0c226805917f10096000801925ca0f7c01241a7889a01661388fda804b4964000801922ee001492b802500b21dcc3a79251179208fc6b9800d1d39016692b92590dea00145e180590f4a069c5fc827906123f6c4ee80a71d19069e1258271062604a47ed4059a4b200149ac823f0f4640ec02c92490a0a138c5de4025800245dc00c9259000a495c7448e87059e168c9bb862d26f21ab41c48d4b26a63f6c1388bf9004a1f9418d40258f4a0c24241807e8033495c7448e87000200643b88025034e48343c09251042e12120d3c02500321dc492b8e891d0e0004108848524a21dfc92483df04221f6418d402580321dc48f29257000245dc12c8025241a0a7c3c1878124924944110800517f22e4c1048f35166a0e74b864025a2ee00643b89257000211e40fd821d0436494479a87730efe496492481a705fe0c2c0128fdb06a640ec27a98c2834f45dc23c91e524ae09640028bf906021ba200cc001042a084c00c410d821a069a00cc00124ae479437b8019042a45dc12c8487097211f41cd81912075121e0fd821b05fe0c2c1868f3513e21e3425293fa842b08548f28001109a4832242c689081f015c6b9421587be00668f280050002103c00c8211042e085490699551e6a2fe423e82a3207612e4c7b87af2492040c3f58a2a8033103c92b91e50dee0014000917704b22fe4152829f043a086c181830124a23cd467589170031103e8f2800108f248342429311081d121623c87d1241911e68f2800108f24c4481d90cf0f8511e68f2925922260b14163852f24790ba613f934485971a94bbf41a780a6) (ReplayFast.packedGroup 6 0x11a63c9977119dd118625891368783432415490f2865320e431094d30b4e5504be1875b0eae0ca41e042b98b9a1fb415c42c98c760ed4164444d9c762462220d54d159d103e21195f685930b24050440989f23fb2164c2d707460b22203cd110006349a1f4c49708a2142c49f891909650eee0a685890d410e2e2589218871302ac23642c985922b521b1c50b085a15cc49990950e9650c4be287a4859318ec1da80a105920f3c16b42c995b20b241da82d731ca2b3c4cb8ad685930b24510863b076a02841648363076a265c1648a1e86c70d8c50b431d88a237da18cd7811ef90b2616b82b50c760ed405082d7019a0b2407783cd018632640538f7d06320b5c06682c9079a326454583d3037629e4c03431985ae0b2456780cd01de0c640af8b2b07a2108c0618a8b297e28fc0a98f5886330b5c1e78cba85930b5c06683b505fa0b241e8862108461fe45458acf2d4e1424a5f80a90c2252a46d489390bc624744d284b48593033407782d70c760ed405083cd01860bf45678ad70f8a2a2c06680a905910bf60668aca85931c5c7f88fed2c464d9215cc8ed1c050ade0bc84092b96658a066c0cd2c7606f416b4287800a337a0fec00519d907360028b72834f28d40d340cd8c3e03342ea974105ad033606682d70c3e14dc2118650819b2b544dd82d7056a0b5c06681cd03a705b4aa99336839b0b5c0668e35159e0ed41e783cd15ae1f141438a8b14b2141c56940cd8c760ed405082d7159e0ed41e783cd039a2b5c3e280cd14c22c442218a8e819b0ed4954861515ae1f140e9934d1516296406681fd0b2d074e95483b52d52153c2128a8b03a6145c52c80cd0b2e22c445d95fd032a2684ae841cd959e187c95481bb2d52193c9a685a915ae1f1415c82b715de2c4454781cd16150ae61ee819b15b10ade56787c5037606bc0d9817701920adc15c86b92262568489d42b996522a4c05283ba856f2be4579851d13690ad621193ba85271af4777428788465aa2110c005141d08760028b6e842f0014511420faf023dda0e6c6b9039907f645888bb032a62820e9c9bf15f2110c52e41d1880e33820d3c1a7190d0736389861320521e3a0d3d7c90b662d4a0c8c0ab0a1e49bc0948fe882872b24bfc8ace823b1d54585411b893a02cc70a410da74a062a075c0eb15bd021689590f102063bfa031c0fb02023b6202ec0ff1e9901463099798808b28b4664852319a9010e4e4805f15e9006e2e28460802f1bdc38d4001810a000400b805711720c6a000c017010a015c18a8f35008a4924028925108d2021481d801b0086005c000824b051a45dc2d181d11a52018a028c085002e015c18a80010d0640ec7448e8704f647942078a76808b3cd4042903b0036005c02b800500020114028831d0f662772022cf35010a000481d801b002e015c022925900a215dc18e40518fb20212022c017010a015c79a80050002121418e89dd051a01741c54017810a015c79a80050002005c077801b207601140289249309203fc2468fdb09a65d52028c04524a202140008f35002e006c81d922723ca03bc02b80050b6e3f6c05280a717f2444c146999b22ee48f40e888cf121a46bc92084c72e460b1492c40458466021200dc11b0001005e04280571e6a0014000810d244e479400b821d042249448bb801b028628ac514831904960a4c0e88fdb119e1a5c45180ad0a4a49248e99259058a192200bc0850002043491391b3294604749248f35008a04340fd808500ae0014000805124a211a445c8a2b14520c64292824b05263f6c34b8017015a20844b0405180021bec91391e503f60014743868304521a7c71191770ed213f427d8143145628a418c945f282e14ac292824b110222f4028924082870014180810f0a522fe208ec0850002043491391e500ae001408e8a290c1e050c160925882870474515850901920b4c387874b09ea247c18c8a270e7a13a4517410d810a043410c91b2821b40ec2d7808580ae3cd4000920d010a043407780fd01ee040c4b38fdb207649241438d130fa10436042920d00ae3cd4002810d028646cc988925903224944107877b1785064608680850286223c8d94143821a021490680571e6a00141018bc313ba050c928878503a649220a1c057000a021479a920d04062f045e1810d00021a0c0a19249056a149428c925917762ef437d869f1c861264335844d284a0aa471184cf090647920a1c00503a62772086c085241a015c79a80052076266c0869251041e2f0c3bd925925ca050a086c08500021a0c4cd8e871d12103a042d20d00ae3cd40008085021a03bc07e81031fb649248898d13039a1f1c92c410d810a07ec9068f35000a00040c89249021a49443c28527034e0644924920d021a49443c281fb1e6a001410991770d9a0e22086c0850002069c10b92e3241a015c00291e528da0aac086923c834f0214906805723660ac491e83232225064604280010322474c92c920d00ae0ae41f44191810a483400091b3032208e42b288c2832346cc000808503fa4832042d20d00ae3cd40028001207603dc0c89251010a49243c2846919d628ac6638137091a134cb978cd308a65202042d20d20761f744cd819124a2483479a903b03f63a1c000847d27fa54c49b384e109de3f6c1258281002e45dc15b88c7247a233c1c180991146))) (q (ReplayFast.packedGroup 6 0x14340398ad9073a53040418acd15ae5d7c56a83c70832610a039c005158e2b4c56c84510c1e11b427580df08a206dc3078ab31cb626b4a01863d159215042eb95272822129cbc9870527861804039970089d711443b5874f0c1e2b3455985190b1e20049398acb09ca1534564445195a626ac06481b7073a4fa4a6081090c1e143c3078ab116222cb43a885190b9218fc4a4894b12461b1499a84eb29522c142288acf17962be2287cad5159a146459c85c932d514360848a9c8a130fb456c439195160f0c54e41f3800a0f24642410985ae0e841c8850d0722142c084830703e611a459783f7133911a60e9866103b61cbcb8d43918a160424234839521f218ec6cd87ed163e1f04399830703a6183c1b396db07221c1c3d587a70a121acc31f894d128a5b5c40e8ad48213142c234808303e6074c084446983e62b5a084ca8b15ae183c4dd8109014a11a4566853f09f626ec0618585159514364928ad888d3033c28d860f014a0b64b4e418187924cf44a6894512964efc2e4860f0c561f1455d8849102e060403488da83e7074c285846907ee0e5419b9705074629c456a8ab3267a26742e481e9129a197c4a281f329f646cc42383c923821cbc5454469872a0e8c2348ad88a17142c56943df8c1e0f7a285c3a30c1e0e541d083df95662b547418a7083a31dc40e8408d811a0f7a283c49d2f290b8e01a82e2897715cc25d44fb8a724f5a242c5ad09090c76285831c826b187409a44f584965f82178c1d305e113be0e980a0830f03340c344e992624bba0f6c5d703d9138e2f9888c89c3074cc69435390060d4a267c1d3321912f60668690896b0334b8b44b383a6514a1b8c1d306e10f6e0e983da87ab074c1ea43d783a60f5a255c4d30ff5127e0e997fa892f074c89a448d819a623a195d57d1e3d081e103832a890b168443e447d84be2562239cd2d224d11be258871c88db5b5c3a78ad5156617241f693db0a3214942958acd159650fc56444178792444a0e9c00503a50f3e286859a83a7074c1e78ac6856b25244a593d91166638443941d395ae074c15a8005158e105c1ca846995aa39cc559410993762b24084978912b511361f68ab288334edccb4410994e226ec0848ac8882f0e8c563440faeea3efc98a8efa8813092c1fa935f1f7e4c7cbba43f59f023e7c95843ebacda27621f4cfb104e2455a1ecce8b18d50ad615a8ad8879b070c88d42b5800a0ad21c4d07b242e15d490f42b5958e0e8c15a435f8c1a3c8a194c5d1105d0ae60668c7e8327064cc7542b5879a2a2c56b82b5079a0ca418882b906be29641fb8bcd214e06c41d08ab3167629c459f8de286bf06dc52c42b983a605e41af8ad5267a0ae44a483f5148a0d8ea268ab286bf05e430d83b508322b5499e899d1292252c52288b31d2e51340c68acb1566027c2a9872d102227fc4404329856a03341da836306522b4430d8ad314b21c4c85382db0192037c56687510a3213a2194c3630c3603341da8ad115a62b5438982db0652635441883dd06bd0d8e15a81b714b21064212861b019a0ed45688ad315aa1c4c16d8329242a20c41afc3eb110220445594329a56a4cf2164c015226d0ae618890f3079a11b41af982c856b0f3415a84a501860ae44f780a71efa109420c8fc51fbe11b41558fb085732b5415a82b9143e033450c933d1d2e252a15cc0ab094a0f340618f7d084a203215ac3cd151626ec15a8acb15aa0f340e9842315ae029499e8f7d129622cc2cb8a5907ee429c5ee875f0f5259ca15ac32915a626ec56b861b03a637f44a588b3277e26420e9cad1019b0b5c16480cd08e603341d182d6819b0b5c15c82c9019a074c0de98e5159e0ad43108839079e0f4420b976f1da63fecbd6815f297e5dc44318153077a506434996e90ed1019e35e8066856b0b2416b81d308fa0ad416b83cd03a6033415c874515162b4c0de84bc85fb1ffc1f442b5819a326415c80cd15fe0b5c1e681d331ca2b3cbf982b9019a326c3e2874515da2a3435c871324ee568493e41d385920b5c066863303a6188441c83d10846105cbb7864f1da61684bb2990683a70b5c15a82c905ae074c17e80cd05ae0f3406182b90e8a2a2c055840885730b5c15a83d9089a0b241c482d72c2e0334567815f0572156cbf98b01155a2c3457a815306c50ae61c4815f05ae2b3c1ec844d05920ae4bb78e352c2e0ed417e840f13923bcc586440f9696054c207444d85ae0e2423982c8881f03a43f989d50e861b247fb43d985920e2416b82b502da554c40a933687130ae416b8329879a2a2a15cc2c906520ae41b5c415018d0ae615c846e8653127c15cc2b907462b5415c8329159e0f3c17e82c9076a103c1b581790156585c1c495330ab606f42f786532aa6169c440887f07ba1d2c1ec8ac910262b321eccaf7161e292c74d438981562b5c3e283d913862bbc291838887b3204c77989be86d72b3c71a80ab2c2e2984535881314b90ca615c83cf06d60b2215cc24b059203341ec883929ce0ae4567824b07b20b2417e844d03260ca2226c0ab0c320014a73961714b62b7c56d94ed085a26f4bd980cf08990dae12580cd2a9a4eec2e6861d06d664dc212841908d1120e12583d888fb63940e94473882a3aa21c5cfc50716488218ec42d0c220c72236d771134511a623488831346224c420874719dd) (q (ReplayFast.packedGroup 6 0x29640bc88ef15a90d4e5db83ae86430fcc1d842ef80e62b4216fc2df03d246749808bd91676471c90982c7204d0ad665883c71839091e0de842883df3a6405041ed88aa11642b041b5878e58f483b906b105208148454197959e057cb1f418d814226dc1e389ca83173cacc66916483034aa42a787350c3e37a20b3c7bb2d19053e1f889d0829b0f1c05041138c5a279206bc3cb173e314435e8c3881a70f2422140d189ae4d9c26c407395ae00fc52c80d101a601cc06980d1029a2b52068c39501a60344307935081a700fc0a78b6b02f2053c02880d307463aa41ee816d2aa6035c64d8c6b02d254dc08988c1191e509c20683a7196e2ed429281e92956460a0a7c17701a60e8c0b6880501ae05e40a7961d15960f3c566414f81a60e8c0b68ea907ba554c06b817915a62acc565852527d654da039c07302f230840a7888a82cb1afc5d340d781ae00fc4a98949148a296456b817906c60e540a6cbb7029905460a88ad8829b2b64a3f8a9c81af014406980d715aa0e8c99c862318c6174404b973b2935035e0698ad500a20e8c75483dd02da554c307817702f22b4c54e8ab315ae0f1ca9b81ad148a05344a493830c7a2b22069cad902ee0a0c56b405181ae2b3c02880d30302062c0c08acf00a2059406383dd02cd062e0bc85c10c1e19044a586c51292062ca5493611849062e0bc85c10c1e19044a493611979060606b8acf01a61704307864112961b1401f818129522d0a0b3c5c10c1e19044a48a4502cd060601f8b6882cf032cad440d3959e059c0a980d282d7003c32b416787462a72069c63b007e014407783a301a5059656781650f122b5a0b2c0d71539054630795491565041e1ee960c80a32b3c2e0816b02ee014406b816d2aa6041c15a8083018e28744fa8a0707ba07b20a7ca4517e1041e02881ef01af05dc1ca8acf251603464a48a4502f20d8a028c16b159e0144068817701ae020c50e816513e9035e945894d128a252c4a481790b82035c0838851184a3a2c0a740d180a22b3c01f863b01a227d40a980d382be070482c40d180a22b3c0b5808301a232fc0c58c2281a305ac0418acf02ee01440bc85c110a23094745839d031901460b58acf0746074c19b817702f21704307928b1292252c4a68a450d8a25140288a1d144259ec0a78a1f07e2658cc0980d1032e4f946e38a150192034c0b38837106a1d2c3a984fb2916284c50881b502a1053e3fe93bf27b217042b4860f0c561f1455d95a71c9620cc9c88817029e1a6433985e703021be44b288e30cba0c842b540518b82020c0288cbf072a0f62028c05110662b62028d28b12964efc0bc862b15aa01447258069079210ac565932f151507b60b487cb1ad905ae0b58acf0a16091c0f642b5a5162524522817901ae21445f841ed807e0ad4a9680c707ba07b452c42b5856a05e417780d781ae308a177c85115390ad601f8412848f05ac28581ef82da3aa4aa983dd159e05dc0f6c1792ab62aca0a8d55902a210ba0dac4310f9218220c6cc6b2d1230320b5cacf15b200fc945816b1291062e2e0968915ad05de01f8a5882d72b4c4438a5882a3053c0a8415b9e0a0a9a084c92b0821041e65d8c2107a64ef206fc8072a55035e0a9886d12f900fe01f82d68103169c405935a80b71b34584902c807f042401f83f71d522494286805b15ae01ce56a8b3d1565016e01f8109176d00fe06b850d02122b6401f8ab300e62b4c02d83b507220f1c56b80810e662b5443285c912a61f0461f405b80e62b4c56c80d7007e2acc400805b0a1a183c06f8ad50b9251fc4a98ad7129225349ec894529f61f0408383dd2b360bbc15a883107a2526473f4107956614244a340df80e62b4c06b8ad9007e016c4dd850d021217440838ad70c4a02043ef80df2e71041e56c8ab31002041c4a493d90a1255b2083d889159617449c284f30a362b242388acc80e7035c56c803f1566016c4dd860f119100fe2868109073a2b542e4895312962534459894528fe2b5c0838ad3007e0ed40398390807f18940b883f300b626ec286863b02b605dc9f481b508460e6c02b807f2cb600b401f415b8c1e18ec444818d1516027c0b541078a1a016c1ce8ad528fe254c4a7897512aa22ac4a68945129622cc4a493d90ffa17240b883f31376183c29881070316056c5f19697285e1d3c17386b70d6a2fecad2418b8bca53720adc953129622cc307946b03162b2c0a6815b27062b22083c8892bb2041a0b5c3d1060e1cccb7880572f6e21920adc7fd2881037e21190da81af143456781530b8204240af805b15b226ecb44897d15ae1f0436390591596108c43281ef0e7a0e42039c73327a2219202dc2d70212016c03983f71d5206dc829892502da0c44af095532e16429ca0d83af266e202c06b8f992e7250743da824680e7042402d83f7124a3aa4286807301be2b2c5598ad315aa5d7c32240df836e016c1fb807302123aa4829933701be4e0c21c85cf0a9a056c016848b179616e40d740df80e62acc569810900b60fdc4928ea90a1a183c56a975f1dee2b22039c1091536016e0028ac70a1a042403981b700b6106456c808303da2b5ca3f8ad480b7151c06f85b902d6016a06fc0df27c624220f6c3110106183c5668ab315ae20042c7883332f213945658acf1592154c36f940b08720d4c0f695928833) (ReplayFast.packedGroup 6 0x474412e922087cf1334a2442a5854a13b21f2c3e707ca273a1f3cb6d07ce2d7a20cc8393235104ec6590ba836705c41f981b283334a840cc4411b2aa093c13491f6881b373c206918d04ba455a206c25504de47da1fbc005007e31fa1f6c8191e7d0fae01f80a087bf097480843d987b23d2c139901687b309bc1368f5487a70f4c137826d1eed0f4e7b2827321690f461278f5b0aea3e9a1e5c26704b641bc2ba91c885e301cc0408a8b072a0e6c1ce952d05e20b4c028862501023dd41e990bb021209bc1e583d126be44da178c0510c4a02047ba83d300b60bc485d81cb14e10f4e0408423084e016a1e5c60f07860f2c60f43d1a1be0b2412d82550e563df46c390ba879f659412790d8879730945ca97cb18410ec685d98d5049a437a1c8c39104c209bc8764391a15209a485a437384e648821b7cf6b1eda09847b242bd85aa45748a482bd22790d8e04a931c8643290c7ec42d1aa120b44a86430784be4742182cf8926e62c5a17ec5e9162d0bbe794836e85bf552c9ab4209b21e5dec10442d1811e56e2138d0bb226e09c47be42cb94ca2af4a858b22831b4b642f6818c856b017c55042939d9e24440ba42479dea12f20f4d68b2879053e0a783ea83af53bcb9f41b5ae965ca4153418b8d7a33fa0bbc2b502ed053e1f6814e82ef01cc05040df8bae037a0b2c1e9266a23641684153876a13ba0a8d0c93076403a0a1c73f14fe2a047489264820f1c9c948942530d10206040814301466394083808305dd041e0b280810286028cc72839b074e054c1e78ad102ee2b545698acb156605442e4852502d2041c06341658286028c04098e507360e9c0a98cf102ca05465688ad514b217240a841658286020405c83d10e7a5aac11581b707a202e4182873d054604cc2dd92d682a7050c04080a331ca0bba0a1c08102a663940de814330de5594bf9854514e257c41d18acf03162b4c5658ac902ca2b320a1c14314e106362ab8ed12c49059635e8978828702040a998e5159e059456a8395037a6394066830502861884041824732ba4b647fd83dd031a2acc56c8ad315922b2c7ca8acc831b033431085c50c2a0e542b48925031a54a20a1c1bd019a0c140a1842907ba0f2c56b41438b8a18541ca8569037a63941828e352fe658ec0a195330ab6585cbe784690bde169c43f875b0dda1ebc0c6c70f14b22acc56589a515922b34318816905f9050e5698acb02862b5a0b2c08102a663940de83af02be34cc0da8621010653843fc92d90902062c82a816515a9062e97b8a9c82a72b44177805102a6062c538415387a20e8c0a9418b95aa0204177818d0106062a0c6c2cb05de54b441c84b3109e0d4a09ac073196102060c6839b156604d40c680a307425c1426885cd0102031cc198373019a17dc19780cd13762b6452c83ef02d205e491884452be620c496b8aca810304d40c680a32a9a13441d083a7010206d631d82df15ad020630e856d019a18cc71a816d1102220c0408511317e181496084e3097e517c26081d72d5501c60388249125a3c4209ac135036a29c41cd8ab2836b0bbc56883d1036a0dcc028803f0c4a5e3c0e0840518d106d60c683a707362b4455989bb15aa172401f8ad31d4629620c6ca71026b06341e88135036a0c1c4dd818d026a06d414983a315aa0e545598621074607ec56986bb06c629640dd98330ff25a9c2408e8106422b221b1c17907de0e42149c18d026a06d41498ad8860f0c1c39984b51b3620f41b3971a852718841d1839503f6031c85290bf091a106cb538367301506d609a818d036a366c3f682ca836b04d41d1839503f62b441ef8ad2826b06341e881b5026a0e74149815302be0d8c9d7841d084e06ec56c8ab315a62a744dd8a5925ee0be41f7907886c706341e8813502a60b2e0288ad082a715b42e886250fbe468c2c485f702a50a4e0c6813507a207ec183873310ca20a4415882500e21e9c383876d2e360024c93415390ce2194b9c803b252217d439e96530282037a09ac18d03f604d4183842705961884a7087f927765a9c2408acf02be01fc1b18043184232d4646815305250d8e898816583f60592190c9571e850b2e56a8135060e06d41d8418b86c62b6209acad5031a0f440fd832103161ccc25a886500e220f441d813513da3c4209ad4e70e6617344898135087d062e0c68321036a0f4456c8a9d0ffa1884b8c8acf0b9a55344dd8ad303f61aec17c921d059664ecb86818a86430c841e7c03f15a10c860fd83af036a06341e881c107621ccc634886507060c821d8cad915a20d8e3fe860f29be2b4a190c1fb21e6432455f82030a763c020dac18d03f654b406390a5083642fc190884f275e01440da432183f60d4a0daca1929b631920c6cad705de063421393bb159e06d41ca83a306c638d456c844d079506d60fd82ef031a0c8420d8c4106a5063656b82ef031a06d41d183218c760b7a0dac2ef031a17541ce83a3019a07ec62090d7083a4f34567815f153a4bdc0da418d831a2b5a16fc14d153906361d882ef05be0e540c64197819a0c820c6c0cd0c7606341e793bb08522b3c0cb83dd184a518461043cf83762b6456a8e6714b10b7e1d882ef13760b7c20e975287972b64a308ad485bf033421481bb15665b740fd82de876334cc1778e3506c50e46a9b88c1284e523456a43639566))))) (q (q (q (ReplayFast.packedGroup 6 0x20454581b7030637046df90ab035a54249528c2a835b108c6df8dc101022a2ca5f80c3011a06b4267904511ca217442b96c92a1906de0408a8b15820cb49938c2a8307108421194bf036e43841a0833f21e2412c42e8182836f020454594bf0842007c21182633196108c0408a8b0306216443081ad185635246a3929e835b108c0c1885901022a2c061808d093e4d9c6c984d4830702041688a8a82a7074c5db82f102a505f60408a8b2ec65a6488e8e12803f1084040801f0186133c211843f03a65a644928a8b297e05f40d6841520a60cb4543834d036e21746aa84d3030506de8ca9159077a0cfc0db40c3810205a404180c2835b108c040800700c21054a80417d85e205f20c1c23b159d007e2108081151652fc0e9801f1e525d8c0ef81dd307a5e0c88e94bb0cc6002c567833303060e2419781ad16ca0d0c12891ce803f108c0f880811516007ca8441f18846103a0dbc1f1057a2e8a0c8d4bf10c90636763822304d6423491f857524a905de1c8910d215a09948714143927a3e0a09cc07302720e540a1817700360b2a0bbc143027206dc0e98081082e2a2a0a1c01b196104e600d8176823b6564c25825907d1006e0a18311003604e40c6811d1651063609c97f302860c4400d876b037a0204545818d0792064418583110dde020454583c931ca06f406682d50ff26574b9e8129025e44bc8908efd1ef2119c0558cf285ab1bbc5ef818b225d06469d78b26831b050c188801b0ed603340de910e82735fcc0a1831100361dac18598e5037a033409c93af0ff26574b9e8129025e06349d786ef01022a2c89791211dfa3de423380ab0bba33d20c6cf012e7a52e489284670e9e1d4467c4139afe6050c188801b0ed60b4c0de8081151606445878139165e2bdc2058b2b2be21d1427c818c83235fcc0a1831100361dac18598e5159e06f4066808115160f240c895f10aa21bbc8ad8a0305aa493492787c50e9e2cb216ace9115ea1af4540419181022a2c38983c902860c440de80cd2c9906360c88b028037050c188830b31ca06f42a295650036543c0c6401b837a15143fc956502860c4418598e501022a2c37782d50e8a006c5948b2d15f21ae418e8bd50d760c74582401b8102050c18881bd0a8a1fe4c7282d50e8a559418586ef159e2a2c289801b1502143c0c58cff063a341a287c081151663945678143061606f42a295650ff20c4416a8745019a143c289401b8a3629d435c831d00362f4a28dc6bb00362bdc18e8b028037185400d451394fe2c9457986150d7e2c9c00dc3c900350c76290871524d50b5675299a1265a12b20a1c0cd0a26639456781bd28ce4ebccae94e10ba6028c37787f90a8a5cf40a18ad901022a2c16a831d15f62c0457f840b15d90c7618e90e715e50c7638a94c915ea2c343a6831c8287033428998e5037a53842e9995d2e7a4ebc05194670dde050a289c51315ad0b5604082d51515062e0c58d0f0d7e33f20c5c6bb0315144e0408a8b079206f4066911287630f741d8450f8792607a286cf411e5e09cc12e8ee11a963c72285c50b22e22484902450b8a160984137921a8a17461c134915e896f0204b3e423b847612da207c081081d10be0408a8b079210ba284c081205a2a2a27dd11d08890bf604082fd151510e619b843889e733dc15244ef8a26331466d851519d5068e2de897f03464af2276c2a307ad13ae06683b5000a2f040028acf1be22cca272ce512a2236aa11dc081151608ec1fa8d55159e595c1269191230215d483344bdacae12dc1288ff132de3f8a25bd1fb20ea15d48f744b39c8a39941288d708857312488d4425884a02042388a8a881f30ac54542c59ef23da41628f6e87df0a2c7944211851608446c3436b99ce1d0437d8b1c80b301648bb8f8f04e6463202cc36b00b2495a1b5c26f06d50ec61d883d3a176095486f438f8102097c545436b84da3fb212fc3d3071d060e0c191cf096615d48fa418384a6097c78a4169830602040e993ab08460204545801502d10cbe8fe8fc904a2475a0b4c42302d244da0d6d3cb20e506ae04094bf07b5063e0408a8b035633ba0c1c169030602045458421084654320c1c43f0842103c0b4c08126be060c0b4808115161d14a5f80cd031e108404081d303065d8c3a28423151621744308c2b0afe14cc2ae9891159d060e0d6816901021d1442e886103a603345458421082a028c1cd80c7030615fc578964a835b05a4040874502fb24940a9416985e205a40408a8b0e8a217438783b500a200fc0be8c670a4a2d44055860b02f25fbc45b88b3123a252c25b863f085616fcc9c417d81021d14430885d00a2060c01f81d32d9e0bc41978423297e105406396dd02f9060e67d92e082d302043a28859019a05a40c18c6f2aa6054a0c1c2f118bd05a60408745084652fc42e80cd076a325401f8b6102d20dac64e880107de23c40d68183227512d6066940089673b547d344a781be4e8a240c733151511c686f90bb04ae3df2236d1c1058249ea234d0bb220a0d0489d44598f420a9222ad97f22510a7e14f855888a3197cba4444d8bde56da222d76303ba00d406c444381024d7a21fc081268910e61e180a088630924152440f8102103c54543cf84de45920d5c42503550ee61e783b8885f014405042a381020f6a06cc0d905462a2a208c41132aa) (q (ReplayFast.packedGroup 6 0xa8206ac005019a0204571808114b60a6c5698829052e00ec0d583b5226244dc6f8877315c244e43ea87df0506033457187c103560ed43078ad314b62ba46f88ae10fc6595456f851901aa190cabd89490b2606541af428395d60a0c574429b81020a5c0e981ab0c7e1f7c9f783e50802057c828800507750a5e066808103850a461d486e107590a1650b8a23085a289201dc03b090218fa07ac0fb01ea3b7207cc0f90c9101767a9810300b900ee142803b052e02041eb81ab10ba1152142c69b0c7200ec14b82910356074c06683b501021ab40e3828507ba0dec0d281eb03420c8cc2b84e10752199c3dd87b90f7a0f5cc6783fd0706218418e8589186e0044b03955d09c6545414d82370cea0aac3c28caf05da4f8416742aba312426c1a59278850b02041c4803b050a0a5c14881ab07061a4415586a5a2ae1a9483a46ad8d3600ec14b81ab029205ca352c34b23f50526a9a87b9029207ac0d7469b80760a5c0d580cd0102070c82c90bb069644ec1c4c85d07ad0e0e8b2907d0696489201dc03b050a0a440e983b501020e0c54d83ea870703340e190df21e6070c15482ab21920e0c1e6403b83a602040af83ad0752174431f885d063a0e241ea91a3284a00ecaea882e885710ac86f42e795a60b9c4de43858c6e0dec1c293dd1096179234bc2c1228d18d631a97de8997132ca5b4673819a070a22ac45522da19cc91b4691a4c245fc1a590928d0b06ac0b9c173217519d68c2927506964262339c34b210919be8748f7301e6401a14dc291053604da32bc4130355193642283d6835706ac0e983608c9340247a980f11f7506de32481b72422093c8f441b784d206da324d23b23b6094c8ff43d187a231fa09cd9570271191633c93428163453405880b72ae104e6002803f027231fa131c263010104e604081390306098c04094bf007e10e20d4d4250351190634781e1079518fe04083d68c7b444ca4390f288c719cc23186992fe9081e3398467040d17667e58f6306863fc215ec3b5076e1762125c24b057918c61258ee48c5b092cb3e44fb849613ea279c24b09e518ae125932c82b3092c0ac436b84960daa222c24b0889188e125969886c7092c1b142ef84960bba0dac1b5151501c60388a8a85bf092c16f430584960c1230cd863151506060c08a8a87c70f8c545415b82b62a2a040c081151512e612584b88c2f092c700405b8496016a03cc24b00f1185612594b48237046c545406184960182308c24b26d5183612589ae8437092c10d460b849634ba304c24b1b0d0236125808c8c0f092c4e0406b80d62a2a283c24b0a0d180612590b888d7092c23545f7849660f22fac24b30b50b8e12582e28be7092cadc45e98496504a2f3c24b0e3d036e06d8a8a8bcb1cec54545e384962fa22f0c24b166d177670a8a8a8bb34b5c54545d7849645a22e7c24b12bd14ce12585328b8f092c59844a38496128a2e2c24b1319170612587028b77092c5a745b9849634922dbc24b327d16ce12591788b63092cb4745af84964eaa2d1c24b264d06c612581b08b3f092c9a2459984964bca2cbc24b2239165612588ae8b1f092cc99458b84964eca2c2c24b326d15fe12599008aef092cbd6456b849657e22b4c24b26d1159e125954a8acb092ca03455984965e0a2a9c24b1405151e12596688a83092cc45453f84965b8a29dc24b2afd14e6125935e8a63092cacc4529a2862a2a293c24b22a914961258d1e8a3f092c69a451d8496364228dc24b1ab5144e125959c8a1f092cb1444f9849638fa267c24b2ec5127e125972c887f092c719443d8496505220bc24b1e5110561258f1a8817092c96343e9a5222a2a1edc72915150f563938a8a852f0a5c545429985322a2a146c28d1515079612581e485230a44545428985122a2a14dc29b15150a5614a8a8a84ff09fc545428b85162a2a147c28f151502ee05d8a8a850b0a14545428185022a2a13ec27d151509d613a8a8a84f709ec54543d184964a52059c0b3151507560ea8a8a83bf092c0ef41e1849607820eec24b03b90c4e1258312862b092c18a431784960c5a184c30915150c0e1818a8a87971cd454543bd84961d121c8c24b0e8d031612580c4854f0a9c54542a185422a2a1c4c7391515076e0ed8a8a853b0a74545436d84961d021a6c24b07b50d0612583d486030c0454540af815e2a2a197cebd15150c7639e8a8a820f553430e85cd019a16243ef91a30bee0c7425a8865007620f42639653020e10f20ebc1d715150c760668a370fd2372a176c00519c902e605c8a8a85ab0b641f88fb685a3094c128824d24763f34b66916e85970204545858b03190af609094b484c708ac1d080a32e0a092c38f83c300ad09665f98afd26ce431211dc23b1f66093c7d0423b84ce096c8e14223937629c402f8ac883e3020454592f316e9010e0218a808397425c7b185751fe106de12e91c6831b2b3c0bec18d02fa099c1348fe11fd615d47b04183810222bc7948ee52976007c5458183001200d443292f3159e054c21381ad8fae0db412d90d3209215d486e41539c9a054c763822304a241c42ba91dc83070204303417d871209cc78a415387960f4478a401f83a6108c210817d02a6060c041801f084229c42118081151652fc0e590a905da319c20a80c7215e260c65c418382a6108400f842303a6) (ReplayFast.packedGroup 6 0x1340a6861f3292153c52d89bd15d62b9c05c87fd2a4605e40754085809a187c03cd44513790136b5480d3048e056c1bc8079009a02ec08292a901a665240a6815b01de033404280c9077e15ea064cae715be033c0f84079809a153caa680bb00f2041495480d33292091c0ad80ef019a0f2c18187a500fe09ec3f78069050e066428b80c91dd5013630f854f2a9a02ec03c81052552034cca48247029a056c07780cd0f2a046c4ca804d060601fc13d82b6809b126caa6849d019a090c0268cb309e5013624e80ef009a103208dc79509ba135c01b85b50895041696785a5122503960678c7a8193033c14340798192153c069815b048e02ec95480cd03e603bc13c807901c9038672280e1049e097472e40e19c92094c73e40bb81c202ec18180c9922605342e681808177034c2a79949048e05340ad80e10796072c08d80bb03fe0b4c04f819f0192187c06686332a9a192c95485a104f604144538923043a1e9496082bb28f6210c25642bb8ede3e6c15bc0691e7e0a1c28b8198843b034c0ad9949048e4aa413d854f2a9a187c06687990eea1fbc4bb84d700d212541439803033107fe0a680e10a9e55340c041cbab8a670208dd2a901c2046c1e5854f09b63bd4976411b8bba126c1e5811b019a10c2070c0d3048e056c077861f0a9e033477a80e10a1e072cce081ff255203bc2879613009e126c13d81f3043909ee077822f800a167210ec241057507fe20b864109b5072e07780d301c2143c0cf8ef5048e056c30f854f0c66072c32592a90b42574cb0983630bfe07cc066861f0a9e192c2d081fb094a1dc4319821d054a0aec3cf8795098607fa10ed2a903f6153c2528771019a08a497684db0f2a3cd40ffc0cd014a3f447eb8fd3085a3f3a0e5c0d301c2091c0ad80cd03e603bc28780a509ea3ed2070c0d3033e0384077985c81c3153caa680d301c2153c24c919702b603bc30f80cd039607fc2d885f3006e124c2b7947b0f7a1edc1b8833d06c107fe24c861f0a9e0334a9184d90b3210ec97696eb0f2a25da0e5c4990c3e153c28792a92c25056e0dd96a881a703bc30f854f01a61264954815b0102244caa685a5259e4c640e5415b81de056a0e5c50f2c2506660028cca81a7091c0698b7b01de03a40cc814d0c3e153c1238d0928b640fc28b8d008333091c0698b7b3292072c0cc87fd1655072e069824714d506661238b0f07e21d540cc887681a70534ca492a901a62cb45868af5056e29a2069c0ef0396153c95480e9029a4afc22087c5207e07fc28b8af901a629720ffcb1101a629820f8caeb15be2b6c41987fd0eb1072eb548081037d05360029949029a2b520b1c08106a905360a689bb02c605ae04082d682c72b1cb0b82471c6a05ac5358a61019e058a0b5c24701962b5c0b1d617029a38d407480a50a9e5534567861f28b603341e487c51e9e40e437889130c3e516c0a685a70a9e5aa4066816302d6020426b844d093a22042d8841f05f905ae396841d1339058eaa6861f019a013c26d84d90bfe220420f81f082b706fcb54414d8c3e54cc16b410180fe2abc1e48aad136e29bc55087c500be3cca07cc7c51559036e06d8df51c1609a46fd40db81b609841378e5c81b739f41328e4881a3389c71788471c3902f62fd85f907fa389473d40858c3e153c20a80d1010a023c01b80bc810b105430f854f09ba166448985d30b9a013a034cf351e8e211c7a24055878e335a023ccd70a46332a022c063000a06fc6f78ae701f2001403181bf1bde150c3a4804700aa585c4de80db008a65d432985ed2fed01160df8749159e26f404a93192e0e0dd4bb692df088e01a43e2808504f62b740228d14810b34ec04284e30fe60d9c1ab40db8606040404a97072eda036c3f98c27010904066bd97210cde05347a481012001053607d98de81f3150c03181bf082a16ec2d2865280c7150c03140f5814a072a02ac54300aa018e04084150b76116cccb80f880ab150c02a879908aa65d404a85ed02c5015602385432c2e033402a806301ea025498c815b1c46164a07ac54301ea15fc28040f58a8616940df8652808b0114291821d1cce3332034cccb19ae664c5178bc703fe3cea031c46309c1015602380050a86585c06680c100aa105428f85bb08b6114c97785b7332e140c02e8e23144a28bc1428717079248fa02ac0550182011c00285432c2e18ec0318069005e03d40a692af12f50536956816b1c2101a60608047000a150cb0b805d144a28c451789d30c5e20cc0bc80f5145a5e5c4d380692a9a285a07ac1bf1bdd018e11781d500ba03d44fb405d80ba018a07ac14d145d018e79f806301e901562a1809501c60154282459382c615fe2f699748a0b56bcc5240f9b33e140a07ac0f51dcd017607c805c872714142bf83931e0d15fe13282691e1114167938f0d04c23cc2271cbb90a462eea1c9c26f1e410dbe271836f04ce0e4a271c36f21c609b485444e1819a3e241829903006e264a231c7010d060e4222ac5050a061694b3f40538116014c009442d803a118a031c06320123cfa1fecebb1d7218121c4cfb104a63fb2031d00900c50e0e1c1885d06990e0e1a0857f001237540e985b30846384a1afc16906810c8e11585d685db025c70342cf87860d82155c03f14510a6e06681c6852f0c2c00f428383f60c6a0cac12b023e))) (q (ReplayFast.packedGroup 6 0x1c5fb844701e9018e02680cd0382091c13d405f809a02040779903019e03249dd80a32bee033403f80a500c6150cb0b96b3322e06dc2f685a5083656bc28084ff26321e543cc826d1fba07741ca805e814b0324afb80ef2776028c0268081320603bc074807f014a3b6c2c88f4880bf2ea40a78e4f1922017c35f850c819f03249dd804d0362205404080cd019e588c130826d096e097a136c081054a0a7c188990284c30564ab040cf809a020406694670ff2640c067825988b20412123c081019a085456791270146060c2ca817d04871c043478390842b02042e6861d0bce0e8412141c1809a033408280d90d1e06c40db861d28b6380a0dbc10501022b3c89380a30b2a054a0d8c08106ce18c42f380a28193205421380c9019a06f40268081320614e45ba4181849e3ef2064c0cd037a0134040990301b20324ccf87a6819306f402680813206033404284e90b6e2b3c34480d90302191c0f880c92c4605f45ff8dd483030204ccf87aa82ef033405dc0bb2a99040612e8fec819f188404080cd0b81032e20a854126c63752032c1ab06c2020406580652e0a133c0ee81df0c460024330819f321501961b08065009a02040bb80ef32060d840658081035608240d583610102032c0bb80652bee033c71c825e819f03bc0d58105010a5c14067809520be13da065c0cb083a0d82067c701033d011604085e702be2b3c2b380ef009a640c20f81bb01b205f402286930a7e5f1c004802f00ba067c32386690192626a065c36100ca0134080808102ee03bc0d5818101965c141d799030baa02142b385590bee0b2a065c18106c201940268101010205dc07781ab061a640c0d881bb036e05dc0778065009a0d84040990303560a9402280e901960f644e340cb8196033c5a241b78b2e0ad47ee41b186c201940d5817701de01340408101061a640c0c083af1bde06c40ee8597000e00247ee80e71d620ad20d8c36100ca06ac0bb80ef009a0204c81818104bd065e0d8808083030d840328101035606049dd84291352175499b418186c201940dd817701de013404099030a7204041b081ab032e0ad40c0419786c202040d5970502e10606040830d0f2a133c0db821504da09547d2407385221b32032c247032e0404202825900ca07040bb80ef035601cc87d8181020901ce1b08073183909660d581c106c2020403284cf061a0a42123c06506c202041239705099d091e0d58259048e48f212cc19702020ad2123c1c106c202040d58247218a0c341b081c10356020412390c500ca1e54080825904da06da123c24704c2453a12cc065038204041b0808102ee06ac16c82590f2a06dc15bc25523d506de8a7917d058e0b0480a8b3b227d01960e0819702020d8404081ab00ca0adc15a81b7061a188c91e82bb04ba09548bd42bba29e09bc8f442b783820d8404081ab056e0a4414f42b786c201940e0808103560c3420f86231b0501960e0819702020d8404081ab01b2019415ac8e9168509ee040853905f907060cb817701de070413d42a7a41a0dcc7e242878a8221a213dc36101020a1c9b3808f048219842a38361010206ac13d428786c202040bb82d9020206ac14385990012025429d836f061a1e5430382a71ece3d241668f78854f0d8404080a502ed0a1e040825f0b2e0c348718f6b04e643b20d9c3d32225065e01f8c1c82e31114082410186c205dc07781ab02020bc460e817107e6020402681bb3206065c1cd81b327ce06c49c396b30ca2039c3d0800703ba0a92080cb4302ee032c1538287056a05dc077804d06c20204c8182d903560294080945b0aaa174c30e84410fe6057c15b80e92632018c2298ebf2cb60c3478a856702090ade0bb8361010202940d582b6820305dc1b08081014a03bc026990305b206ac080954d0a8603a415bd95f155d04060bb836101020294077990303561fcc567815f02020c340868f14856b2d0c0bb80cb054e01341b0808101de0294c8182b5325603a47a442b582ee03bc153804d06c20204c818b43014a539ca968361010205dc0779705084e01fc20e82d517420d84040817705d60ad476e42a786c20bc460e4287873a0d820bbc005182627d40bb8311010206ac14385af05231044b668b74850f0c4404081ab17d60c4404081ab053e0214093808f093d05de4fa81ab06225c1404084fb06de05dc9b3863c81931994064427ba22644dc13790ba819319a40644279809a640a123c24f05a1056e01a815a8317062c39142079e220a7a00ec01d040d063e0c782a484870bbc16f421d8a0e02020ffc2e3010107ce312841883e3090c04041cb99de0a820cfc2410101059e1c08166833720e49c993ef295e581c402882f0f2221940e986e1003e0dec14841818c2212020adc3370661053611b831e82371a9c4c2410daf8a449cb0c8084820b2dd414e40eb8fc2034e2ea80cd096a21948da883b29d50326a7589ea81771e8402c40859f120a9a03cc61d019a345cb7296df25de3e240da404d809a001403c404d809a053430f99490a9e091c040995d1226516c220815b139a272c4e489b10b7e26fc30987c510661ff41e494f72a161afc4dc839b136501e6026861f00f202140a69949048e296c5758ae915ce20cc0bc861b079202ecab7819b134e1f1445993bf021a2b3a05dca5b029a273a042c0850796) (q (ReplayFast.packedGroup 6 0x3042d085ab014e123c344848b041613943d1822903a6249c12e815d010207c2129c20b09ca074c4938d6f04ba0574129823c84bb35a4146825b1c89082e169820b000635ba053c0c1014e22a403781f503a615b412e820b072d08fe0e9823e84171394001813e814f03040e9806f0bf615b42f5886b02ba0204002825d052209d46748cd7027e17ec2f581d310d615b40028ce900061394053820b025e28ba13ac56d04ea211c4938c928523157c6b3427584ea12c475388471ced09d66ac88471add094e7538d6f11fe000c23e84e504ea39120aec56d04ba2b3c493823d04e604fe6a285751ac1030609f8323018204fc0ae827d1c8a5edc2bc845f04a5057609f97b7027e00bc0ae822b2d0509766dd87cf1add05762fd85eb10d602042d0813f315e15b42d6882f000a057209fc25d0af2030409f8d7084bb16842d5848f00de0b7c040803b05c5094e01d8081035615bc2b883d706662114129825d05221bdc23742e3b35e17ec2f5886307ad0b7e2c586e306bd0a466a28d6f0686355a12ecdb51d920d0c73742539d4e36c41a18e6a842f1e5c365870c83e3048c098831a82bb309c76b41239a8e37440c28da2818316ac2d097fb0182360414584f9091d030603785ab0b42030404086230a8e1a2424780753205030601a85ab0b420304cdf848e818308ac060410d90d2620a060c5ab0b4262bc244812300de640c14a80c11c8a481cb66977d021a5b3414a977d0bf617ac4358197006a15b42d685a1324e0572086c5fb0bd621ac2b68dab1c923974ada84e50219065e1568d9c82bb0014613410d9cc60d24625406f8ada15c42d585a102ba04340cb80352d9a16cc31185470d12123c03784f9002605840478e45159e08f412984e4832f04340ae82170a9617e42b785ab0bd6168426f853b099e00bc24785650dba1c9412e410d82ba085c2a4854b0a9a17e42d585eb0b42074c16f84df032e123c45482bb1c8a1c040f8810c832f074c17182290bb6065c1488e4504b635c2171c68f057639146c587010da6178216fc1d302ba085c2a684cd05be1474114815501c10b7e10b84cd006a074c0ae854d0ae216ac2d0848f05c6038404782df00250b8e113806133550b7e0378d9485b7391415dc2bb1ab2093c6a942bb84b60944724425da64a12ca0aec081042e15242a681c71bd504360e3856d0ae200bc0ae8da3021a09740aa828b240e39146e482ad1aed09762fc85eb09be351c01d81851ba104362fc85eb021a137c10881d30a75085e2fc85ab0bd6168426b84d90916122428f8298803b03f416d801c842315b42d585a11a8e3744139825b04ce37847228dc90d1e11ccc9692271a3635dc078821104521492108cd1b1bb216ac2d08ddf091e119c10b410d821a00d40aa82df0a1e391434796cd1aee074c6e8824f1b92084415f8dc2821b0d0412e82bb021a374212ec25d05bf055400a8de085774d9c72242918102015c45491a6847708ec7e341f58522108c04081f508860aec5ba42c5858a3e42151c2a31f5906067d481811fa50b167c9824f1f2d0a8e1518fc08577109c14842a3849e3f5a148c44301020a8c14881f505761e845ba42bb8576020415182630d1e182c16f829103ea0b14188813c858b0204c83978108360b1215dc08105460aea16ac08103ca0e840f042a385aa0a8c0fa842485ab0a8c0fa840e8547020414881d3099e0c3416a82a285bf1bec0fa82910f2a0204207868f07220b56041990685a3041421484d103050a46040816903ea2dd40408169077a07d414891a6857707d410442b584c6060a148c18306160c62137c6b10d9907d69b3808103ea640c18886b104de1b320fac1f501021ac41378be683eb02042dc99030946106c213830b26ce07d4215428780ca0ccc19e427b86e20cf4032426f81860d3401d4147905a16f41bf8146811b023426a4261b206020212ecde11b7e09bc6e8425596f6291c4eb42479e823cbc12e8f1c8383642c04041b79bb2368c2ba8de6835f06bc28a852b188906be61a85191861065e0c1932482df435488582552165053e810899f04de0f7c810410d84aa36fa07ac68f00720782067c6530ca2169cc0b40c9910a220c2d38c02814b020406681bd00360bf41de86211da63fec2bb406380b2167c206405f819a1884143405b81924eec02688150102033405180cf00b6156c00d953328ce0c443298d330bde0d4c2d3887f333e1d5c0db85c70bd2017c1b8833502b20a7a02fc52f0b8a1eba02dc06300be03249dd8acf019e028cafb804d01020334c8180a5085204341ee805b01ea585c0a787c5039e146c726414f81d2640c4eb8a390942291c7a8405b814a020406493bb01460334310818300b503d60409903159e272c3e283c928c20c82052c0c9019e029406687f90f422192052c04d0102640c02f80c927762b3c06780cd143e1f141e497811fb1018e06480cf009a02040668e350036640c031841b032e02942d489a9321502960648e350036033c02680813206018c20d8197019a06bc2f886510f42642a02fc0cf0192013404080ef3206017c031841b014a5accb519916814b032402f80ef019e0134040990300c6106c0cb8eb127762b3c06680a50b5205bc4d480e704da2ffc89380f4814b032402f80ef019e0134040990300c6106c75893bb159e57dc066938701ce) (ReplayFast.packedGroup 6 0x1561768096808f00142ea804500ca066c1e383c301023212022c04507320e8c11088050ab66274c049582808b00140228e3505ad011607780450746175402396070bde534a023c75b0eae011c3cb8054808f4fccbbc404581de318c02280470f2601560df9564808f03bcb0b80450afa03a40328047108a201404e85d5009a025cad980cd014e03040aa903b207a3d5c82084b100a903066318757019a081c02280ef0181029e02280ef019a029c14f80c1837e61f2053c04501de06fc05340bdaefa217cbbc40a798c61d6c04e80ef009a585c40285d5019a18dc968956530fa17ac8b580d92ef23b3cbbe845d073e0a4c2de40459d5203bc02680cd010207d430b9903008a09b2023c09d01de0134b0b88050baa033405380bd1d5205b40cd80e904aa011c04081f50c2e640c0a7804581b20114c3e4047839a011c66f8cd702f2166a05ec0eb07462ba2053c09d012e0134b0b85d51c6a029c0758c84814f0194631819b0d421d2c6748cdf033224cc66b409da9ce381ca2d931b173217bc9c99607083a1d6c3ab800527e62ba4066806502be1a8454a4097809a201430e8681012e380a037c5d5019a02041d38427010a06c420b8595059501b638387a680a704941bb403d82620dda013c5fb0bd61a4c0864003800608940604003804e038405e81d30006105c115822d337a02740374003817a0d9c0e98027007a1a5416a806d0ada449c2fc85710bd6075400186410a9618641f198ef04fe391408880a7055a362402980d0814f211c75a8221020603ec05392071b39000e01380bd03a607541b3803d0d2a0b54036856d224e000c2ae84c9017263bc07b81119d5e088408180fb1a6e481c6cb40f783a603dc75a88471cf103de3c182dc800702f4070823f000636ac0c28d52800702f41b380e102ba01b411f8847004e075401e869505aa15b4893856f0006359c26381f70bca39141578d6b0d3e1aac6b28d4d032e081447e40bd81c2009c01e869505aa01b4422856d224e17e42b785ab0bd616842b392ff0fee66fc11580f7337a124430c84c71cca2b3c05e87cd1d9235bc69f8ec101fa1e0401440bd8bfa17ac0d58c1f017a1e0414840e1804e00f4cdc40d185520342060c027082e02042b691270bf216ac2f585a108e60fbc060409d81c2009a036c02700da074c97f8213013a01b401381d30ace09f47228295007617e42b691270bd64dd404080cd038e0aa46e1409d80da074c013856705123992036c06d00eb009c01e856d224e1a542fd85ab0b425edc1b399850922620c263948e80db009c01e856d224e1a542fd82d500da08b420b832f06f101b6013803d0d2a0b542b691270b5616840368417045603dccde8491042215240e3406d804e00f42b691270bf60cbc03a847b0456048c03686410f5d01b6013856d224e17ec197807508f6048c11592ff337600f434a82d503fa01b472c8eab00061e0c6b2855d1d7101b62b68027224e08ac01e847b0d2a0b540fe81113382048c2fe8571027e1574140809d002601b495481c6832f000c3c28d62827f04fc3c087851d5d04fe72a877f1cb9048e2b691270bf216ac2f585a108e60a2c26e41118ada16ac2d08ddb1bbe1e143bf8dc908e6378203ac027007a1a5416a856d224e17e42d585eb0b4266f424886190a9a152403a971d038e048a03ac0270ada449c2d585a10922153426399bd044a3b0c7668e651a8235c43c080fd149901be0378075047d038629c856d1c8a03842ae82ba81ef16ac2d0854d2f1503069ba86190635009e0608365004d029ece58d3e80eb359c1348d5280df01bc33f8e4880df099c1398e5c804f03041b380a700ea009c0378229024e379a037c075004e029c1298e451cc603040e98e85049e0a6476485fb0bd621ac0ed81d5006a01bc2d585a101ee123c2458d3f042e3914742824f010215c41568d9d00a638bc1018ec5174a0bec5d840f780ea009c05382531c8a398c903819680eb029c03785ab0b423604145848f0242640a013c0a704a603040e9806f08be03dc2728dab1ca219f4013890f113a04fc070990314fa03bc11481fb00ea0444693877d1b0904fe04081d31c9217ec2b685eb053221ac72e8847027d03de05382531c8a00d406081d30bf616ac2f585a101ee39dc1278081053207540ed886b1d3e211c10581b7055a363c903848b0ae216ac2d0920700a6123c6988e21042e09d207bc0a70182074c07b892703e208a40938dd0845315c42d585a10916122428f822883e303040e9856d0b56168450b81f1091639e490380fb1b1107c62b68a1704a60b6472280c103a615b42d585a101020a640ea81db03e20ab410b8d89240e123a07bc0a704a6391401a80c103a601bc2fd85eb049e020414c81d503b6082c435823d0aea211c0db80f7240e235207bc5710b561684247848b1a32085c12e80f71aea014c6d3827584064ec45e3425d9d8a28bc17b8a4c836f15c42d585a10452122c09381b684a701bc5ce420b814e03040e985fb0bd60a6413f81d503b621ac10592071c8a0ab46cf422980da14a2105c0810ada16ac2d0848f0916085c0f88a17024e00146f0884719d107c60f882f505f233920f8cbbf05f62f6a0aecd6f0006398a053c0a70ada2b3a09fc00519d1029e2d085ab014e123c344848b018201bc22f820b09ca1e8c129813f00de)))) (q (q (ReplayFast.packedGroup 6 0x114066863700f20364964808b255e001402e8029145d017602e864709ed00a6002802913ee28941428711078e48fa045c4fd012a348203cc0270c3a01c42f796072726187c0098011008a00d40aa80bf01164bc4b308079000a23143ae4079800a0b9a038c00d004e17bc0389606804f00340668027012e00340668027053e0214047960710820922013c00306ce318c00185d5100a0d9c013864b25a2004c0088079014a18d203cc5d500060d9c00680cd008a004402a802700f2026406c86930c6e37cc3fb816d064902661b3809b01323aa203cc00306ce1a4c01392d1001a01540098011008a033431b807901b21c1c6f987690fee1aa40d480a59d5206940df407980060d9c2ea864b25a2004431b84c11d5205b430281a1037d009e0068003019a01e41b3802680f325bc0068071819a025a02ac0cd0b950036038800d0baa0114053864b00220f9c2b086fd1072033402a80030fa6201487e81d7275a07b408395fb091e4b4431b80792bda15c43f08299002606fca8c832d014901e6941971e80e3175440290fd0006011472086fd0fa66582006c5d5008a000c0538071019a015403c829d017a4aa441480130022003400280ae801b1754053864b008a000c03880cd00aa01e414e80bd097e4aa441483a5002201140688cc12a621db4006823881a3026463140bd8e0218dc37e883909cd02be31b807f14e60d5c1a3811280f301e4053c0450bde05ecb03407980060d9c02a828100e217540098011008a0334968864b00f207ccba586fd2552131c25f8d7d037e4b4440285d50c6e068c0b6893d25f2581203cc5d50c96000c1b38055100a43f40088045019a01d437e985907b6199c3b48b1c80eb5edc414806b2c121f4c1f491270ac21aa4247407180aa175440290fd0022000c02280cd0bd615b42b7896f0c9659540388367133201d4035856080e325bc2ea80030cb200442fd9393100a43f42f592d10d56597c2b6857100aa004c02280cd039201c437e87e100f208e488180a5b1920d8203cc0030fc200442f592d100260ea4ca381be80e317542f5864b063a4aa4c41848506d25474117840680ab175440290fd00060114066863706d620e49d7952f2c1238b43f087d30ad64a641f386a90a7205c4082839f0b9e001c00582db099616f40d081748027011440285d50102386c00990fd06d5004e00180cd03620bf2008c003008a17547d580550022004c0d880a4802317540228fab00221bf402a8003019a18dc30e954d0fce50e4038854502da061c03c80d92c0e06d4383832a802717540228fab00221bf402a8003019a004c0dc887925a217bcb038df308a21fdc04ec367012f030410340718baa4b44093864a802717540228fab00221bf402a8003019a025c04e85450c9617b42f785f12f46581c3b1876127e6057c1fd820706ba01c406c80350b6602bc0099309029501c610382e92af2667c09b822b00e1027604b809d27ea05b204ec00514b600142ea8fab014e027456e40a7808a2b4a04ec179000a20140ce8ade812f17540228fab00221bf402a8003019a4e4c754884106ce081a008c5d51f56000c3e080450c42386c083952f1c5a262c47385450022019e1cf83fa8023001400840558baa3eac02280550dfa4ebc0988e2c80ab03342e58003008a175402a954d2aca192c0de8119037217b42f793932c0e019c7568df308a24fd43fb40678baa015432585ef2726581c2f69565023206f4aa68fab000601140338367044a26646f98501089e2b4c04b800518ee2b3c5398add153e1af4b274067819a559409288290baa04ac0de8fab00ce433c0028ad3012e0fb45d24097800a2b742908ada80cf01641804055800601142a2813125a217bcb038df3277611443fb94a70aae106c1d28005008a000c3e085d51f5600465698acf14e62b7456d806715bd000e00185ef00224e4c20d82d68007004400185d533624b42008c0030022581c2f798e905ad0046066977900061754022848d1f561bf40088055053e03644fd868903fe02f4af293f526750156bbc869f019a000c2ea8045091a3eac37e801100aa025c4fd4055819a1754022848d00063eac37e81f8802308b411986d10db6021414f8bef1639000ebbc848d008a20142ea80cd0c6e000c02a809d074a08b436886db073e2c740608bd70ade4f741968147001e004422e876d1c82029a060c7070df60a7a053c6fd053d027602a80032ef2034402a80032ef201140668841013a17542f7864b25a2210430185fb00aa000cbbc848d008a033431b887b083a038405380c081c3107431b86fd0d06178ccda83850cb61a8a068c045019a581c986933113f6198410340c1840e0fec3448448814f18dc0d282070d461a2458e409d99824cc44fd820680ab5de4022823300aa17bc52892d080ab4d049c94003aef2011436c86e526764d0402297790db21b3c99d8b1d012e1b941ee85d5091a4aa437e80cd053e036405e81ff00060e642e18054812f4b243b680952555000e02297790dca1b6499d841d06361b3c58e83dd0baa123495486fd019a18dc5f7829f09d202f401a800307320534bd58055800a32041108ba518f2316c63d80e502c9011e7348dfb067e36ba022c04d019a01147548047010207d4c3786173206036420f987c808f01540228065008e03340af80050a79) (q (ReplayFast.packedGroup 6 0x13cac18042809f004c040801b019a0214c81861f060a002c004829f01b606ec3198601009e1c24b81404f819a021425b829e8083020406681f500ba07d4954861f0102033436681f501024d9c0278598802b020404585e7002a028c2fb401580260254066808b0d261a3c04085e70036032c0379903017a028c020801480df004c04a8ad300de033404586930d1e219434480810ace179c330865f003653e495487651e2e280404082f3159e12ec08687c518760b9462c40cb80260254569806f019a022c349868f10ca1a2404085670bce198432f801b159e035cc8194f90eca032a06bc0810116179c56780cd0d261a3c2b3842702f9032e78b84bb01f22aba04ac06f019a022c04085e70026006c026805b00ca020405185f70c462b3c51f987280df022c34780810026006c1d381ff00de57c42cb80148117032c04a808b03ea1a2c32f866301d65fa4009801b01020334af880a3266e0dec18b8428812b022c34580cd01965ac4009865f0cc6022c07581f50c3e1a0c39b865101020254af892a900360334b8280d7062e23ca086c42f18ad032e04581f50cbe198c0758737010203340658095069d032e213808b03ea187c32585a10102033431980cb0d99022e3308081019a022c0408107819a0162081c01d054d03ee0e9840309d903de2c185812e7611a2076c03f057103ae39081f481d3499c3c0926481cb120c06a40e18a02121cb2a40cb8196020205ecd0d017a063404040df87920202068c18117363222067c15f2816050a064c66103c902fe2328608817b449ca8792ec808b06bc02240af876a074c1f540a79f663f0c1a18f5c814b0014350409d803e13b204dc039337e0ca40b0404580ca307a00ecfbf003a0e247f6809b04d23fbcc128fda803b0b4c135826704a2495c8fb81ab070649f400e803906b2011200ec26b04ce495c0e9856724ce07940ee868924ee0c8c1098f45003a470204dcfbf05a60e247f687770dea09a47ed81d303560e0c2b38ff11fc619dc04e81fb01360794331868931323f9c7e586990f62563432e822b0f96241421a8ee2813706ac01c809a813b06ac0e981dd0b1e026e1ac85d881334d2405a4097a55253e429b954d0de1025626683bc811718b42064079838a06ca03ad36707fe069c8bf82b7247901c62aa985280d31c048d34067807e2f0200ac015041d011691a8343213d009e32981253205004e0408013042a028c022841b084e0324033879b004e04a418b402781020114213841b0192009c066807100d21c1cc8540718026085404080a3008a109c20d80c900ce1e6c18b40698026085404080a300ce0114213841b01920c442a284510bc2009c0668045084e0702033c045084e106c06740458102004c10a80a30b2a011489381b1004e03340c68013008a009c033866104c203340de80690101011e2ad87ae8027009c06682fd004e0204066841b084e03249dd80a300ea0a9400985a7101e194c3cd92c90a8a0c5a022c0270006011c022806700f2010c0384079808e01140338075804e02040668427268e360a038d95d008e01140338027010203341824043a552013404080cd016e00ac0198393016a028c37780430a163a445694067806a0b52023d2a90c3e009c0668047010a036410a92ed043a137a023c61f004e0204066841b084e03249dd864f333e028c2d382a51102105c48d4045808a154430f802700aa020400180cd0c6e011c21393472776193c05185a10b4e16a423a8d8325524eec051807f009a020406681b1044600a2023c045004e019c02340698c5a0ee2033c0810aa203340aa8410808f19840138081019a03b2022c61f004e020406694490ca216842d38427083a2204301844d13fe1a54298829e804f020400180cd03ea013430f8047091a11ac01381bd084e10740228d330d1a1a3cbf4933700ce51242d388810bfe13642d18335301a0dc2033c08103ea0176266902c804f07d40268081008e123430f80cd0c9e19442d085a7099a009c347805d110a667c104405d810218dc20d80cb0209011e0fa861f009a0204001868b008a4eec32884cd0aa6187c32785a72776028cb1d804d01020334a2a85c126820b42022c081214a10743159758805301a40c58246804f0db4315884110fd004e040999f0c1900461859902801b04a4c814003808a0044006800301020e9c18b4003801a004400180450636004c01496070ec21d8c9f98047004e0d82023c003100a187434087d52ca9009e009800d0022011418d8003073e089401496070ec21d8c9f980cd315a1e72009c00d0022000c02285d5019a18dc1bb831b046200a4b0384511be6004c31093af020e38b43f0805500d60f540eb80750ac22f5c411943b06c202942539635008e009c6d683451bf1009e19d83391b49004e02285d50022003418d80292c0e37cc228939306ee000c40280cd0c6e01740338027034a004c2f5861f0c3a029c2de89870fee4be496481d51d9e0a92033c067063501769dd83a50fed00a61d2816c804f17540018045100a18dc9c99607034a068422886e724a5004e00881bf001a011418d80030c6e1b941d28ea902da02940d0960708a237cc24287f701be1874961400d8006033400680270bde581c04e85d5100a000c03897b7004e187430f9127001a01542f7960702364e4c2f580130022) (ReplayFast.packedGroup 6 0x72c08e8115025e0c24017802122ae408c8f8867b125212bc1ad88a512da636c8fc8d51233208048f9868708fe1a7c8a04021802e010404f870f039604740978195004212bc8964021810e005c020809f0e1e072c08a818f004222944b6804f0c9a6252027d019058e0afc8c78d51228d008600b8041013e1c3c08e819501de02b401090ba805f005c020809f0e1e072c0978115023a06540779271005e008c0279893015a021c811404f8082027c387811d031e437c452896d0c9a1912017c0170082027c38781cb23de40f416382bf24d235448dc402793fa009a00bc05d092e00bc0e9822b03c6005c32f93770781005e00b809f092e00bc02780810535005e02e802f03a608ac0f1866d25fe55d404f8497009e00ecc5780ef002e017c1c5927101d204b4230405f800a021c01d80810356033402f80e9004602b445088a51e6e25b421984370ae601a493b86bd00ce13aa034c1ab0dee1e0497e927880bf021c01d922124321bdc01180ad09da22944229990802f027c24b81d3315e00bc0278081007608ac97f800500be04b487980172249017e3d784db24e2334a00bc0ef00ba00bc0e9822b03c619b432f92ff013e125c027803b0046005c2589271025a44da00bc087015a22944b682a926ee005c8e0405d805e074c11581e30cbe4bfc04f8497009e0204c57804123a2017402f8069000a01b408b902305660c9c8cc406d8082033415581c521bd01a6020802f0456125c8e880ef01e6596c811405f808247448f9803b23ee1e04040809f0f5e136c438405d8082027c24b802f009e00ec8fb84a5095e12c48f891b123dd013e0e9853b0085012e115838c808f0104ab593231859010e020801d24420c1c7e2404182d60d0421083410a72074c276809d0846028c31280410186010c431840b0a224b84a844043808213b4061842307065422020c09d0146108c2cf81d309da1894a8484150ace25cc26f808f0a4d00f611b807c806f074c7548018806706ac7e58f8f067e3d8a013c1d312e10096016808103a601dc03f80250096115c4028019815e00360d581d3019a070c006815f014a4162006c00d003203340e181ab004e16240728172804f03340e190bb03f617442b981ab03a603dc89291a3090600ec06a80dd226e11a4258934b1ef9006606681c3044a43cc1cf821321920ac4bdf400d819a070c27685d10356074c3ef862523465cec97f8468800f427c85087732135000e001805f0a72000e71693af0006005401e80cd00e5000e06680031c5a001c006825901a610fc2ad90cd002a0b3c01b400d800614e402f4007800638b402685d50b0a5382001c04d0baa001c001800d004d000e0038003019a02ec032801900660f0c01bc065009a0054066800509521a847af4033803201940c383c3000a019400a80cd0a7900660af8007000605da003c003019a40b402780070cd218b2003c04f011e00642b9800300ca0134066805d01b601a400387f70daa011cc814007808200dc01580710066001c2ea80cd0c6646d4021827b08ba2024bd740698a86127a02ec04f003215cc032804d0baa1c04c2c83910086202487e404f803215cc001804d019a041414f855d02b2616402e401980060134066801902b212e4027868d0cd61c04082855d173212aa027c04d0032056400180cd009e041402e9859030e640a02ec05d009a372c29980cd050d017602685c6809f013400c8159000601942ea8015019a1c041c8868b21fa372c4048c93009e010c0e7805d02ce02ac7c2834b1ebd017603280cd02be0cf2021c0cd02b60106047804d0189006600180cd010a0a7c04780190ab6127a00cc0cd04f20212001c5d5002a000c2c580408007175400186e1044a010c8da80190cc21a3c3d787a70a861dba027c3b7078a33a200cc5d50dc2179c1128043105e084c0fd856700ca013440a80cd0bea07942a39425001600643799911009e1c0472680d102a619c450b8c930152029c162823b0f62017437d82a280bb1a744a09320809f01b406c40438bce013406697770a7e1a4c2d983910012090406c4019809a175400a80cd0ab600641878565008315644b84019864604dc00c80d90a261eaa00cc68f099e0e443708562802b0334009801b00820054af880190102640c0fa838e803301049dd806e802b010400c801500ba4eec0af80130c7607ba00ac0150086064200cc04127760054009842f1845005604083c300824eec00a808100d2013c04080cd0032010c29c91a680330334020808b03ea187c32884c727760062045c0cd00820204027825e808701049dd80150fe61fd43338042809f01049dd8081009e004c00d80a3062e004c00d82790101013e02093bb002a020406680a303be013c02e829f011e067c33280c101161e9c3d585550dd9022e06680c101022b4cb99850b3182483202ec1f5099a187c328404f802a020402093bb019a028c0ef85088083010430e85cd009e0174adf809503ea131c2c38511011602042f380cd0b32469a027c0810082179c066804d0116013a02ec0810082179c00a80cd0116017404ac0410102179c083808b8082004c00d80810b460264c814041802a0204034804080df005404080698146077a020c42700810176034836c809f07d402c4043819a18844f540418026006c04080cd00820c1404299030c3e))) (q (ReplayFast.packedGroup 6 0x102001c00f000e000c1d6400f801651a4003800f062a0e7c01d8125054a1cdc01e81c3091a13c47d582cf0fea169401b40418016469a01ec00b001e00ec0039469062a046410c83f9059e0b0a01dc00b000e0b3c8894037801620e4a34812b0232002c408937d1102665400092cf1be500c6090812b0411003e005946906ee001e005831d00d600ec02682a510ca025c954800f016a1bc404082e101721294005829f0ed60a940408845006e00f402098d9000e00c4013989512d223341419982800f002c00381e9058241b2020c00b231a1dcc8c481e90d2d00c601882c7208227e416091c0807b002c92c918f24f600c485040378016479401b91f88077002c007831d054a02e404084a5108a071c88990df20b242ec0189136806f455c83a91ef23ee2eb433c86f50ca900c64e28bac801f002c018831d054a003c9a4403180160c741b48864801f002c18e82a50062003c04b8864801f002c0188081063a015400782a5016602e4073804d05c21dac0028351141e0744cb34031801601ac0184033800a00fc61440318016020418e82a50172211425280b3001e0fdc04081c501c610041f290d1215e445480286f70112293a017c00b241900b60059176804f002c92b402584860134992402380161b32010c2612552088a00fc3a3074a0c4a00cc00b1b05005e00b91f704e63ec200bc25b0201003664f86148017002c040800501da002c040800507ae002c04080cd002e070c006803b0356074c1dd905901f6621c0af4017800a002c0408b5f002e002c04080cd0326006200bc16300170d0400c80170082074c2768423052e020c0b4801f008612cc6a78133027a0fd442c84cb0a76024c005817f124a04e200fc4ed0032020c0b48627003e0a5c0e980b700420094262885d09a6216405199390b1a62148e24021884601040e9802680330064211829b0033010486f80191efa0ed4010808104a20422010c4ed00323df400b8f010682008480780f10441008642280171e0200647be8021051243cc07e89ba804300ec89b80171e02010486f80191efa008c85d8021227200b4252989512d2233489181fb262260d2016c0171e0200647be80cd123e44b407f84af0489008616090c926b244c410687730e31006600c802108460062010c0810082074c16496cd084200b200cc04103a603340e3801900420a54013d6cd0591008602090df0356074c066817308261ee40a481eb079a00dc01883ac803303340e380170356074c288815f269617cc9408573051e0a5425297d5217611a406e85832249005e00b802100320204210842300590096020956b008e55ca00cc1ab002e009c00c8021004a047c209402d8082437c01690ba804b00943dc81eb002e009c08f81210216074c01b900f21e60ecc10f9820804f009402081d30536009c3dc81eb006e0ecc118821f167e43ca016c24d21e5009e00b829b0042006432b4025804a0a6c0d58019002e00840b94025802e008400c811f0d0900860e997ea802f006400b81ab03a60094010802700965edc33185d903d600dc1d94027802e00640198f6303563e3c1a58ff1004200943dc81eb1fbe01047d881d307520df455440238082008a010c04103a6009a00cc04103a6006401080250766009e040842106460fd2010c01903a600841d6802f004e4d240a0815f005a0bfc4c4810b08f20e1ca82951a805f047c14d402783a6006401083b3043e01049b6867302a100860e98041076a0204211832321be53fc08440198082074c07d8019010210841d385d707ea033c21e401981f666cc01681d30042009c9a4893d02be00640a085d1100a20bc2de84770079009e00b80fb0356074c01283a91012009c8838f8f315e055c007809a804f074c0a24025808208c4115802387ea013a010c6370031005e02081d3013e005c010802f010200ec150823100460a6cc898ded0049008e0138041013e00bc01d8017054208c40118081004206ac0e980cd038a437c20987b903d600dc88d83ab00630df462440278082027c017803b002e0a84118802103a6009c0168a3c804f008c066802f010200840e38149002e195a011c041013e00bc01d801705420204011802103a608c401383b2805f005c020809f07ea0084118802e8047008400b809f0082008c1fa8235005f108418940238042005c04f8041010200ec150823500461e6418d40238082027c01d8017054208d4010802f0092008c018847f00f5008e020809f0076005c150805d0f461dc40179359046a06ac0e99271004647dc8fc91f123de19e4c6d89691e6e23fc481913308be15cc35289370a69008e01d809f24e2136c0ec803b019a017c23680870dee008a02fd269058246e2011c0810cf2008c38d896912d63cdc45188ff120602b422f852d0ae60014314405d8082027c01d8017054208d40408021063500be020809f0076005c150802f04ee017c02e91f9059a466202fc0412046410c160901c80bb010404f803b002e0a84040823500420c6c3d1877100ba0b1c939405d8dee12bc163918f0cf649fc1ad402f807601048fb927b058e4102010c02f002e027c020802107ea095c09590ba804300bc0108017013e010401d82a1022a4104163927b1aa20afc8e0404f80760a82017c021002e027c02091f700760fd409584708043005c04f80410e1e) (q (ReplayFast.packedGroup 5 0xc00480810a72167c1384003801202040018022800f002c003800f0059001e00396c6801700bc0039220801300541d18081003e105c0c180190002002453e86090a3a05542d89903001a1a4c048861f09ae1524010800a80130004040801f082e16dc56780190306002400e8417002203d42a984bc80130004040801f082e16dc00c8183004a0c5c5678081082e002400b803917fe078433080268013060c04086932c4607840048026803b020400f8019062d005600a80008033000400c8081009a016c51f81f53206109c00e4027833e004200cc029004e020400f841703065dcc07a800101025dcc0fa85b7009a57c45678553003100a6040801f0a35009e00f80810c12198425b8081003e1824349851d03fe29f40c1800100420984954804d00fe002a00ec01d1f89002e0058028803f002c1314019801606b200bc00b02f9004600580d8801f0994013400784d20f3a000c00b0002020400384110b3e040a003c001003e0064015800f003e00040408019002e060c00380108057002c0408017006a15a402b903b23ca04841138061017e29da00bc00b002e04ea00cc01f01020064b82851a803f002c000806301010066005800101020cdc00c802700ae007c27c840d00b2023c125401f801601cc906810304ca18b401580c922ed00661e180808003000400c800f07c100660408539001602041378b74801f037c09a400180160ad404081f50a720002003c00b0102189c2e0800100160ad2000c00b000206cc00340018002109c0074003884e002c0d940018016000c00087e10032001c31388670bbe20e401886cd00160e6400f80b100e900c600580368003002c00386cd001600cc0188007000258ec09291a68003002c00083d1234e0494002803f03cd00de8d380068067002c018800706ee1b3200cc00b00620a7c152800700a6002c00c40318016001c398840c8007002c0188003000e10348d386cd0e620494b1d83c3000100c6005800f0062001c206873106ed000e00380310006002c03282cf006601e400086cc800700c400180070c760b3c0504031801600dc01d8003000e469c2698031234600546128c1d18420bc401f85c9181a3a2c5a14031802a00c201dc00b000e1b348d380370e620054001862708720f0c1f582f11d123a1c000818910aa023201bc00b081a001a018c051183900666c180068007000c063800f000e107c1d8400f8046001a001c0070046002ca34800706ee002c0038003006e0064007883928d211c40908129021e1314269816f00020eb4b04821b062a0384a1984ef057a0112000c00b0062000201bc00b28d2001c1bb8007024a) (ReplayFast.packedGroup 1 0x1456380010006004c00d40038016109c00480810812002c21380090102001c9b380028017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38821 : (runProg 6 (evenMask 217) (s38821,get4 s38821 0) p38821).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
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
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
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
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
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
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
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
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h29 h64 h76 h78 h87 h92 h93 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4077 u12 12) u29 29) u76 76) u93 93)
  have u81 := (R (R (R (R Z4078 u12 12) u29 29) u76 76) u93 93)
  have u33 := (R (R (R (R Z4079 u12 12) u29 29) u76 76) u93 93)
  have u97 := (R (R (R (R Z4080 u12 12) u29 29) u76 76) u93 93)
  have u14 := (R (R (R (R (R Z4910 u12 12) u29 29) u76 76) u78 78) u93 93)
  have good : Claims4 f s38821 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u43 Z3018 43),(R Z7056 u16 16),(R u1 Z3 1)⟩,⟨Z993,Z4835,Z7653,Z993⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5462 u29 29) u93 93),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u109 Z2326 109),Z6320,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z193 u76 76),(R Z3260 u128 128),Z7243,(R Z193 u76 76)⟩,⟨Z1128,(R (R Z4949 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1880,(R (R Z5713 u29 29) u93 93),Z1880,Z1880⟩,⟨(R u49 Z2532 49),Z6590,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z369,Z3619,(R Z7350 u16 16),Z369⟩,⟨Z1239,(R (R Z5033 u12 12) u76 76),Z1239,Z1239⟩,⟨Z2044,Z5816,Z2044,Z2044⟩,⟨(R u113 Z2714 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u14 Z677 14),Z3849,(R (R Z7473 u64 64) u128 128),(R u14 Z677 14)⟩,⟨(R u92 Z1390 92),Z5302,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2199,Z6116,Z2199,Z2199⟩,⟨Z2853,Z6934,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3078 u28 28) u64 64),Z7103,(R u1 Z41 1)⟩,⟨(R u92 Z1024 92),(R (R Z4858 u29 29) u93 93),(R (R Z7684 u64 64) u128 128),(R u92 Z1024 92)⟩,⟨(R u92 Z1662 92),(R (R Z5605 u29 29) u93 93),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u109 Z2358 109),Z6374,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u14 Z249 14),Z3375,(R (R Z7291 u64 64) u128 128),(R u14 Z249 14)⟩,⟨Z1144,(R (R Z4982 u12 12) u76 76),Z1144,Z1144⟩,⟨(R u109 Z1931 109),(R (R Z5736 u29 29) u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2603 113),Z6640,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z391,Z3679,(R Z7380 u16 16),Z391⟩,⟨(R (R Z1275 u17 17) u29 29),(R (R Z5049 u12 12) u76 76),(R (R Z1275 u17 17) u29 29),(R (R Z1275 u17 17) u29 29)⟩,⟨Z2061,Z5974,Z2061,Z2061⟩,⟨Z2763,Z6820,Z2763,Z2763⟩⟩,⟨⟨Z753,Z3879,(R (R Z7511 u64 64) u128 128),Z753⟩,⟨(R u92 Z1450 92),Z5351,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u107 Z2226 107),(R (R Z6168 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2882,Z6960,Z2882,Z2882⟩⟩⟩,⟨⟨⟨Z88,(R u109 Z3145 109),(R (R Z7169 u64 64) u128 128),Z88⟩,⟨(R (R (R Z1089 u81 81) u87 87) u93 93),Z4881,(R (R Z7781 u64 64) u128 128),(R (R (R Z1089 u81 81) u87 87) u93 93)⟩,⟨Z1774,Z5630,Z1774,Z1774⟩,⟨(R (R Z2458 u16 16) u64 64),Z6440,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z296,Z3463,(R Z7309 u16 16),Z296⟩,⟨(R u23 Z1161 23),(R (R Z4999 u12 12) u76 76),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1973,Z5753,Z1973,Z1973⟩,⟨Z2650,Z6682,Z2650,Z2650⟩⟩,⟨⟨(R u65 Z434 65),Z3719,Z7405,(R u65 Z434 65)⟩,⟨Z1316,Z5235,Z1316,Z1316⟩,⟨Z2082,(R (R Z6026 u64 64) u128 128),Z2082,Z2082⟩,⟨Z2782,Z6874,Z2782,Z2782⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R Z4743 u12 12) u76 76),(R (R Z7563 u64 64) u128 128),(R (R Z825 u76 76) u78 78)⟩,⟨(R u14 Z1535 14),Z5377,(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u43 Z2243 43),(R Z6236 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2946,Z6979,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3204,Z7193,(R Z162 u12 12)⟩,⟨Z1106,(R (R Z4930 u12 12) u76 76),(R (R Z7817 u64 64) u128 128),Z1106⟩,⟨Z1840,(R (R Z5656 u29 29) u93 93),Z1840,Z1840⟩,⟨(R u113 Z2507 113),Z6484,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z341,Z3551,(R Z7332 u16 16),Z341⟩,⟨(R u23 Z1208 23),(R (R Z5015 u12 12) u76 76),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z1995,Z5773,Z1995,Z1995⟩,⟨Z2672,Z6726,Z2672,Z2672⟩⟩,⟨⟨(R Z509 u76 76),Z3799,Z7430,(R Z509 u76 76)⟩,⟨(R u92 Z1345 92),(R (R Z5260 u29 29) u93 93),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2098,Z6074,Z2098,Z2098⟩,⟨Z2827,Z6913,Z2827,Z2827⟩⟩,⟨⟨(R Z932 u81 81),Z4791,Z7601,(R Z932 u81 81)⟩,⟨Z1578,Z5414,Z1578,Z1578⟩,⟨(R u45 Z2309 45),(R Z6278 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2985,Z7018,Z2985,Z2985⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u107 Z3035 107),(R Z7064 u16 16),(R u65 Z20 65)⟩,⟨Z1001,Z4840,Z7657,Z1001⟩,⟨Z1627,Z5484,Z1627,Z1627⟩,⟨(R u45 Z2330 45),Z6332,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3317,Z7259,(R u1 Z206 1)⟩,⟨Z1132,(R (R Z4954 u12 12) u76 76),Z1132,Z1132⟩,⟨Z1884,(R (R Z5719 u29 29) u93 93),Z1884,Z1884⟩,⟨(R u113 Z2552 113),(R (R Z6600 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3635,(R Z7363 u16 16),(R Z379 u16 16)⟩,⟨Z1243,(R (R Z5037 u12 12) u76 76),Z1243,Z1243⟩,⟨Z2049,Z5852,Z2049,Z2049⟩,⟨(R u113 Z2725 113),Z6784,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z3860,(R (R Z7482 u64 64) u128 128),(R (R u14 Z693 14) u16 16)⟩,⟨(R u92 Z1394 92),Z5308,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2204,Z6134,Z2204,Z2204⟩,⟨Z2863,Z6941,Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u92 Z3093 92),Z7112,(R u1 Z45 1)⟩,⟨Z1028,Z4863,Z7703,Z1028⟩,⟨(R Z1675 u128 128),Z5612,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R Z2381 u78 78),Z6388,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z263,Z3393,(R Z7295 u16 16),Z263⟩,⟨(R u23 Z1149 23),(R (R Z4986 u12 12) u76 76),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1950,(R (R Z5740 u29 29) u93 93),Z1950,Z1950⟩,⟨(R u113 Z2613 113),(R (R Z6650 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z395,Z3684,(R Z7384 u16 16),Z395⟩,⟨Z1284,(R (R Z5053 u12 12) u76 76),Z1284,Z1284⟩,⟨Z2065,Z5984,Z2065,Z2065⟩,⟨Z2770,Z6826,Z2770,Z2770⟩⟩,⟨⟨Z764,Z3883,Z7518,Z764⟩,⟨(R u92 (R Z1460 u76 76) 92),(R (R Z5365 u29 29) u93 93),(R u92 (R Z1460 u76 76) 92),(R u92 (R Z1460 u76 76) 92)⟩,⟨(R u107 Z2230 107),Z6184,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2889,Z6966,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3179 u64 64),(R Z7175 u16 16),(R u65 Z115 65)⟩,⟨(R (R (R Z1094 u81 81) u87 87) u93 93),Z4891,(R (R Z7786 u64 64) u128 128),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,⟨(R Z1780 u97 97),Z5639,(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨Z2479,Z6458,Z2479,Z2479⟩⟩,⟨⟨Z300,Z3488,(R (R (R Z7319 u16 16) u64 64) u128 128),Z300⟩,⟨(R u23 Z1165 23),(R (R (R (R Z5003 u12 12) u29 29) u76 76) u93 93),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1982,Z5758,Z1982,Z1982⟩,⟨Z2659,Z6694,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z449 65),Z3758,Z7411,(R u65 Z449 65)⟩,⟨Z1326,Z5242,Z1326,Z1326⟩,⟨Z2086,(R Z6040 u16 16),Z2086,Z2086⟩,⟨Z2786,(R Z6885 u16 16),Z2786,Z2786⟩⟩,⟨⟨Z883,(R (R Z4748 u12 12) u76 76),Z7571,Z883⟩,⟨(R u14 Z1539 14),Z5381,(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u43 Z2248 43),(R Z6246 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2960,Z6988,Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z3208 u128 128),Z7203,(R Z167 u12 12)⟩,⟨Z1110,(R (R Z4934 u12 12) u76 76),(R (R Z7831 u64 64) u128 128),Z1110⟩,⟨Z1856,(R (R Z5660 u29 29) u93 93),Z1856,Z1856⟩,⟨(R u113 Z2515 113),Z6498,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3561,(R Z7337 u16 16),(R Z350 u87 87)⟩,⟨Z1212,(R (R Z5019 u12 12) u76 76),Z1212,Z1212⟩,⟨Z2020,Z5777,Z2020,Z2020⟩,⟨Z2676,Z6739,Z2676,Z2676⟩⟩,⟨⟨(R u43 Z531 43),Z3813,Z7440,(R u43 Z531 43)⟩,⟨(R u92 Z1349 92),(R (R Z5265 u29 29) u93 93),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6088,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2836 u87 87),(R Z6919 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u23 Z941 23),Z4797,Z7608,(R u23 Z941 23)⟩,⟨Z1582,Z5434,Z1582,Z1582⟩,⟨(R u109 Z2313 109),(R Z6288 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2989,Z7031,Z2989,Z2989⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u107 Z3044 107),Z7069,(R u65 Z28 65)⟩,⟨Z1016,(R (R Z4850 u29 29) u93 93),Z7663,Z1016⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5597,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2334 45),Z6340,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3327,(R (R Z7264 u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1136,(R (R Z4961 u12 12) u76 76),Z1136,Z1136⟩,⟨Z1888,(R (R Z5724 u29 29) u93 93),Z1888,Z1888⟩,⟨(R u113 Z2556 113),Z6616,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z383,Z3652,(R Z7368 u16 16),Z383⟩,⟨Z1247,(R (R Z5041 u12 12) u76 76),Z1247,Z1247⟩,⟨Z2053,Z5954,Z2053,Z2053⟩,⟨Z2748,Z6794,Z2748,Z2748⟩⟩,⟨⟨(R (R u14 Z697 14) u16 16),Z3866,(R (R Z7488 u64 64) u128 128),(R (R u14 Z697 14) u16 16)⟩,⟨Z1404,Z5312,Z1404,Z1404⟩,⟨(R u43 Z2213 43),Z6144,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2867,Z6946,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3105,Z7138,(R u65 Z65 65)⟩,⟨(R u92 Z1032 92),Z4867,(R (R Z7711 u64 64) u128 128),(R u92 Z1032 92)⟩,⟨Z1748,Z5618,Z1748,Z1748⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6398 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z277,Z3451,(R Z7300 u16 16),Z277⟩,⟨(R u23 Z1153 23),(R (R Z4990 u12 12) u76 76),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1962,(R (R Z5745 u29 29) u93 93),Z1962,Z1962⟩,⟨Z2626,Z6660,Z2626,Z2626⟩⟩,⟨⟨Z399,Z3694,(R (R (R Z7391 u16 16) u64 64) u128 128),Z399⟩,⟨(R Z1304 u81 81),(R (R Z5197 u29 29) u93 93),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2069,Z6002,Z2069,Z2069⟩,⟨Z2774,Z6852,Z2774,Z2774⟩⟩,⟨⟨Z774,(R (R Z4734 u12 12) u76 76),Z7535,Z774⟩,⟨(R u92 (R Z1464 u76 76) 92),(R (R Z5369 u29 29) u93 93),(R u92 (R Z1464 u76 76) 92),(R u92 (R Z1464 u76 76) 92)⟩,⟨(R u107 Z2235 107),Z6206,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u49 Z2902 49),(R (R Z6970 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3183,(R Z7180 u16 16),(R u65 Z125 65)⟩,⟨Z1098,(R (R Z4921 u12 12) u76 76),(R (R Z7790 u64 64) u128 128),Z1098⟩,⟨(R u43 Z1789 43),Z5647,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2485 u128 128),Z6466,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u23 Z314 23),Z3496,(R Z7324 u16 16),(R u23 Z314 23)⟩,⟨(R u23 Z1173 23),(R (R (R (R Z5007 u12 12) u29 29) u76 76) u93 93),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1987,Z5763,Z1987,Z1987⟩,⟨Z2663,Z6702,Z2663,Z2663⟩⟩,⟨⟨(R u14 Z477 14),Z3762,Z7418,(R u14 Z477 14)⟩,⟨(R u92 Z1334 92),(R (R Z5247 u29 29) u93 93),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2090,Z6052,Z2090,Z2090⟩,⟨(R u23 Z2797 23),Z6894,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R Z906 u17 17),Z4772,(R (R Z7577 u64 64) u128 128),(R Z906 u17 17)⟩,⟨Z1560,Z5393,Z1560,Z1560⟩,⟨(R u107 Z2271 107),(R Z6258 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2971,Z7003,Z2971,Z2971⟩⟩⟩,⟨⟨⟨Z179,(R Z3232 u64 64),Z7218,Z179⟩,⟨Z1114,(R (R (R (R Z4941 u12 12) u29 29) u76 76) u93 93),(R (R Z7839 u64 64) u128 128),Z1114⟩,⟨Z1864,Z5700,Z1864,Z1864⟩,⟨(R u49 Z2524 49),(R (R Z6530 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z354,Z3578,(R Z7341 u16 16),Z354⟩,⟨Z1216,(R (R Z5024 u12 12) u76 76),Z1216,Z1216⟩,⟨Z2028,Z5789,Z2028,Z2028⟩,⟨Z2680,(R Z6764 u16 16),Z2680,Z2680⟩⟩,⟨⟨(R u107 Z557 107),Z3826,Z7456,(R u107 Z557 107)⟩,⟨Z1358,Z5270,Z1358,Z1358⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6098 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2840,(R Z6925 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R (R Z983 u81 81) u87 87),Z4809,(R (R Z7622 u64 64) u128 128),(R (R Z983 u81 81) u87 87)⟩,⟨(R u23 Z1592 23),Z5438,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2317 109),Z6296,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2994,(R (R Z7036 u64 64) u128 128),Z2994,Z2994⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z3074 u28 28) u64 64),(R (R Z7081 u64 64) u128 128),(R u1 Z37 1)⟩,⟨(R u92 Z1020 92),(R (R Z4854 u29 29) u93 93),(R (R Z7672 u64 64) u128 128),(R u92 Z1020 92)⟩,⟨Z1654,(R (R Z5601 u29 29) u93 93),Z1654,Z1654⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6352,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3353,(R (R Z7282 u64 64) u128 128),(R u65 Z237 65)⟩,⟨Z1140,(R (R Z4965 u12 12) u76 76),Z1140,Z1140⟩,⟨(R u109 Z1918 109),(R (R Z5729 u29 29) u93 93),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2576 49),Z6630,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z387,Z3671,(R Z7375 u16 16),Z387⟩,⟨(R Z1251 u87 87),(R (R Z5045 u12 12) u76 76),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2057,Z5962,Z2057,Z2057⟩,⟨Z2756,Z6809,Z2756,Z2756⟩⟩,⟨⟨(R Z748 u16 16),Z3875,(R (R Z7500 u64 64) u128 128),(R Z748 u16 16)⟩,⟨(R u92 Z1443 92),Z5344,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u43 Z2222 43),Z6158,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2873,Z6954,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u109 Z3134 109),Z7143,(R u65 Z69 65)⟩,⟨Z1038,Z4874,Z7771,Z1038⟩,⟨Z1768,Z5622,Z1768,Z1768⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6420,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z289,Z3456,(R Z7305 u16 16),Z289⟩,⟨(R u23 Z1157 23),(R (R Z4995 u12 12) u76 76),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1967,(R (R Z5749 u29 29) u93 93),Z1967,Z1967⟩,⟨Z2645,Z6674,Z2645,Z2645⟩⟩,⟨⟨Z403,Z3712,(R (R (R Z7396 u16 16) u64 64) u128 128),Z403⟩,⟨Z1312,Z5205,Z1312,Z1312⟩,⟨Z2078,Z6016,Z2078,Z2078⟩,⟨Z2778,(R (R Z6862 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z812,(R (R Z4739 u12 12) u76 76),(R (R Z7551 u64 64) u128 128),Z812⟩,⟨(R u14 Z1531 14),Z5373,(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u107 Z2239 107),Z6222,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2928 113),Z6975,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3193,(R (R (R Z7187 u16 16) u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1102,(R (R (R (R Z4926 u12 12) u29 29) u76 76) u93 93),(R (R Z7795 u64 64) u128 128),Z1102⟩,⟨(R u107 Z1827 107),Z5652,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2492 49),Z6474,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z330,Z3543,(R Z7328 u16 16),Z330⟩,⟨(R u23 Z1204 23),(R (R (R (R Z5011 u12 12) u29 29) u76 76) u93 93),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1991,Z5767,Z1991,Z1991⟩,⟨Z2668,Z6713,Z2668,Z2668⟩⟩,⟨⟨Z505,Z3767,Z7423,Z505⟩,⟨Z1338,Z5251,Z1338,Z1338⟩,⟨Z2094,Z6066,Z2094,Z2094⟩,⟨Z2816,(R Z6901 u16 16),Z2816,Z2816⟩⟩,⟨⟨Z923,Z4783,(R (R Z7587 u64 64) u128 128),Z923⟩,⟨(R (R Z1569 u78 78) u93 93),Z5402,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u45 Z2299 45),(R Z6266 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2978,Z7007,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3237,Z7230,(R Z189 u76 76)⟩,⟨Z1124,(R (R Z4945 u12 12) u76 76),(R (R Z7848 u64 64) u128 128),Z1124⟩,⟨Z1875,(R (R Z5709 u29 29) u93 93),Z1875,Z1875⟩,⟨(R u49 Z2528 49),Z6578,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z360,Z3615,(R Z7346 u16 16),Z360⟩,⟨Z1220,(R (R Z5028 u12 12) u76 76),Z1220,Z1220⟩,⟨Z2035,Z5801,Z2035,Z2035⟩,⟨(R u49 Z2693 49),(R Z6768 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z3831,Z7463,(R u45 (R u14 Z622 14) 45)⟩,⟨(R Z1385 u28 28),Z5295,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2177,(R Z6108 u16 16),Z2177,Z2177⟩,⟨Z2846,(R Z6929 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R (R Z988 u81 81) u87 87),Z4829,(R (R Z7631 u64 64) u128 128),(R (R Z988 u81 81) u87 87)⟩,⟨Z1617,(R (R Z5454 u29 29) u93 93),Z1617,Z1617⟩,⟨(R u109 Z2322 109),Z6306,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2998,(R (R Z7052 u64 64) u128 128),Z2998,Z2998⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u107 Z3028 107),(R Z7057 u16 16),(R u1 Z8 1)⟩,⟨Z995,Z4836,Z7654,Z995⟩,⟨(R Z1623 u87 87),(R (R Z5463 u29 29) u93 93),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2327 109),Z6322,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z194,(R Z3261 u128 128),Z7246,Z194⟩,⟨Z1129,(R (R Z4950 u12 12) u76 76),Z1129,Z1129⟩,⟨Z1881,(R (R Z5714 u29 29) u93 93),Z1881,Z1881⟩,⟨(R u113 Z2549 113),Z6592,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z372,Z3620,(R Z7351 u16 16),Z372⟩,⟨Z1240,(R (R Z5034 u12 12) u76 76),Z1240,Z1240⟩,⟨Z2046,Z5819,Z2046,Z2046⟩,⟨(R u113 Z2718 113),Z6779,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u14 Z679 14),Z3854,Z7474,(R u14 Z679 14)⟩,⟨(R u92 Z1391 92),Z5303,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2201,Z6120,Z2201,Z2201⟩,⟨Z2856,Z6935,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3080,(R (R Z7106 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1025,Z4859,(R (R Z7686 u64 64) u128 128),Z1025⟩,⟨(R u92 Z1663 92),(R (R Z5606 u29 29) u93 93),(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u109 Z2360 109),Z6378,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u14 Z258 14),Z3378,(R (R Z7292 u64 64) u128 128),(R u14 Z258 14)⟩,⟨Z1145,(R (R Z4983 u12 12) u76 76),Z1145,Z1145⟩,⟨(R Z1939 u97 97),(R (R Z5737 u29 29) u93 93),(R Z1939 u97 97),(R Z1939 u97 97)⟩,⟨(R u113 Z2604 113),Z6642,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z392,Z3680,(R Z7381 u16 16),Z392⟩,⟨(R (R Z1276 u17 17) u29 29),(R (R Z5050 u12 12) u76 76),(R (R Z1276 u17 17) u29 29),(R (R Z1276 u17 17) u29 29)⟩,⟨Z2062,Z5976,Z2062,Z2062⟩,⟨Z2764,Z6821,Z2764,Z2764⟩⟩,⟨⟨Z755,Z3880,Z7513,Z755⟩,⟨(R u92 Z1452 92),(R (R Z5352 u29 29) u93 93),(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨(R u107 Z2227 107),(R Z6170 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2885,Z6962,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3153 u93 93),(R (R Z7171 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R (R (R Z1090 u81 81) u87 87) u93 93),Z4882,Z7782,(R (R (R Z1090 u81 81) u87 87) u93 93)⟩,⟨Z1776,Z5631,Z1776,Z1776⟩,⟨(R (R Z2459 u16 16) u64 64),Z6444,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z297 u78 78),Z3464,(R Z7311 u16 16),(R Z297 u78 78)⟩,⟨(R u23 Z1162 23),(R (R Z5000 u12 12) u76 76),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1975,Z5754,Z1975,Z1975⟩,⟨Z2651,(R (R Z6686 u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z437 65),Z3733,Z7406,(R u65 Z437 65)⟩,⟨Z1317,(R (R Z5236 u29 29) u93 93),Z1317,Z1317⟩,⟨Z2083,Z6032,Z2083,Z2083⟩,⟨Z2783,(R (R Z6877 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R Z4744 u12 12) u76 76),Z7567,(R (R Z826 u76 76) u78 78)⟩,⟨(R u14 Z1536 14),Z5378,(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨(R u43 Z2244 43),(R Z6238 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2947,Z6980,Z2947,Z2947⟩⟩⟩,⟨⟨⟨Z164,(R Z3205 u128 128),Z7198,Z164⟩,⟨Z1107,(R (R Z4931 u12 12) u76 76),(R (R Z7822 u64 64) u128 128),Z1107⟩,⟨Z1849,(R (R Z5657 u29 29) u93 93),Z1849,Z1849⟩,⟨(R u113 Z2508 113),Z6486,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3553,(R Z7334 u16 16),(R Z347 u87 87)⟩,⟨(R u23 Z1209 23),(R (R Z5016 u12 12) u76 76),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2006,Z5774,Z2006,Z2006⟩,⟨Z2673,(R (R Z6730 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R Z510 u78 78),Z3800,Z7432,(R Z510 u78 78)⟩,⟨(R u92 Z1346 92),(R (R Z5262 u29 29) u93 93),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2099,Z6078,Z2099,Z2099⟩,⟨Z2830,(R (R Z6916 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R Z933 u81 81),Z4792,Z7603,(R Z933 u81 81)⟩,⟨Z1579,Z5415,Z1579,Z1579⟩,⟨(R u45 Z2310 45),(R Z6280 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2986,(R (R Z7021 u64 64) u128 128),Z2986,Z2986⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u107 Z3037 107),(R Z7065 u16 16),(R u65 Z21 65)⟩,⟨Z1002,Z4841,Z7658,Z1002⟩,⟨(R (R Z1646 u16 16) u28 28),Z5499,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u45 Z2331 45),Z6334,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3321,Z7260,(R u65 Z221 65)⟩,⟨Z1133,(R (R (R (R Z4955 u12 12) u29 29) u76 76) u93 93),Z1133,Z1133⟩,⟨Z1885,(R (R Z5721 u29 29) u93 93),Z1885,Z1885⟩,⟨(R u113 Z2553 113),Z6604,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z380,Z3637,(R Z7364 u16 16),Z380⟩,⟨Z1244,(R (R Z5038 u12 12) u76 76),Z1244,Z1244⟩,⟨Z2050,Z5857,Z2050,Z2050⟩,⟨(R u113 Z2726 113),Z6788,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R u14 Z694 14) u16 16),Z3861,Z7484,(R (R u14 Z694 14) u16 16)⟩,⟨(R u92 Z1395 92),Z5309,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2205,Z6138,Z2205,Z2205⟩,⟨(R Z2864 u64 64),Z6942,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u92 Z3094 92),(R (R Z7117 u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R u92 Z1029 92),Z4864,(R (R Z7704 u64 64) u128 128),(R u92 Z1029 92)⟩,⟨Z1731,Z5614,Z1731,Z1731⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6390,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u14 Z267 14),Z3399,(R Z7296 u16 16),(R u14 Z267 14)⟩,⟨(R u23 Z1150 23),(R (R Z4987 u12 12) u76 76),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1955,(R (R Z5741 u29 29) u93 93),Z1955,Z1955⟩,⟨(R u113 Z2614 113),Z6654,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z396,Z3686,(R Z7386 u16 16),Z396⟩,⟨Z1296,(R (R Z5054 u12 12) u76 76),Z1296,Z1296⟩,⟨Z2066,Z5994,Z2066,Z2066⟩,⟨Z2771,(R (R Z6828 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z767,Z3884,(R (R Z7521 u64 64) u128 128),Z767⟩,⟨(R u92 Z1461 92),(R (R Z5366 u29 29) u93 93),(R u92 Z1461 92),(R u92 Z1461 92)⟩,⟨(R u107 Z2232 107),Z6186,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2890 u128 128),Z6967,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3180 u64 64),(R Z7176 u16 16),(R u65 Z116 65)⟩,⟨Z1095,Z4892,Z7787,Z1095⟩,⟨(R Z1781 u97 97),Z5641,(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R Z2482 u128 128),Z6460,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u23 Z308 23),Z3489,(R Z7320 u16 16),(R u23 Z308 23)⟩,⟨(R u23 Z1166 23),(R (R (R (R Z5004 u12 12) u29 29) u76 76) u93 93),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1983,Z5759,Z1983,Z1983⟩,⟨Z2660,Z6696,Z2660,Z2660⟩⟩,⟨⟨Z455,Z3759,Z7412,Z455⟩,⟨Z1327,Z5244,Z1327,Z1327⟩,⟨Z2087,Z6044,Z2087,Z2087⟩,⟨Z2787,Z6886,Z2787,Z2787⟩⟩,⟨⟨Z894,(R (R Z4749 u12 12) u76 76),Z7573,Z894⟩,⟨(R Z1541 u29 29),Z5382,(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R u43 Z2250 43),(R Z6248 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2962,(R (R Z6991 u64 64) u128 128),Z2962,Z2962⟩⟩⟩,⟨⟨⟨Z173,Z3209,Z7206,Z173⟩,⟨Z1111,(R (R Z4935 u12 12) u76 76),Z7833,Z1111⟩,⟨Z1858,(R (R Z5661 u29 29) u93 93),Z1858,Z1858⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6506,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3569,(R Z7338 u16 16),(R Z351 u87 87)⟩,⟨Z1213,(R (R Z5020 u12 12) u76 76),Z1213,Z1213⟩,⟨Z2021,Z5779,Z2021,Z2021⟩,⟨Z2677,Z6742,Z2677,Z2677⟩⟩,⟨⟨(R u107 Z551 107),Z3816,Z7442,(R u107 Z551 107)⟩,⟨Z1350,(R (R Z5266 u29 29) u93 93),Z1350,Z1350⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6090,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2837 u87 87),(R Z6920 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z960 u17 17),Z4798,(R (R Z7611 u64 64) u128 128),(R Z960 u17 17)⟩,⟨(R u23 Z1589 23),Z5435,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2314 109),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2990,Z7032,Z2990,Z2990⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u107 Z3045 107),Z7073,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u92 Z1017 92),(R (R Z4851 u29 29) u93 93),Z7664,(R u92 Z1017 92)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R Z5598 u29 29) u93 93),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2335 45),Z6342,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3328,(R (R Z7271 u64 64) u128 128),(R u65 Z231 65)⟩,⟨Z1137,(R (R Z4962 u12 12) u76 76),Z1137,Z1137⟩,⟨Z1889,(R (R Z5726 u29 29) u93 93),Z1889,Z1889⟩,⟨(R u113 Z2557 113),Z6620,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z384,Z3653,(R (R (R Z7369 u16 16) u64 64) u128 128),Z384⟩,⟨(R Z1248 u87 87),(R (R Z5042 u12 12) u76 76),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2054,Z5956,Z2054,Z2054⟩,⟨Z2749,Z6798,Z2749,Z2749⟩⟩,⟨⟨Z724,Z3868,Z7492,Z724⟩,⟨Z1412,(R (R Z5316 u29 29) u93 93),Z1412,Z1412⟩,⟨(R u43 Z2214 43),Z6148,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2869,Z6947,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u45 Z3108 45),Z7139,(R u65 Z66 65)⟩,⟨(R u92 Z1033 92),Z4868,(R (R Z7726 u64 64) u128 128),(R u92 Z1033 92)⟩,⟨(R Z1754 u33 33),Z5619,(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6400 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z283,Z3452,(R Z7301 u16 16),Z283⟩,⟨(R u23 Z1154 23),(R (R (R (R Z4991 u12 12) u29 29) u76 76) u93 93),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1964,(R (R Z5746 u29 29) u93 93),Z1964,Z1964⟩,⟨Z2628,Z6664,Z2628,Z2628⟩⟩,⟨⟨Z400,Z3707,(R Z7392 u16 16),Z400⟩,⟨(R (R Z1305 u81 81) u93 93),Z5198,(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2072,Z6010,Z2072,Z2072⟩,⟨Z2775,Z6854,Z2775,Z2775⟩⟩,⟨⟨Z775,(R (R Z4735 u12 12) u76 76),(R (R Z7538 u64 64) u128 128),Z775⟩,⟨(R u92 (R Z1465 u76 76) 92),(R (R Z5370 u29 29) u93 93),(R u92 (R Z1465 u76 76) 92),(R u92 (R Z1465 u76 76) 92)⟩,⟨(R u107 Z2236 107),Z6214,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2916,Z6971,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3184 u64 64),(R Z7181 u16 16),(R u65 Z126 65)⟩,⟨Z1099,(R (R Z4922 u12 12) u76 76),Z7791,Z1099⟩,⟨(R u107 Z1815 107),Z5648,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2486 u128 128),Z6468,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R u23 Z317 23),Z3498,(R Z7325 u16 16),(R u23 Z317 23)⟩,⟨Z1201,(R (R (R (R Z5008 u12 12) u29 29) u76 76) u93 93),Z1201,Z1201⟩,⟨Z1988,Z5764,Z1988,Z1988⟩,⟨Z2664,(R (R Z6706 u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨(R u14 Z478 14),Z3763,Z7419,(R u14 Z478 14)⟩,⟨(R u92 Z1335 92),Z5248,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2091,Z6054,Z2091,Z2091⟩,⟨(R u23 Z2805 23),Z6895,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R Z908 u17 17),Z4774,Z7579,(R Z908 u17 17)⟩,⟨Z1563,Z5395,Z1563,Z1563⟩,⟨(R u107 Z2273 107),(R Z6260 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2973,Z7004,Z2973,Z2973⟩⟩⟩,⟨⟨⟨Z180,(R Z3234 u64 64),Z7223,Z180⟩,⟨Z1115,(R (R Z4942 u12 12) u76 76),(R (R Z7841 u64 64) u128 128),Z1115⟩,⟨Z1866,Z5701,Z1866,Z1866⟩,⟨(R u49 Z2525 49),Z6570,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z356,Z3604,(R (R (R Z7342 u16 16) u64 64) u128 128),Z356⟩,⟨Z1217,(R (R Z5025 u12 12) u76 76),Z1217,Z1217⟩,⟨Z2029,Z5792,Z2029,Z2029⟩,⟨Z2681,(R Z6765 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u107 Z558 107),Z3827,Z7457,(R u107 Z558 107)⟩,⟨Z1360,Z5275,Z1360,Z1360⟩,⟨Z2155,(R (R Z6100 u64 64) u128 128),Z2155,Z2155⟩,⟨Z2841,(R Z6926 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R (R Z984 u81 81) u87 87),Z4826,(R (R Z7626 u64 64) u128 128),(R (R Z984 u81 81) u87 87)⟩,⟨Z1604,Z5440,Z1604,Z1604⟩,⟨(R u109 Z2319 109),Z6300,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2995,Z7041,Z2995,Z2995⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z3075 u28 28) u64 64),Z7086,(R u1 Z38 1)⟩,⟨Z1021,(R (R Z4855 u29 29) u93 93),Z7678,Z1021⟩,⟨(R u92 Z1656 92),(R (R Z5602 u29 29) u93 93),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6356,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3357,(R (R Z7286 u64 64) u128 128),(R u65 Z239 65)⟩,⟨Z1141,(R (R Z4979 u12 12) u76 76),Z1141,Z1141⟩,⟨(R u109 Z1924 109),(R (R Z5730 u29 29) u93 93),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2579 49),Z6632,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z388,Z3672,(R (R (R Z7376 u16 16) u64 64) u128 128),Z388⟩,⟨(R Z1252 u87 87),(R (R Z5046 u12 12) u76 76),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2058,(R Z5966 u16 16),Z2058,Z2058⟩,⟨Z2757,Z6810,Z2757,Z2757⟩⟩,⟨⟨(R Z749 u16 16),Z3876,Z7503,(R Z749 u16 16)⟩,⟨(R u92 Z1444 92),Z5346,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u43 Z2223 43),Z6160,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2876,Z6955,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u109 Z3137 109),(R (R Z7144 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1042,Z4876,Z7772,Z1042⟩,⟨Z1770,Z5623,Z1770,Z1770⟩,⟨Z2435,Z6424,Z2435,Z2435⟩⟩,⟨⟨Z292,Z3458,(R (R (R Z7306 u16 16) u64 64) u128 128),Z292⟩,⟨(R u23 Z1158 23),(R (R Z4996 u12 12) u76 76),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1968,(R (R Z5750 u29 29) u93 93),Z1968,Z1968⟩,⟨Z2646,Z6676,Z2646,Z2646⟩⟩,⟨⟨Z404,Z3713,(R (R (R Z7397 u16 16) u64 64) u128 128),Z404⟩,⟨Z1313,Z5207,Z1313,Z1313⟩,⟨Z2079,Z6018,Z2079,Z2079⟩,⟨Z2779,Z6863,Z2779,Z2779⟩⟩,⟨⟨Z813,(R (R (R (R Z4740 u12 12) u29 29) u76 76) u93 93),Z7552,Z813⟩,⟨Z1532,Z5374,Z1532,Z1532⟩,⟨(R u107 Z2240 107),Z6226,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2934 113),Z6976,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z139,Z3201,Z7189,Z139⟩,⟨Z1103,(R (R Z4927 u12 12) u76 76),(R (R Z7796 u64 64) u128 128),Z1103⟩,⟨(R u107 Z1828 107),(R (R Z5653 u29 29) u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2499 49),Z6476,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z331,Z3546,(R Z7329 u16 16),Z331⟩,⟨(R u23 Z1205 23),(R (R Z5012 u12 12) u76 76),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z1992,Z5769,Z1992,Z1992⟩,⟨Z2669,(R Z6715 u16 16),Z2669,Z2669⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3773,Z7425,(R (R Z506 u76 76) u78 78)⟩,⟨Z1340,Z5253,Z1340,Z1340⟩,⟨Z2095,Z6068,Z2095,Z2095⟩,⟨Z2818,Z6904,Z2818,Z2818⟩⟩,⟨⟨Z927,(R (R Z4788 u29 29) u93 93),Z7597,Z927⟩,⟨(R (R Z1570 u78 78) u93 93),Z5404,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u45 Z2300 45),(R Z6270 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2979,(R (R Z7008 u64 64) u128 128),Z2979,Z2979⟩⟩⟩,⟨⟨⟨Z190,Z3252,Z7234,Z190⟩,⟨Z1125,(R (R Z4946 u12 12) u76 76),(R (R Z7850 u64 64) u128 128),Z1125⟩,⟨Z1876,(R (R Z5710 u29 29) u93 93),Z1876,Z1876⟩,⟨(R u49 Z2529 49),Z6582,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z363,Z3616,(R Z7347 u16 16),Z363⟩,⟨Z1221,(R (R Z5029 u12 12) u76 76),Z1221,Z1221⟩,⟨Z2038,Z5804,Z2038,Z2038⟩,⟨(R u113 Z2708 113),(R Z6773 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u109 Z657 109),Z3832,Z7464,(R u109 Z657 109)⟩,⟨(R u92 Z1387 92),Z5296,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2178,Z6110,Z2178,Z2178⟩,⟨Z2847,(R Z6930 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z989,Z4830,(R (R Z7632 u64 64) u128 128),Z989⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z5455 u29 29) u93 93),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u109 Z2323 109),Z6314,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2999,(R Z7053 u16 16),Z2999,Z2999⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u107 Z3031 107),(R Z7060 u16 16),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z996,Z4837,Z7655,Z996⟩,⟨(R (R Z1624 u87 87) u93 93),Z5473,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u109 Z2328 109),Z6326,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3262 u128 128),(R (R Z7247 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1130,(R (R Z4951 u12 12) u76 76),Z1130,Z1130⟩,⟨Z1882,(R (R Z5715 u29 29) u93 93),Z1882,Z1882⟩,⟨(R u113 Z2550 113),Z6594,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3632,(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z374 u16 16)⟩,⟨Z1241,(R (R Z5035 u12 12) u76 76),Z1241,Z1241⟩,⟨Z2047,Z5830,Z2047,Z2047⟩,⟨(R u113 Z2719 113),Z6780,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 Z688 14),Z3858,(R (R Z7478 u64 64) u128 128),(R u14 Z688 14)⟩,⟨(R u92 Z1392 92),Z5305,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2202,Z6122,Z2202,Z2202⟩,⟨Z2859,Z6937,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u92 Z3082 92),Z7109,(R u1 Z43 1)⟩,⟨(R u92 Z1026 92),Z4860,(R (R Z7687 u64 64) u128 128),(R u92 Z1026 92)⟩,⟨Z1665,(R (R Z5607 u29 29) u93 93),Z1665,Z1665⟩,⟨(R u109 Z2361 109),Z6382,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u14 Z261 14),Z3380,(R Z7293 u16 16),(R u14 Z261 14)⟩,⟨Z1146,(R (R Z4984 u12 12) u76 76),Z1146,Z1146⟩,⟨Z1943,(R (R Z5738 u29 29) u93 93),Z1943,Z1943⟩,⟨(R u113 Z2605 113),Z6644,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z393,Z3682,(R (R (R Z7382 u16 16) u64 64) u128 128),Z393⟩,⟨(R Z1278 u17 17),(R (R Z5051 u12 12) u76 76),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2063,Z5980,Z2063,Z2063⟩,⟨Z2768,Z6824,Z2768,Z2768⟩⟩,⟨⟨Z756,Z3881,Z7514,Z756⟩,⟨(R u92 Z1454 92),(R (R Z5363 u29 29) u93 93),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u107 Z2228 107),Z6174,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2887 u128 128),Z6963,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3158,(R Z7173 u16 16),(R u1 Z91 1)⟩,⟨(R (R Z1091 u81 81) u87 87),Z4885,Z7783,(R (R Z1091 u81 81) u87 87)⟩,⟨(R Z1778 u97 97),Z5633,(R Z1778 u97 97),(R Z1778 u97 97)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6446 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z298 u78 78),Z3465,(R Z7314 u16 16),(R Z298 u78 78)⟩,⟨(R u23 Z1163 23),(R (R Z5001 u12 12) u76 76),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1979,Z5756,Z1979,Z1979⟩,⟨Z2653,Z6690,Z2653,Z2653⟩⟩,⟨⟨(R u65 Z440 65),Z3735,Z7407,(R u65 Z440 65)⟩,⟨Z1324,Z5240,Z1324,Z1324⟩,⟨Z2084,Z6034,Z2084,Z2084⟩,⟨Z2784,(R (R Z6880 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R Z827 u78 78),(R (R Z4746 u12 12) u76 76),Z7569,(R Z827 u78 78)⟩,⟨Z1537,Z5379,Z1537,Z1537⟩,⟨(R u43 Z2245 43),(R Z6240 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2958,(R (R Z6981 u64 64) u128 128),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z3206 u128 128),Z7200,(R Z165 u12 12)⟩,⟨Z1108,(R (R Z4932 u12 12) u76 76),(R (R Z7826 u64 64) u128 128),Z1108⟩,⟨Z1850,(R (R Z5658 u29 29) u93 93),Z1850,Z1850⟩,⟨(R u113 Z2511 113),(R (R Z6490 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z348,Z3557,(R Z7335 u16 16),Z348⟩,⟨(R u23 Z1210 23),(R (R Z5017 u12 12) u76 76),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2017,Z5775,Z2017,Z2017⟩,⟨Z2674,(R Z6732 u16 16),Z2674,Z2674⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3810,(R (R Z7433 u64 64) u128 128),(R (R Z511 u76 76) u78 78)⟩,⟨(R u92 Z1347 92),(R (R Z5263 u29 29) u93 93),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2100,Z6082,Z2100,Z2100⟩,⟨Z2834,(R Z6917 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R Z934 u81 81),Z4794,(R (R Z7604 u64 64) u128 128),(R Z934 u81 81)⟩,⟨(R u23 Z1580 23),Z5417,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2311 45),(R Z6284 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2987,(R (R Z7026 u64 64) u128 128),Z2987,Z2987⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u107 Z3041 107),(R Z7066 u16 16),(R u65 Z24 65)⟩,⟨Z1005,Z4842,(R (R Z7659 u64 64) u128 128),Z1005⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R Z5587 u29 29) u93 93),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2332 45),Z6336,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3325,Z7261,(R u65 Z225 65)⟩,⟨Z1134,(R (R Z4958 u12 12) u76 76),Z1134,Z1134⟩,⟨Z1886,(R (R Z5722 u29 29) u93 93),Z1886,Z1886⟩,⟨(R u113 Z2554 113),Z6608,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z381,Z3639,(R Z7366 u16 16),Z381⟩,⟨Z1245,(R (R Z5039 u12 12) u76 76),Z1245,Z1245⟩,⟨Z2051,Z5858,Z2051,Z2051⟩,⟨Z2731,Z6789,Z2731,Z2731⟩⟩,⟨⟨(R (R u14 Z695 14) u16 16),Z3863,(R (R Z7485 u64 64) u128 128),(R (R u14 Z695 14) u16 16)⟩,⟨Z1397,Z5310,Z1397,Z1397⟩,⟨Z2206,Z6140,Z2206,Z2206⟩,⟨(R Z2865 u64 64),Z6944,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u92 Z3098 92),(R (R Z7127 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R u92 Z1030 92),Z4865,Z7706,(R u92 Z1030 92)⟩,⟨Z1742,Z5615,Z1742,Z1742⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6392,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z270,Z3412,(R Z7298 u16 16),Z270⟩,⟨(R u23 Z1151 23),(R (R Z4988 u12 12) u76 76),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1956,(R (R Z5742 u29 29) u93 93),Z1956,Z1956⟩,⟨(R u113 Z2616 113),Z6656,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z397,Z3688,(R (R (R Z7387 u16 16) u64 64) u128 128),Z397⟩,⟨(R (R Z1301 u81 81) u93 93),(R (R Z5055 u12 12) u76 76),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2067,Z5998,Z2067,Z2067⟩,⟨Z2772,Z6850,Z2772,Z2772⟩⟩,⟨⟨Z772,Z3885,Z7531,Z772⟩,⟨(R u92 (R Z1462 u76 76) 92),(R (R Z5367 u29 29) u93 93),(R u92 (R Z1462 u76 76) 92),(R u92 (R Z1462 u76 76) 92)⟩,⟨(R u107 Z2233 107),Z6190,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2891 u128 128),Z6968,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3181 u64 64),(R Z7177 u16 16),(R u65 Z117 65)⟩,⟨Z1096,Z4899,Z7788,Z1096⟩,⟨(R Z1782 u97 97),Z5642,(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨Z2483,Z6462,Z2483,Z2483⟩⟩,⟨⟨Z309,Z3491,(R Z7321 u16 16),Z309⟩,⟨(R u23 Z1167 23),(R (R (R (R Z5005 u12 12) u29 29) u76 76) u93 93),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1985,Z5760,Z1985,Z1985⟩,⟨Z2661,(R (R Z6698 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨Z459,Z3760,Z7414,Z459⟩,⟨(R Z1330 u28 28),Z5245,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2088,Z6046,Z2088,Z2088⟩,⟨Z2795,Z6889,Z2795,Z2795⟩⟩,⟨⟨(R Z904 u17 17),(R (R Z4750 u12 12) u76 76),Z7574,(R Z904 u17 17)⟩,⟨Z1556,Z5388,Z1556,Z1556⟩,⟨(R u107 Z2269 107),(R Z6250 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2965,Z7001,Z2965,Z2965⟩⟩⟩,⟨⟨⟨Z174,(R Z3210 u128 128),(R (R Z7214 u64 64) u128 128),Z174⟩,⟨Z1112,(R (R Z4936 u12 12) u76 76),(R (R Z7836 u64 64) u128 128),Z1112⟩,⟨Z1859,(R (R Z5662 u29 29) u93 93),Z1859,Z1859⟩,⟨Z2522,Z6514,Z2522,Z2522⟩⟩,⟨⟨(R Z352 u87 87),Z3570,(R Z7339 u16 16),(R Z352 u87 87)⟩,⟨Z1214,(R (R Z5021 u12 12) u76 76),Z1214,Z1214⟩,⟨Z2022,Z5784,Z2022,Z2022⟩,⟨Z2678,Z6755,Z2678,Z2678⟩⟩,⟨⟨(R u107 Z554 107),Z3817,(R (R Z7443 u64 64) u128 128),(R u107 Z554 107)⟩,⟨Z1351,(R (R Z5267 u29 29) u93 93),Z1351,Z1351⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6092,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2838 u87 87),(R Z6923 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z970,Z4800,Z7614,Z970⟩,⟨(R u23 Z1590 23),Z5436,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2315 109),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2991,(R (R Z7033 u64 64) u128 128),Z2991,Z2991⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3052,Z7074,Z35⟩,⟨Z1018,(R (R Z4852 u29 29) u93 93),(R (R Z7666 u64 64) u128 128),Z1018⟩,⟨(R u92 Z1652 92),(R (R Z5599 u29 29) u93 93),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6346 u64 64) u128 128),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3337,Z7272,(R u65 Z232 65)⟩,⟨Z1138,(R (R Z4963 u12 12) u76 76),Z1138,Z1138⟩,⟨Z1890,(R (R Z5727 u29 29) u93 93),Z1890,Z1890⟩,⟨(R u113 Z2558 113),(R (R Z6626 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z385,Z3654,(R Z7373 u16 16),Z385⟩,⟨(R Z1249 u87 87),(R (R Z5043 u12 12) u76 76),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2055,Z5958,Z2055,Z2055⟩,⟨Z2750,Z6801,Z2750,Z2750⟩⟩,⟨⟨(R Z746 u16 16),Z3873,Z7496,(R Z746 u16 16)⟩,⟨(R u92 Z1440 92),(R (R Z5341 u29 29) u93 93),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u43 Z2217 43),Z6152,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2870,Z6948,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u45 Z3117 45),Z7140,(R u65 Z67 65)⟩,⟨Z1034,Z4869,(R (R Z7729 u64 64) u128 128),Z1034⟩,⟨(R Z1755 u33 33),Z5620,(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6404,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z285,Z3454,(R Z7303 u16 16),Z285⟩,⟨(R u23 Z1155 23),(R (R Z4993 u12 12) u76 76),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1965,(R (R Z5747 u29 29) u93 93),Z1965,Z1965⟩,⟨Z2633,Z6666,Z2633,Z2633⟩⟩,⟨⟨Z401,Z3708,(R Z7393 u16 16),Z401⟩,⟨(R (R Z1306 u81 81) u93 93),Z5201,(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2076,Z6012,Z2076,Z2076⟩,⟨Z2776,(R (R Z6855 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨Z776,(R (R Z4736 u12 12) u76 76),Z7544,Z776⟩,⟨Z1519,(R (R Z5371 u29 29) u93 93),Z1519,Z1519⟩,⟨(R u107 Z2237 107),Z6218,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2921 113),Z6973,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3189,(R Z7183 u16 16),(R u65 Z127 65)⟩,⟨Z1100,(R (R Z4924 u12 12) u76 76),Z7792,Z1100⟩,⟨(R u107 Z1818 107),Z5649,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2490 49),Z6470,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u23 Z320 23),Z3517,(R Z7326 u16 16),(R u23 Z320 23)⟩,⟨(R u23 Z1202 23),(R (R (R (R Z5009 u12 12) u29 29) u76 76) u93 93),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z1989,Z5765,Z1989,Z1989⟩,⟨Z2665,(R (R Z6708 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R Z483 u12 12),Z3764,Z7421,(R Z483 u12 12)⟩,⟨(R u92 Z1336 92),Z5249,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2092,Z6056,Z2092,Z2092⟩,⟨(R u23 Z2807 23),Z6897,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z920,Z4781,Z7582,Z920⟩,⟨(R (R Z1566 u78 78) u93 93),Z5396,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u107 Z2274 107),(R Z6262 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2975,Z7005,Z2975,Z2975⟩⟩⟩,⟨⟨⟨Z186,(R Z3235 u64 64),(R (R Z7226 u64 64) u128 128),Z186⟩,⟨Z1122,(R (R Z4943 u12 12) u76 76),(R (R Z7842 u64 64) u128 128),Z1122⟩,⟨Z1869,Z5707,Z1869,Z1869⟩,⟨(R u49 Z2526 49),Z6572,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z357,Z3613,(R Z7344 u16 16),Z357⟩,⟨Z1218,(R (R Z5026 u12 12) u76 76),Z1218,Z1218⟩,⟨Z2032,Z5793,Z2032,Z2032⟩,⟨(R u49 Z2682 49),(R Z6766 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z559 u76 76),Z3829,Z7459,(R Z559 u76 76)⟩,⟨Z1371,Z5291,Z1371,Z1371⟩,⟨Z2175,Z6102,Z2175,Z2175⟩,⟨Z2843,(R Z6927 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z4827 u29 29) u93 93),Z7628,(R (R Z985 u81 81) u87 87)⟩,⟨Z1605,Z5441,Z1605,Z1605⟩,⟨(R u109 Z2320 109),Z6302,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2996,Z7044,Z2996,Z2996⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3076 u28 28),(R (R Z7094 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1022,(R (R Z4856 u29 29) u93 93),(R (R Z7681 u64 64) u128 128),Z1022⟩,⟨(R u92 Z1657 92),(R (R Z5603 u29 29) u93 93),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u109 Z2356 109),Z6366,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z244,Z3359,Z7288,Z244⟩,⟨Z1142,(R (R (R (R Z4980 u12 12) u29 29) u76 76) u93 93),Z1142,Z1142⟩,⟨(R u109 Z1925 109),(R (R Z5731 u29 29) u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2588 49),Z6636,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z389,Z3675,(R Z7377 u16 16),Z389⟩,⟨Z1253,(R (R Z5047 u12 12) u76 76),Z1253,Z1253⟩,⟨Z2059,Z5970,Z2059,Z2059⟩,⟨Z2759,Z6813,Z2759,Z2759⟩⟩,⟨⟨Z750,Z3877,Z7504,Z750⟩,⟨(R u92 Z1446 92),Z5348,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u43 Z2224 43),Z6162,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2878,(R (R Z6958 u64 64) u128 128),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u109 Z3139 109),(R (R Z7157 u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R (R Z1067 u17 17) u29 29),Z4879,(R (R Z7775 u64 64) u128 128),(R (R Z1067 u17 17) u29 29)⟩,⟨Z1771,Z5625,Z1771,Z1771⟩,⟨(R Z2456 u64 64),Z6428,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z294 u78 78),Z3460,(R Z7307 u16 16),(R Z294 u78 78)⟩,⟨(R u23 Z1159 23),(R (R Z4997 u12 12) u76 76),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1969,(R (R Z5751 u29 29) u93 93),Z1969,Z1969⟩,⟨Z2647,Z6678,Z2647,Z2647⟩⟩,⟨⟨Z405,Z3715,Z7399,Z405⟩,⟨Z1314,(R (R Z5211 u29 29) u93 93),Z1314,Z1314⟩,⟨Z2080,Z6020,Z2080,Z2080⟩,⟨Z2780,Z6869,Z2780,Z2780⟩⟩,⟨⟨Z823,(R (R Z4741 u12 12) u76 76),(R (R Z7556 u64 64) u128 128),Z823⟩,⟨(R u14 Z1533 14),Z5375,(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R u107 Z2241 107),(R (R Z6230 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2937 113),Z6977,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨Z141,Z3202,Z7190,Z141⟩,⟨Z1104,(R (R Z4928 u12 12) u76 76),(R (R Z7811 u64 64) u128 128),Z1104⟩,⟨(R Z1833 u97 97),(R (R Z5654 u29 29) u93 93),(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6478,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z333,Z3547,(R Z7330 u16 16),Z333⟩,⟨(R u23 Z1206 23),(R (R Z5013 u12 12) u76 76),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1993,Z5770,Z1993,Z1993⟩,⟨Z2670,Z6719,Z2670,Z2670⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3793,Z7426,(R (R Z507 u76 76) u78 78)⟩,⟨Z1342,Z5256,Z1342,Z1342⟩,⟨Z2096,Z6070,Z2096,Z2096⟩,⟨Z2819,Z6905,Z2819,Z2819⟩⟩,⟨⟨(R Z930 u81 81),Z4789,Z7598,(R Z930 u81 81)⟩,⟨Z1572,Z5412,Z1572,Z1572⟩,⟨(R u45 Z2301 45),(R Z6272 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2983,Z7012,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3255,(R (R Z7237 u64 64) u128 128),(R Z191 u76 76)⟩,⟨Z1126,(R (R Z4947 u12 12) u76 76),(R (R Z7851 u64 64) u128 128),Z1126⟩,⟨Z1877,(R (R Z5711 u29 29) u93 93),Z1877,Z1877⟩,⟨(R u49 Z2530 49),Z6586,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z365,Z3617,(R Z7348 u16 16),Z365⟩,⟨Z1227,(R (R Z5031 u12 12) u76 76),Z1227,Z1227⟩,⟨Z2041,Z5812,Z2041,Z2041⟩,⟨(R u113 Z2712 113),(R Z6776 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u109 Z659 109),Z3835,Z7465,(R u109 Z659 109)⟩,⟨(R u92 Z1388 92),Z5300,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2180,Z6112,Z2180,Z2180⟩,⟨Z2850,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z990,Z4831,Z7639,Z990⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5456 u29 29) u93 93),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u109 Z2324 109),Z6316,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3005 43),(R Z7054 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u107 Z3033 107),(R Z7062 u16 16),(R u65 Z19 65)⟩,⟨Z999,(R (R Z4838 u29 29) u93 93),Z7656,Z999⟩,⟨Z1625,Z5482,Z1625,Z1625⟩,⟨Z2329,Z6330,Z2329,Z2329⟩⟩,⟨⟨(R u1 Z200 1),Z3263,Z7257,(R u1 Z200 1)⟩,⟨Z1131,(R (R Z4953 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1883,(R (R Z5716 u29 29) u93 93),Z1883,Z1883⟩,⟨(R u113 Z2551 113),(R (R Z6598 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3633,(R Z7362 u16 16),(R Z377 u16 16)⟩,⟨Z1242,(R (R Z5036 u12 12) u76 76),Z1242,Z1242⟩,⟨Z2048,Z5835,Z2048,Z2048⟩,⟨(R u113 Z2720 113),Z6781,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R u14 Z692 14) u16 16),Z3859,Z7479,(R (R u14 Z692 14) u16 16)⟩,⟨(R u92 Z1393 92),Z5306,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2203,Z6124,Z2203,Z2203⟩,⟨(R Z2862 u64 64),Z6938,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u92 Z3087 92),Z7110,(R u1 Z44 1)⟩,⟨Z1027,Z4861,Z7697,Z1027⟩,⟨(R u92 Z1668 92),Z5611,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u109 Z2363 109),Z6386,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u14 Z262 14),Z3392,(R Z7294 u16 16),(R u14 Z262 14)⟩,⟨Z1147,(R (R Z4985 u12 12) u76 76),Z1147,Z1147⟩,⟨Z1949,(R (R Z5739 u29 29) u93 93),Z1949,Z1949⟩,⟨(R u113 Z2612 113),Z6646,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z394,Z3683,(R Z7383 u16 16),Z394⟩,⟨(R (R Z1279 u17 17) u29 29),(R (R Z5052 u12 12) u76 76),(R (R Z1279 u17 17) u29 29),(R (R Z1279 u17 17) u29 29)⟩,⟨Z2064,Z5982,Z2064,Z2064⟩,⟨Z2769,Z6825,Z2769,Z2769⟩⟩,⟨⟨Z758,Z3882,Z7516,Z758⟩,⟨(R u92 Z1457 92),(R (R Z5364 u29 29) u93 93),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u107 Z2229 107),Z6178,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2888 u128 128),Z6964,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3176,(R Z7174 u16 16),(R u1 Z104 1)⟩,⟨(R (R Z1093 u81 81) u93 93),Z4887,Z7784,(R (R Z1093 u81 81) u93 93)⟩,⟨(R Z1779 u97 97),Z5636,(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨Z2476,(R (R Z6448 u64 64) u128 128),Z2476,Z2476⟩⟩,⟨⟨(R Z299 u78 78),Z3467,(R Z7317 u16 16),(R Z299 u78 78)⟩,⟨(R u23 Z1164 23),(R (R (R (R Z5002 u12 12) u29 29) u76 76) u93 93),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1981,Z5757,Z1981,Z1981⟩,⟨Z2654,Z6692,Z2654,Z2654⟩⟩,⟨⟨(R u65 Z446 65),Z3756,(R (R Z7410 u64 64) u128 128),(R u65 Z446 65)⟩,⟨Z1325,Z5241,Z1325,Z1325⟩,⟨Z2085,(R Z6038 u16 16),Z2085,Z2085⟩,⟨Z2785,(R (R Z6883 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R Z4747 u12 12) u76 76),Z7570,(R (R Z829 u76 76) u78 78)⟩,⟨(R u14 Z1538 14),Z5380,(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u43 Z2247 43),(R Z6244 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2959,Z6983,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z3207 u128 128),(R (R Z7201 u64 64) u128 128),(R Z166 u12 12)⟩,⟨Z1109,(R (R Z4933 u12 12) u76 76),(R (R Z7829 u64 64) u128 128),Z1109⟩,⟨Z1853,(R (R Z5659 u29 29) u93 93),Z1853,Z1853⟩,⟨(R u113 Z2512 113),(R (R Z6492 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3560,(R Z7336 u16 16),(R Z349 u87 87)⟩,⟨(R u23 Z1211 23),(R (R Z5018 u12 12) u76 76),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z2018,Z5776,Z2018,Z2018⟩,⟨Z2675,Z6736,Z2675,Z2675⟩⟩,⟨⟨(R u43 Z525 43),Z3811,Z7435,(R u43 Z525 43)⟩,⟨(R u92 Z1348 92),(R (R Z5264 u29 29) u93 93),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2101,Z6086,Z2101,Z2101⟩,⟨(R Z2835 u87 87),(R Z6918 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z936,Z4795,Z7607,Z936⟩,⟨(R u23 Z1581 23),(R (R Z5432 u29 29) u93 93),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 Z2312 45),(R Z6286 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2988,(R (R Z7030 u64 64) u128 128),Z2988,Z2988⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u107 Z3042 107),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1008,(R (R Z4849 u29 29) u93 93),Z7662,Z1008⟩,⟨(R (R Z1649 u16 16) u64 64),Z5596,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6338,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3326,Z7263,(R u65 Z226 65)⟩,⟨Z1135,(R (R Z4959 u12 12) u76 76),Z1135,Z1135⟩,⟨Z1887,(R (R Z5723 u29 29) u93 93),Z1887,Z1887⟩,⟨(R u113 Z2555 113),Z6612,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z382,Z3641,(R Z7367 u16 16),Z382⟩,⟨Z1246,(R (R Z5040 u12 12) u76 76),Z1246,Z1246⟩,⟨Z2052,Z5869,Z2052,Z2052⟩,⟨Z2734,Z6793,Z2734,Z2734⟩⟩,⟨⟨(R u14 Z696 14),Z3864,(R (R Z7487 u64 64) u128 128),(R u14 Z696 14)⟩,⟨Z1403,Z5311,Z1403,Z1403⟩,⟨(R u43 Z2212 43),Z6142,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2866 u64 64),(R (R Z6945 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3099 u128 128),Z7137,(R u65 Z64 65)⟩,⟨Z1031,Z4866,Z7708,Z1031⟩,⟨Z1746,Z5617,Z1746,Z1746⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6394,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z276,Z3418,(R Z7299 u16 16),Z276⟩,⟨(R u23 Z1152 23),(R (R Z4989 u12 12) u76 76),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1959,(R (R Z5743 u29 29) u93 93),Z1959,Z1959⟩,⟨(R u113 Z2617 113),Z6658,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z398,Z3691,(R Z7389 u16 16),Z398⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R Z5056 u12 12) u76 76),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2068,Z6000,Z2068,Z2068⟩,⟨Z2773,Z6851,Z2773,Z2773⟩⟩,⟨⟨Z773,Z3886,Z7534,Z773⟩,⟨(R u92 (R Z1463 u76 76) 92),(R (R Z5368 u29 29) u93 93),(R u92 (R Z1463 u76 76) 92),(R u92 (R Z1463 u76 76) 92)⟩,⟨(R u107 Z2234 107),Z6198,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2892 u128 128),Z6969,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3182 u64 64),(R Z7179 u16 16),(R u65 Z118 65)⟩,⟨Z1097,Z4901,Z7789,Z1097⟩,⟨Z1784,Z5646,Z1784,Z1784⟩,⟨(R Z2484 u128 128),Z6464,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u23 Z310 23),Z3495,(R Z7323 u16 16),(R u23 Z310 23)⟩,⟨(R u23 Z1168 23),(R (R (R (R Z5006 u12 12) u29 29) u76 76) u93 93),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1986,Z5761,Z1986,Z1986⟩,⟨Z2662,(R (R Z6700 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u14 Z466 14),Z3761,Z7415,(R u14 Z466 14)⟩,⟨(R Z1333 u28 28),Z5246,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2089,Z6048,Z2089,Z2089⟩,⟨(R u23 Z2796 23),Z6892,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R Z905 u17 17),Z4768,Z7576,(R Z905 u17 17)⟩,⟨Z1558,Z5392,Z1558,Z1558⟩,⟨(R u107 Z2270 107),(R Z6252 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2970,Z7002,Z2970,Z2970⟩⟩⟩,⟨⟨⟨Z177,Z3211,Z7215,Z177⟩,⟨Z1113,(R (R Z4939 u12 12) u76 76),Z7837,Z1113⟩,⟨Z1862,Z5682,Z1862,Z1862⟩,⟨(R u49 Z2523 49),Z6518,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z353,Z3575,(R Z7340 u16 16),Z353⟩,⟨Z1215,(R (R Z5022 u12 12) u76 76),Z1215,Z1215⟩,⟨Z2025,Z5786,Z2025,Z2025⟩,⟨Z2679,Z6759,Z2679,Z2679⟩⟩,⟨⟨(R u107 Z556 107),Z3823,Z7453,(R u107 Z556 107)⟩,⟨Z1353,Z5268,Z1353,Z1353⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6094,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2839 u87 87),(R Z6924 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z971,(R (R Z4802 u29 29) u93 93),(R (R Z7617 u64 64) u128 128),Z971⟩,⟨Z1591,Z5437,Z1591,Z1591⟩,⟨(R u109 Z2316 109),Z6294,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2993,(R (R Z7035 u64 64) u128 128),Z2993,Z2993⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3073 u64 64),Z7078,(R u1 Z36 1)⟩,⟨Z1019,(R (R Z4853 u29 29) u93 93),Z7669,Z1019⟩,⟨Z1653,(R (R Z5600 u29 29) u93 93),Z1653,Z1653⟩,⟨(R u45 Z2337 45),(R (R Z6348 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3352,(R (R Z7277 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1139,(R (R Z4964 u12 12) u76 76),Z1139,Z1139⟩,⟨(R u45 Z1892 45),(R (R Z5728 u29 29) u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2575,(R (R Z6628 u64 64) u128 128),Z2575,Z2575⟩⟩,⟨⟨Z386,Z3656,(R Z7374 u16 16),Z386⟩,⟨(R Z1250 u87 87),(R (R Z5044 u12 12) u76 76),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2056,Z5960,Z2056,Z2056⟩,⟨Z2754,Z6806,Z2754,Z2754⟩⟩,⟨⟨(R Z747 u16 16),Z3874,Z7497,(R Z747 u16 16)⟩,⟨(R u92 Z1441 92),Z5343,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u43 Z2221 43),Z6154,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2872,Z6950,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u45 Z3119 45),Z7141,(R u65 Z68 65)⟩,⟨(R u92 Z1035 92),Z4872,(R (R Z7732 u64 64) u128 128),(R u92 Z1035 92)⟩,⟨(R Z1756 u33 33),Z5621,(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6416,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z286,Z3455,(R Z7304 u16 16),Z286⟩,⟨(R u23 Z1156 23),(R (R Z4994 u12 12) u76 76),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1966,(R (R Z5748 u29 29) u93 93),Z1966,Z1966⟩,⟨Z2639,(R (R Z6670 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨Z402,Z3710,(R (R (R Z7394 u16 16) u64 64) u128 128),Z402⟩,⟨Z1307,Z5204,Z1307,Z1307⟩,⟨Z2077,Z6014,Z2077,Z2077⟩,⟨Z2777,Z6860,Z2777,Z2777⟩⟩,⟨⟨Z811,(R (R Z4738 u12 12) u76 76),(R (R Z7545 u64 64) u128 128),Z811⟩,⟨Z1530,(R (R Z5372 u29 29) u93 93),Z1530,Z1530⟩,⟨(R u107 Z2238 107),Z6220,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2924 113),Z6974,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3191,(R Z7186 u16 16),(R u65 Z128 65)⟩,⟨Z1101,(R (R Z4925 u12 12) u76 76),(R (R Z7793 u64 64) u128 128),Z1101⟩,⟨(R u107 Z1819 107),Z5650,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2491 49),Z6472,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z328,Z3521,(R Z7327 u16 16),Z328⟩,⟨(R u23 Z1203 23),(R (R (R (R Z5010 u12 12) u29 29) u76 76) u93 93),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1990,Z5766,Z1990,Z1990⟩,⟨Z2667,(R (R Z6710 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨Z495,Z3765,(R (R Z7422 u64 64) u128 128),Z495⟩,⟨(R u92 Z1337 92),Z5250,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2093,Z6058,Z2093,Z2093⟩,⟨Z2815,(R (R Z6900 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z922,Z4782,Z7584,Z922⟩,⟨(R (R Z1568 u78 78) u93 93),Z5399,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u107 Z2276 107),(R Z6264 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2976,Z7006,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z3236 u64 64),Z7229,(R Z188 u76 76)⟩,⟨Z1123,(R (R Z4944 u12 12) u76 76),(R (R Z7845 u64 64) u128 128),Z1123⟩,⟨Z1873,(R (R Z5708 u29 29) u93 93),Z1873,Z1873⟩,⟨(R u49 Z2527 49),Z6574,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z359,Z3614,(R Z7345 u16 16),Z359⟩,⟨Z1219,(R (R Z5027 u12 12) u76 76),Z1219,Z1219⟩,⟨Z2034,Z5798,Z2034,Z2034⟩,⟨(R u49 Z2688 49),(R Z6767 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z618,Z3830,(R (R Z7460 u64 64) u128 128),Z618⟩,⟨(R Z1383 u28 28),Z5294,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2176,(R Z6106 u16 16),Z2176,Z2176⟩,⟨Z2844,(R Z6928 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R Z986 u81 81),Z4828,(R (R Z7629 u64 64) u128 128),(R Z986 u81 81)⟩,⟨Z1608,(R (R Z5443 u29 29) u93 93),Z1608,Z1608⟩,⟨(R u109 Z2321 109),Z6304,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2997,Z7051,Z2997,Z2997⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z3077 u28 28) u64 64),Z7098,(R u1 Z40 1)⟩,⟨(R u92 Z1023 92),(R (R Z4857 u29 29) u93 93),Z7683,(R u92 Z1023 92)⟩,⟨Z1659,(R (R Z5604 u29 29) u93 93),Z1659,Z1659⟩,⟨(R u109 Z2357 109),Z6372,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z247,Z3373,(R (R Z7289 u64 64) u128 128),Z247⟩,⟨Z1143,(R (R Z4981 u12 12) u76 76),Z1143,Z1143⟩,⟨(R u109 Z1930 109),(R (R Z5734 u29 29) u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2602 113),Z6638,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z390,Z3677,(R Z7379 u16 16),Z390⟩,⟨Z1254,(R (R Z5048 u12 12) u76 76),Z1254,Z1254⟩,⟨Z2060,Z5972,Z2060,Z2060⟩,⟨Z2762,Z6815,Z2762,Z2762⟩⟩,⟨⟨Z752,Z3878,Z7507,Z752⟩,⟨(R u92 Z1448 92),Z5349,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u43 Z2225 43),(R (R Z6166 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2879,Z6959,Z2879,Z2879⟩⟩⟩,⟨⟨⟨Z87,(R u109 Z3143 109),(R (R Z7162 u64 64) u128 128),Z87⟩,⟨Z1078,Z4880,Z7778,Z1078⟩,⟨Z1772,Z5627,Z1772,Z1772⟩,⟨(R Z2457 u16 16),Z6436,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z295 u78 78),Z3462,(R Z7308 u16 16),(R Z295 u78 78)⟩,⟨(R u23 Z1160 23),(R (R Z4998 u12 12) u76 76),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1972,(R (R Z5752 u29 29) u93 93),Z1972,Z1972⟩,⟨Z2648,Z6680,Z2648,Z2648⟩⟩,⟨⟨(R u1 Z414 1),Z3716,Z7403,(R u1 Z414 1)⟩,⟨Z1315,Z5221,Z1315,Z1315⟩,⟨Z2081,Z6022,Z2081,Z2081⟩,⟨Z2781,(R (R Z6873 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R Z4742 u12 12) u76 76),(R (R Z7560 u64 64) u128 128),(R (R Z824 u76 76) u78 78)⟩,⟨Z1534,Z5376,Z1534,Z1534⟩,⟨Z2242,(R Z6234 u16 16),Z2242,Z2242⟩,⟨Z2942,Z6978,Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z160,Z3203,Z7191,Z160⟩,⟨Z1105,(R (R Z4929 u12 12) u76 76),(R (R Z7814 u64 64) u128 128),Z1105⟩,⟨Z1837,(R (R Z5655 u29 29) u93 93),Z1837,Z1837⟩,⟨(R u113 Z2506 113),Z6480,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z335,Z3550,(R (R (R Z7331 u16 16) u64 64) u128 128),Z335⟩,⟨(R u23 Z1207 23),(R (R Z5014 u12 12) u76 76),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1994,Z5772,Z1994,Z1994⟩,⟨Z2671,Z6722,Z2671,Z2671⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3794,Z7429,(R (R Z508 u76 76) u78 78)⟩,⟨(R u92 Z1344 92),(R (R Z5258 u29 29) u93 93),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2097,Z6072,Z2097,Z2097⟩,⟨Z2821,Z6908,Z2821,Z2821⟩⟩,⟨⟨(R Z931 u81 81),Z4790,Z7600,(R Z931 u81 81)⟩,⟨(R u23 Z1577 23),Z5413,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2306 45),(R Z6274 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2984,(R (R Z7015 u64 64) u128 128),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R Z192 u76 76),(R Z3258 u128 128),Z7239,(R Z192 u76 76)⟩,⟨Z1127,(R (R Z4948 u12 12) u76 76),(R (R Z7852 u64 64) u128 128),Z1127⟩,⟨Z1879,(R (R Z5712 u29 29) u93 93),Z1879,Z1879⟩,⟨(R u49 Z2531 49),Z6588,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z366,Z3618,(R Z7349 u16 16),Z366⟩,⟨Z1238,(R (R Z5032 u12 12) u76 76),Z1238,Z1238⟩,⟨Z2043,Z5814,Z2043,Z2043⟩,⟨(R u113 Z2713 113),(R Z6777 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z3847,(R (R Z7467 u64 64) u128 128),(R (R Z665 u78 78) u93 93)⟩,⟨(R u92 Z1389 92),Z5301,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2197,Z6114,Z2197,Z2197⟩,⟨Z2852,Z6933,Z2852,Z2852⟩⟩,⟨⟨Z992,Z4834,Z7652,Z992⟩,⟨(R Z1621 u93 93),(R (R Z5459 u29 29) u93 93),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 Z2325 109),Z6318,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 Z3009 43),(R Z7055 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38821 ok38821)
