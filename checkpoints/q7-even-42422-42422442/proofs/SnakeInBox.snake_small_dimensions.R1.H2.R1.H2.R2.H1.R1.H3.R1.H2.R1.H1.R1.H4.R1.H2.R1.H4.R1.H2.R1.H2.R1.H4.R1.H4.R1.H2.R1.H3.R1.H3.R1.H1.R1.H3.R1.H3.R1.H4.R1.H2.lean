import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s32428 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 57349) (lf 57349)) (node (lf 128654337392778) (lf 1117005965339246620) (lf 128654337392778) (lf 128654337392778)) (node (lf 8707854109071898132676) (lf 1004417078730031164) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8657936465) (lf 846766893926121508) (lf 8657936465) (lf 8657936465))) (node (node (lf 13490004103) (lf 918841536568459288) (lf 13490004103) (lf 13490004103)) (node (lf 134702859460787) (lf 819754094670823476) (lf 134702859460787) (lf 134702859460787)) (node (lf 2023641) (lf 8707664918298619166728) (lf 2023641) (lf 2023641)) (node (lf 113643749955258445145505848) (lf 7674692304856976687146) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7748434236364146507923) (lf 13087014976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372394033306) (lf 1117005965339394126) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 14832804045) (lf 801717703244398604) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099734106334) (lf 1153052355081388088) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 86441664369572064459407374) (lf 918817893310365720) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13893181639) (lf 1004400584444756004) (lf 13893181639) (lf 13893181639)) (node (lf 16040911015) (lf 6567779561946705330196) (lf 16040911015) (lf 16040911015)) (lf 3490077))) (node (node (node (lf 1335435) (lf 3539297) (lf 1335435) (lf 1335435)) (node (lf 34637770743823) (lf 1144001175226794014) (lf 34637770743823) (lf 34637770743823)) (node (lf 8191291231262545068174) (lf 1062965523690389572) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007157) (lf 8707718976887310499876) (lf 2007157) (lf 2007157))) (node (node (lf 10403029131) (lf 112161125400604) (lf 10403029131) (lf 10403029131)) (node (lf 34638441930791) (lf 1144013269855109172) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973385241) (lf 9445615746041636225032) (lf 5973385241) (lf 5973385241)) (node (lf 16980599027) (lf 8781713122063677227050) (lf 16980599027) (lf 16980599027))) (node (node (lf 117110136283269) (lf 116561319559252) (lf 117110136283269) (lf 117110136283269)) (node (lf 35738356211759) (lf 936823494854443016) (lf 35738356211759) (lf 35738356211759)) (node (lf 106994141370981130044981282) (lf 8560136003903971360780) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 8707908141265799938108) (lf 8658067577) (lf 8658067577))) (node (node (lf 4362313753) (lf 1134993975837704220) (lf 4362313753) (lf 4362313753)) (node (lf 114912455614661) (lf 1098994318561935396) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925227) (lf 8707664924895688933396) (lf 1925227) (lf 1925227)) (lf 3227943))) (node (node (node (lf 9463472261) (lf 3506545) (lf 9463472261) (lf 9463472261)) (node (lf 12148170899) (lf 900806793335734302) (lf 12148170899) (lf 12148170899)) (node (lf 14027448525) (lf 630578718380752904) (lf 14027448525) (lf 14027448525)) (node (lf 136905641205973) (lf 9003074047650059616292) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 13758472325) (lf 900809546275553310) (lf 13758472325) (lf 13758472325)) (node (lf 66524279136309) (lf 954873077803057216) (lf 66524279136309) (lf 66524279136309)) (node (lf 680011) (lf 6051198665889813790732) (lf 680011) (lf 680011)) (node (lf 141304224768245) (lf 9445579740334361378866) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 10671546503) (lf 918817891967795224) (lf 10671546503) (lf 10671546503)) (node (lf 4362592317) (lf 950357387305697292) (lf 4362592317) (lf 4362592317)) (node (lf 8929278100447367282850) (lf 9003074034455920082956) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 9445804930211334963268) (lf 3162371) (lf 3162371))) (node (node (lf 3557072901) (lf 918833285130780700) (lf 3557072901) (lf 3557072901)) (node (lf 13758980235) (lf 1004417077522071594) (lf 13758980235) (lf 13758980235)) (node (lf 8389501005) (lf 9445588731040941719572) (lf 8389501005) (lf 8389501005)) (lf 3178809))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (node (lf 64324987412517) (lf 116553870213166) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330671253) (lf 6936714436824497684488) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114800375) (lf 9002857875967457067046) (lf 17114800375) (lf 17114800375))) (node (node (lf 1171597) (lf 107214598045750) (lf 1171597) (lf 1171597)) (node (lf 16845889725) (lf 1135023662652096576) (lf 16845889725) (lf 16845889725)) (node (lf 1728667) (lf 8781388846397831544844) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345131228) (lf 1071960072789655608) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 118757524668552) (lf 6715425574329711493144) (lf 118757524668552) (lf 118757524668552)) (node (lf 97926681115943859833552900) (lf 1004392886386851854) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 855761998687174670) (lf 16443613413) (lf 16443613413)) (lf 3326217)) (node (node (lf 1035927981061849222) (lf 116553870213148) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114897932) (lf 1153037515030003762) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110621361574202983892762670) (lf 6936741473815424745508) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3342661)))) (node (node (node (node (lf 155659) (lf 3359063) (lf 155659) (lf 155659)) (node (lf 4093992973) (lf 1117009263874179100) (lf 4093992973) (lf 4093992973)) (node (lf 8707854107422429315212) (lf 1062972120223285308) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657385143260479568) (lf 1044925280483213348) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10268778629) (lf 1144021517937393688) (lf 10268778629) (lf 10268778629)) (node (lf 103915996881045) (lf 954862082686713908) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728663) (lf 7010609499510527197192) (lf 1728663) (lf 1728663)) (node (lf 141303956283609) (lf 9002857878166480322602) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 46732801155093) (lf 138551552344128) (lf 46732801155093) (lf 46732801155093)) (node (lf 68723839311925) (lf 1135043453861691488) (lf 68723839311925) (lf 68723839311925)) (node (lf 794719) (lf 9002812825677532119052) (lf 794719) (lf 794719)) (node (lf 9408965512754617893054) (lf 8707718990081450033212) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 105014031999119) (lf 1134990677303361560) (lf 105014031999119) (lf 105014031999119)) (node (lf 13893165191) (lf 1004406082002976804) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 8707601874500905631764) (lf 1908841) (lf 1908841)) (lf 3440927))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61027123585063) (lf 819742000042917918) (lf 61027123585063) (lf 61027123585063)) (node (lf 1712209) (lf 1062972121565462608) (lf 1712209) (lf 1712209)) (node (lf 66528305913909) (lf 8560172045895129923620) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11476787339) (lf 116561319460892) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407757334) (lf 954863182198341686) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901705) (lf 9002947931467330224136) (lf 8120901705) (lf 8120901705)) (node (lf 17114816747) (lf 9445831937515448074282) (lf 17114816747) (lf 17114816747))) (node (node (lf 954862087049461892) (lf 138551552344160) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823350956079) (lf 1044951121154342920) (lf 69823350956079) (lf 69823350956079)) (node (lf 1876163) (lf 9445579719443640451084) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 8781713131959281877052) (lf 8658067521) (lf 8658067521))) (node (node (lf 1297071879068287000) (lf 4295344156) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 128107668906181) (lf 950352991003951142) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846266603) (lf 855765297222058004) (lf 16846266603) (lf 16846266603)) (lf 3195179))) (node (node (node (lf 10000375941) (lf 3309941) (lf 10000375941) (lf 10000375941)) (node (lf 16308953267) (lf 954849988864278558) (lf 16308953267) (lf 16308953267)) (node (lf 696403) (lf 8707493781512778776584) (lf 696403) (lf 696403)) (node (lf 139104664461493) (lf 9445831934216913190948) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 43433863667727) (lf 107214597963822) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737953542169) (lf 954875276826345536) (lf 35737953542169) (lf 35737953542169)) (node (lf 104576584825608356753915930) (lf 7674512144379207122956) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139105067245757) (lf 8707908135768241799218) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1253401) (lf 1116976278524887064) (lf 1253401) (lf 1253401)) (node (lf 70922862567481) (lf 1004406080392364044) (lf 70922862567481) (lf 70922862567481)) (node (lf 7047258181) (lf 6272631653468280750094) (lf 7047258181) (lf 7047258181)) (node (lf 3252619) (lf 8781713142954398154832) (lf 3252619) (lf 3252619))) (node (node (lf 15369412773) (lf 1116991671687872540) (lf 15369412773) (lf 15369412773)) (node (lf 8634004080183119200394) (lf 1071972721200316458) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127639757) (lf 9445669795834234535956) (lf 139104127639757) (lf 139104127639757)) (lf 3350935))) (node (node (node (lf 11208417415) (lf 3359103) (lf 11208417415) (lf 11208417415)) (node (lf 64325524332597) (lf 139646432968750) (lf 64325524332597) (lf 64325524332597)) (node (lf 8117540287063797563540) (lf 8707601867903835865096) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880247) (lf 6936777505910978658346) (lf 16577880247) (lf 16577880247))) (node (node (lf 1712271) (lf 1135014320695902262) (lf 1712271) (lf 1712271)) (node (lf 16845873323) (lf 139646433230912) (lf 16845873323) (lf 16845873323)) (node (lf 9224371956932425629850) (lf 6936723446222775697420) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9335178535360133824700) (lf 1153025966801928248) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10671579275) (lf 819738699360550936) (lf 10671579275) (lf 10671579275)) (node (lf 125908377215173) (lf 1153044109683851278) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 7231970431693979353102) (lf 16443547813) (lf 16443547813)) (lf 3162383)) (node (node (lf 1908903) (lf 139646432968732) (lf 1908903) (lf 1908903)) (node (lf 130305886871749) (lf 122608297689144) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407344877774) (lf 8707628904894762926116) (lf 131407344877774) (lf 131407344877774)) (lf 3375437)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 7315365925) (lf 138546787385372) (lf 7315365925) (lf 7315365925)) (node (lf 100949364644900102929465414) (lf 1099000917242314812) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8255348851) (lf 7010609514903689986084) (lf 8255348851) (lf 8255348851))) (node (node (lf 13490135177) (lf 13086605340) (lf 13490135177) (lf 13490135177)) (node (lf 846776247694688404) (lf 7600959377255090946100) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2023623) (lf 8707709954294892953608) (lf 2023623) (lf 2023623)) (node (lf 1153058410315284696) (lf 8560172049193664806954) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 83418980840616371454885892) (lf 1135017070347386952) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4094074909) (lf 950336496316022792) (lf 4094074909) (lf 4094074909)) (node (lf 1827023) (lf 882782497342423052) (lf 1827023) (lf 1827023)) (node (lf 70927023841377) (lf 8707746011679214305340) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 999903581552427150) (lf 819741997224149020) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 57729259987013) (lf 950373881590972452) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835915977) (lf 6567806583544469602324) (lf 136904835915977) (lf 136904835915977)) (lf 3277089))) (node (node (node (lf 2483101701) (lf 3342697) (lf 2483101701) (lf 2483101701)) (node (lf 1466419) (lf 918821190502973470) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 1099008065611399276) (lf 53331750412361) (lf 53331750412361)) (node (lf 112434676557187076642734132) (lf 8781587017975575740452) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 7453250302387237781643) (lf 136352529055772) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015642742935) (lf 918834385984782390) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368537) (lf 9003074032256896827400) (lf 14564368537) (lf 14564368537)) (node (lf 2072701) (lf 1062947375842525234) (lf 2072701) (lf 2072701))) (node (node (lf 3691241495) (lf 1144050657881211000) (lf 3691241495) (lf 3691241495)) (node (lf 69823216672799) (lf 1153044109281198088) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892547) (lf 8560226075896518934540) (lf 1892547) (lf 1892547)) (node (lf 70926620958785) (lf 9445831947411052724284) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 319523) (lf 116553870065692) (lf 319523) (lf 319523)) (node (lf 8560226109437932765320) (lf 950357389318963242) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 1071938082557067284) (lf 16040943819) (lf 16040943819)) (lf 3162419))) (node (node (node (lf 13221666949) (lf 3424633) (lf 13221666949) (lf 13221666949)) (node (lf 33538930286643) (lf 819754091852234798) (lf 33538930286643) (lf 33538930286643)) (node (lf 1728659) (lf 6936642379230459625480) (lf 1728659) (lf 1728659)) (node (lf 9298276040563618382004) (lf 846767993437749286) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10671480971) (lf 13087014958) (lf 10671480971) (lf 10671480971)) (node (lf 11511056563710617616408) (lf 1144026463994478656) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 2056413) (lf 6567779557548658819084) (lf 2056413) (lf 2056413)) (node (lf 141304224719037) (lf 9445795913116475555890) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3825410057) (lf 711652308303462424) (lf 3825410057) (lf 3825410057)) (node (lf 565315) (lf 1062965519932293132) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 8707601871202370748430) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 9003074085033454960744) (lf 3350935) (lf 3350935))) (node (node (lf 56628540203047) (lf 918834384642424860) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928820162573) (lf 116010422566962) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307833233612) (lf 9445795896623801139220) (lf 130307833233612) (lf 130307833233612)) (lf 3473729))) (node (node (node (lf 1188963496369373188) (lf 3473791) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 33538661720085) (lf 113256140750894) (lf 33538661720085) (lf 33538661720085)) (node (lf 729159) (lf 765686707202113544) (lf 729159) (lf 729159)) (node (lf 2039929) (lf 846770192461004842) (lf 2039929) (lf 2039929))) (node (node (lf 114358739894408) (lf 112163272884288) (lf 114358739894408) (lf 114358739894408)) (node (lf 16845889707) (lf 7600977402648716738632) (lf 16845889707) (lf 16845889707)) (node (lf 8389402717) (lf 6936741460621285212172) (lf 8389402717) (lf 8389402717)) (node (lf 115457138711704186634616894) (lf 1044949469739221048) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 4093878299) (lf 918817891968090136) (lf 4093878299) (lf 4093878299)) (node (lf 125907840311429) (lf 116008409301012) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274535) (lf 8781496933888400261134) (lf 7047274535) (lf 7047274535)) (lf 3195157)) (node (node (lf 15637717129) (lf 109957605818396) (lf 15637717129) (lf 15637717129)) (node (lf 130306155323589) (lf 134154579509304) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976937) (lf 801730897383931940) (lf 7449976937) (lf 7449976937)) (lf 3359055)))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 1204359) (lf 1204359)) (node (lf 1351139265865875468) (lf 1144052852273938460) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 100949364644899552838074382) (lf 1062972120357503038) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443662515) (lf 8707709969688055742500) (lf 16443662515) (lf 16443662515))) (node (node (lf 1006739467) (lf 10939269148) (lf 1006739467) (lf 1006739467)) (node (lf 9002857884217955877012) (lf 927840485727911988) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 7674701293364533772296) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 8781587021274110623786) (lf 2056315) (lf 2056315))) (node (node (lf 117110136283283) (lf 1144026468625399884) (lf 117110136283283) (lf 117110136283283)) (node (lf 11658900736126696718364) (lf 950362884595482632) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 106390194929471084095537232) (lf 1152998479011184652) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 70927023808577) (lf 8707800054874742849596) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 6509813789) (lf 927828389891653660) (lf 6509813789) (lf 6509813789)) (node (lf 57729259970569) (lf 1062965521542905892) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016101) (lf 9445498659048394145812) (lf 16712016101) (lf 16712016101)) (lf 3309861))) (node (node (node (lf 4630618117) (lf 3408241) (lf 4630618117) (lf 4630618117)) (node (lf 11289920813158069854242) (lf 1116979577060065310) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 5436448841) (lf 1153052360651571310) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576181) (lf 8781695104366632828964) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1946263557) (lf 139651063988252) (lf 1946263557) (lf 1946263557)) (node (lf 1107986125593821334) (lf 1135007169977778230) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1117012018828214424) (lf 6051171644292049518604) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 114852675792889672658419772) (lf 7674692309255023198258) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10268893319) (lf 810731499300290584) (lf 10268893319) (lf 10268893319)) (node (lf 17114325151) (lf 1004392886252634124) (lf 17114325151) (lf 17114325151)) (node (lf 1925283) (lf 8707908114877520871436) (lf 1925283) (lf 1925283)) (node (lf 141304291885304) (lf 9445669822222513602628) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 1368227) (lf 139646432821276) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 1004406082405629994) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 8560136008302017871892) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3522869))) (node (node (node (lf 1006706695) (lf 3539321) (lf 1006706695) (lf 1006706695)) (node (lf 33538661834789) (lf 100062001020974) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762089264516544363790356) (lf 9445399573259522048008) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523817079) (lf 7674692302657953431590) (lf 8523817079) (lf 8523817079))) (node (node (lf 13892837519) (lf 98966985769012) (lf 13892837519) (lf 13892837519)) (node (lf 11511308769138242387992) (lf 1135020364117164096) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 2056415) (lf 7231862344203410636812) (lf 2056415) (lf 2056415)) (node (lf 139104664527069) (lf 882808885621522488) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 972861642219094152) (lf 9297870665461944008728) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1613893) (lf 1098994316951322636) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 6936741461720796839950) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 9445804952201567518828) (lf 3211529) (lf 3211529))) (node (node (lf 10847144912192639614982) (lf 1135007169977434140) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100344237589254090412032012) (lf 1062965522482430002) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523735119) (lf 9002758795676143108132) (lf 8523735119) (lf 8523735119)) (lf 3195205))) (node (node (node (lf 1188989885655097350) (lf 107212584632344) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 93091568025198314593337364) (lf 138546787385390) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038938879508502) (lf 8560054936911655288840) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 70926621024313) (lf 1098971775351849002) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12013707411) (lf 116561319460928) (lf 12013707411) (lf 12013707411)) (node (lf 1126004373065187498) (lf 954875277631717452) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6241820701) (lf 8707628891700623392780) (lf 6241820701) (lf 6241820701)) (node (lf 141304358985919) (lf 1062977062656868408) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 33537050976269) (lf 1116976278525181976) (lf 33537050976269) (lf 33537050976269)) (node (lf 8412670170696942895236) (lf 1153044110086504468) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 8707800029585975410702) (lf 16577798375) (lf 16577798375)) (lf 3375389)) (node (node (lf 3154468875) (lf 112156629106716) (lf 3154468875) (lf 3154468875)) (node (lf 130306960629957) (lf 1004407183125233724) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449944145) (lf 7674647265562168016932) (lf 7449944145) (lf 7449944145)) (lf 3490127))))) (node (node (node (node (node (lf 90117) (lf 3473749) (lf 90117) (lf 90117)) (node (lf 4093992997) (lf 1135020364117164060) (lf 4093992997) (lf 4093992997)) (node (lf 8117504253868195217548) (lf 1044951124644003900) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8657903697) (lf 855774093315080228) (lf 8657903697) (lf 8657903697))) (node (node (lf 10268778631) (lf 89620398997528) (lf 10268778631) (lf 10268778631)) (node (lf 99517816152213) (lf 9150404814656219037748) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777815) (lf 846751500763332616) (lf 1777815) (lf 1777815)) (node (lf 113643749955257345633878072) (lf 8560136020396645777450) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1220629) (lf 136350381572160) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 1144027563506270286) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 6936777489418304241676) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099733975230) (lf 1153055653616320568) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 87421577519247) (lf 927825092565123096) (lf 87421577519247) (lf 87421577519247)) (node (lf 15503794375) (lf 116009483042852) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 738671706507608084) (lf 16577781927) (lf 16577781927)) (lf 3522845))) (node (node (node (lf 1597579) (lf 3162467) (lf 1597579) (lf 1597579)) (node (lf 61027123585067) (lf 810734798640676894) (lf 61027123585067) (lf 61027123585067)) (node (lf 8781650092566125297806) (lf 1153037516237963332) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528306159669) (lf 9002866882067200196644) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 11476770955) (lf 112163272884252) (lf 11476770955) (lf 11476770955)) (node (lf 31339772698647) (lf 900819985864589366) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288969) (lf 8560226073697495678984) (lf 6510288969) (lf 6510288969)) (node (lf 16980599019) (lf 9003074050948594499626) (lf 16980599019) (lf 16980599019))) (node (node (lf 810731505810817156) (lf 136350381572192) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35738356211743) (lf 950373879711924232) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892581) (lf 8707709956493916209164) (lf 1892581) (lf 1892581)) (node (lf 70926889590881) (lf 8781695117560772362300) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 6509797401) (lf 1144001175226662940) (lf 6509797401) (lf 6509797401)) (node (lf 128106595147973) (lf 1099000915631702052) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742763) (lf 9002812830075578630164) (lf 7315742763) (lf 7315742763)) (lf 3260711))) (node (node (node (lf 10000343173) (lf 3178869) (lf 10000343173) (lf 10000343173)) (node (lf 16308936883) (lf 918821191845249054) (lf 16308936883) (lf 16308936883)) (node (lf 14027448521) (lf 6936606350433440595976) (lf 14027448521) (lf 14027448521)) (node (lf 136905641205941) (lf 9445795905419894161444) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 112159649513604) (lf 86867861331998) (lf 112159649513604) (lf 112159649513604)) (node (lf 35737953558553) (lf 109957605818432) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007699) (lf 6567707499954620760076) (lf 1007699) (lf 1007699)) (node (lf 141304224768237) (lf 8707746006181656166450) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 12282224791) (lf 927825091356753944) (lf 12282224791) (lf 12282224791)) (node (lf 4362592313) (lf 116007872430092) (lf 4362592313) (lf 4362592313)) (node (lf 1876069) (lf 9445795892225754628108) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 9445831951809099235396) (lf 3187075) (lf 3187075))) (node (node (lf 6778429477) (lf 927840484519739420) (lf 6778429477) (lf 6778429477)) (node (lf 15772278987) (lf 1044951123436044330) (lf 15772278987) (lf 15772278987)) (node (lf 1024109) (lf 8781532965983954173972) (lf 1024109) (lf 1024109)) (lf 3211577))) (node (node (node (lf 10134610055) (lf 3416479) (lf 10134610055) (lf 10134610055)) (node (lf 64324987412501) (lf 6442975278) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206549) (lf 7231862342004387381256) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130791) (lf 9445579733737291612198) (lf 16712130791) (lf 16712130791))) (node (node (lf 14026924173) (lf 918841538581725238) (lf 14026924173) (lf 14026924173)) (node (lf 12685041835) (lf 1144030862041055296) (lf 12685041835) (lf 12685041835)) (node (lf 2056395) (lf 9002749775282748817420) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345131196) (lf 1098981670956531768) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269787) (lf 810731500105793560) (lf 1269787) (lf 1269787)) (node (lf 117111747322053) (lf 950352989393338382) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 1071934784022183950) (lf 15906676933) (lf 15906676933)) (lf 3195149)) (node (node (lf 1368229) (lf 6442975260) (lf 1368229) (lf 1368229)) (node (lf 114912724082885) (lf 1153044112099770418) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773485263) (lf 7010528450110397169700) (lf 140203773485263) (lf 140203773485263)) (lf 3408201)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7315365931) (lf 1135023662652096540) (lf 7315365931) (lf 7315365931)) (node (lf 8707854109071898083468) (lf 1071972722408276028) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657395038999380048) (lf 1062939679261130788) (lf 1657395038999380048) (lf 1657395038999380048))) (node (node (lf 1122437) (lf 89620801110044) (lf 1122437) (lf 1122437)) (node (lf 134702859460773) (lf 98962489475124) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827015) (lf 7231970428395444469768) (lf 1827015) (lf 1827015)) (node (lf 141303956185305) (lf 9445579735936314867754) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 46732801187861) (lf 139651063988288) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362575901) (lf 1144050653250650208) (lf 4362575901) (lf 4362575901)) (node (lf 778319) (lf 9445534683447366664204) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 9445588753031174275132) (lf 2105473) (lf 2105473))) (node (node (lf 999886538786652302) (lf 1143997876692320280) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15503777927) (lf 950363985986175012) (lf 15503777927) (lf 15503777927)) (node (lf 7047258185) (lf 9002749779680795328532) (lf 7047258185) (lf 7047258185)) (lf 3473695))) (node (node (node (lf 1089541) (lf 3211625) (lf 1089541) (lf 1089541)) (node (lf 61026049777679) (lf 9150404802561591132190) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523156041) (lf 1071972723750453328) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727329169461) (lf 9445615761434799013924) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13624270987) (lf 10939531292) (lf 13624270987) (lf 13624270987)) (node (lf 105015642841255) (lf 100062001102902) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901657) (lf 9445669789237164769288) (lf 8120901657) (lf 8120901657)) (node (lf 2089211) (lf 846774590507515954) (lf 2089211) (lf 2089211))) (node (node (lf 954862087250813060) (lf 139646433230883) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 69823350956063) (lf 1062965519663857672) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876131) (lf 8707718963693170966540) (lf 1876131) (lf 1876131)) (node (lf 70926889394241) (lf 9003074060844199149628) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1297089471254331416) (lf 109955994992668) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 128106595131529) (lf 950362886608748582) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 882786895388934164) (lf 15906726091) (lf 15906726091)) (lf 3309867))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 16308920467) (lf 1116979577060327454) (lf 16308920467) (lf 16308920467)) (node (lf 1745107) (lf 6936615357632695353352) (lf 1745107) (lf 1745107)) (node (lf 139104664330421) (lf 765703199876530214) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9961448981879698046982) (lf 13086752814) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 66524816023605) (lf 112156629106752) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827037) (lf 9002677717688710758412) (lf 1827037) (lf 1827037)) (node (lf 139105067180221) (lf 9003056040948131495986) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1677893641) (lf 1134990677302804504) (lf 1677893641) (lf 1677893641)) (node (lf 8657575997) (lf 950367282910494732) (lf 8657575997) (lf 8657575997)) (node (lf 7047258149) (lf 6567779558648170446862) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 9445795929609149972560) (lf 3285391) (lf 3285391))) (node (node (lf 1026919682161262724) (lf 1144013269854748700) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1679437) (lf 1098994318964588586) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 8707908119275567382548) (lf 139104127590605) (lf 139104127590605)) (lf 3375425))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (node (lf 31339638464533) (lf 109957605818414) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406036) (lf 9445471630853560107016) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783975) (lf 8707664936990316838954) (lf 17114783975) (lf 17114783975))) (node (node (lf 1155209) (lf 109962102112320) (lf 1155209) (lf 1155209)) (node (lf 12819259563) (lf 1135043453861691456) (lf 12819259563) (lf 12819259563)) (node (lf 1810525) (lf 7674593209172499939340) (lf 1810525) (lf 1810525)) (node (lf 9445872510601273245884) (lf 936856480001851448) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1302683) (lf 819738701508034584) (lf 1302683) (lf 1302683)) (node (lf 117111478853765) (lf 950349691261059092) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 7674692289463813898254) (lf 15369543845) (lf 15369543845)) (lf 3244303)) (node (node (lf 15637733513) (lf 918844280247222300) (lf 15637733513) (lf 15637733513)) (node (lf 112713566560397) (lf 116012436029496) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654017663182) (lf 8781415881189735350308) (lf 139654017663182) (lf 139654017663182)) (lf 3391821)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 7315169293) (lf 139646433230876) (lf 7315169293) (lf 7315169293)) (node (lf 100948774286038799349235726) (lf 1153037515701092412) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7852679219) (lf 7231970443788607258660) (lf 7852679219) (lf 7852679219))) (node (node (lf 1646729) (lf 98966985670684) (lf 1646729) (lf 1646729)) (node (lf 1098981675319574692) (lf 900818887963639860) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1630359) (lf 8781496930589865377800) (lf 1630359) (lf 1630359)) (node (lf 1121531563521933528) (lf 8707746001783609655338) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 83418980840616371656237060) (lf 112161125564492) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8389107765) (lf 950349690455752712) (lf 8389107765) (lf 8389107765)) (node (lf 2089183) (lf 1044912086343680012) (lf 2089183) (lf 2089183)) (node (lf 70927023841345) (lf 8781532987974186729532) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8191210140077751713934) (lf 86865713807388) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729796874309) (lf 1004417077119418404) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016103) (lf 765693304271880212) (lf 16712016103) (lf 16712016103)) (lf 3178789))) (node (node (node (lf 4630585349) (lf 3162479) (lf 4630585349) (lf 4630585349)) (node (lf 30240126951443) (lf 927828389891932190) (lf 30240126951443) (lf 30240126951443)) (node (lf 5436465225) (lf 1099008066416705644) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028083) (lf 9002947946860493013028) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1155085) (lf 138549404860444) (lf 1155085) (lf 1155085)) (node (lf 855784546461073558) (lf 9150512902146787754038) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711885001) (lf 9445795890026731372552) (lf 16711885001) (lf 16711885001)) (node (lf 70926889558077) (lf 1098976173398360114) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 3691175943) (lf 1144052856904466556) (lf 3691175943) (lf 3691175943)) (node (lf 69823216607263) (lf 950340894631034892) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892515) (lf 8707800028486463782924) (lf 1892515) (lf 1892515)) (node (lf 8657838145) (lf 9445831948510564352062) (lf 8657838145) (lf 8657838145))) (node (node (lf 352291) (lf 6442827804) (lf 352291) (lf 352291)) (node (lf 8560262138234951729288) (lf 116009885696042) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943787) (lf 1098959680723943444) (lf 16040943787) (lf 16040943787)) (lf 3195187))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 31339638579237) (lf 98960341893166) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 7674512142180183867400) (lf 1744981) (lf 1744981)) (node (lf 9150688575524852891828) (lf 1062940778772758566) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 13892706443) (lf 138549404860462) (lf 13892706443) (lf 13892706443)) (node (lf 11511308769138242404404) (lf 954876376337989696) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1810587) (lf 738667308461096972) (lf 1810587) (lf 1810587)) (node (lf 141304224653533) (lf 9003083062545895768114) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 84122774184073) (lf 7526983234382605828120) (lf 84122774184073) (lf 84122774184073)) (node (lf 1614019) (lf 1062972117002059788) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 8781388847497343172622) (lf 7852564549) (lf 7852564549)) (node (lf 3449251) (lf 9445795942803289505896) (lf 3449251) (lf 3449251))) (node (node (lf 10846928735012479320070) (lf 954863182198259740) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 51132458639373) (lf 122607492333618) (lf 51132458639373) (lf 51132458639373)) (node (lf 138554371817676) (lf 9445831925420820168724) (lf 138554371817676) (lf 138554371817676)) (lf 3522881))) (node (node (node (lf 9740205143286557491204) (lf 3506559) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 64325524299813) (lf 116554675683374) (lf 64325524299813) (lf 64325524299813)) (node (lf 974937) (lf 6936741458422261956616) (lf 974937) (lf 974937)) (node (lf 70926621122665) (lf 882798990016839722) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3422724115) (lf 113260637044800) (lf 3422724115) (lf 3422724115)) (node (lf 12013887643) (lf 918844281589432392) (lf 12013887643) (lf 12013887643)) (node (lf 6510321693) (lf 7010528436916257636364) (lf 6510321693) (lf 6510321693)) (node (lf 115457138711704186097745982) (lf 1062963868517138488) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1946329101) (lf 927825091357048856) (lf 1946329101) (lf 1946329101)) (node (lf 8412670172896167502018) (lf 950362885400789012) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927719) (lf 9445579720543152078862) (lf 7449927719) (lf 7449927719)) (lf 3277077)) (node (node (lf 1908873) (lf 1144024264971190300) (lf 1908873) (lf 1908873)) (node (lf 114912724033677) (lf 134155384815672) (lf 114912724033677) (lf 114912724033677)) (node (lf 8657952877) (lf 6936777502612443775012) (lf 8657952877) (lf 8657952877)) (lf 3408207)))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 1335431) (lf 1335431)) (node (lf 34637770743847) (lf 819741997224280094) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405666967695) (lf 1153044112905076798) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577880243) (lf 8781496945983028166692) (lf 16577880243) (lf 16577880243))) (node (node (lf 2885787659) (lf 13086752796) (lf 2885787659) (lf 2885787659)) (node (lf 1098981675319459988) (lf 954862083492184116) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510288981) (lf 7674728314962298044424) (lf 6510288981) (lf 6510288981)) (node (lf 8523849851) (lf 9445669807928862441514) (lf 8523849851) (lf 8523849851))) (node (node (lf 99516071190661) (lf 113260637192270) (lf 99516071190661) (lf 99516071190661)) (node (lf 16980091061) (lf 1004406080123928584) (lf 16980091061) (lf 16980091061)) (node (lf 843877) (lf 7010609501709550452748) (lf 843877) (lf 843877)) (node (lf 8658083937) (lf 8781587031169715273788) (lf 8658083937) (lf 8658083937))) (node (node (lf 4362330137) (lf 954849988058529820) (lf 4362330137) (lf 4362330137)) (node (lf 57729796874249) (lf 1062972118612672548) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 801722101290909716) (lf 15638241481) (lf 15638241481)) (lf 3326245))) (node (node (node (lf 2483200005) (lf 3441009) (lf 2483200005) (lf 2483200005)) (node (lf 92487031301390908245950482) (lf 1134993975837982750) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510223437) (lf 1153052361456877678) (lf 6510223437) (lf 6510223437)) (node (lf 139104933028069) (lf 9003056033251550101540) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5167620109) (lf 810737553727979550) (lf 5167620109) (lf 5167620109)) (node (lf 1107989974220062870) (lf 1144014369366736950) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 761939) (lf 6272532573176966791180) (lf 761939) (lf 761939)) (node (lf 114852675792889672658288700) (lf 8560136024794692288562) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282175639) (lf 819738698689249304) (lf 12282175639) (lf 12282175639)) (node (lf 140200551833759) (lf 950350790235832332) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990851) (lf 9003056020057410568204) (lf 1990851) (lf 1990851)) (node (lf 17249059068) (lf 8707908145663846449220) (lf 17249059068) (lf 17249059068))) (node (node (lf 1400995) (lf 819754091852234780) (lf 1400995) (lf 1400995)) (node (lf 5302231115) (lf 950363986388828202) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 8707709960891962720276) (lf 1941613) (lf 1941613)) (lf 3359031))) (node (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (node (lf 33538661834773) (lf 109955995140142) (lf 33538661834773) (lf 33538661834773)) (node (lf 102762974726248130400632852) (lf 6272631650169745866760) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147447) (lf 8560136018197622521894) (lf 8121147447) (lf 8121147447))) (node (node (lf 113810124955787) (lf 107214463828020) (lf 113810124955787) (lf 113810124955787)) (node (lf 12819341491) (lf 1144027563506122816) (lf 12819341491) (lf 12819341491)) (node (lf 1826971) (lf 7674584201973245181964) (lf 1826971) (lf 1826971)) (node (lf 139104664527037) (lf 936852081955274808) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 118757524684948) (lf 819738698689396760) (lf 118757524684948) (lf 118757524684948)) (node (lf 46734412161093) (lf 1153037512479866892) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 8707628892800135020558) (lf 16443580645) (lf 16443580645)) (node (lf 3227913) (lf 9445831973799331790956) (lf 3227913) (lf 3227913))) (node (node (lf 12282290311) (lf 109955995140124) (lf 12282290311) (lf 12282290311)) (node (lf 100344827885064449117683724) (lf 1062972119552196658) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735087) (lf 9445480653445977653284) (lf 8523735087) (lf 8523735087)) (lf 3227973))) (node (node (node (lf 1188989885655097348) (lf 878301993096364056) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 93091568025198314593222676) (lf 139646433230894) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1777875) (lf 8707628889501600137224) (lf 1777875) (lf 1777875)) (node (lf 113643749955258445950943320) (lf 1153014971685601322) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10403111059) (lf 6442975267) (lf 10403111059) (lf 10403111059)) (node (lf 1126004373065187482) (lf 1135019264605683788) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 8389369933) (lf 8781415867995595816972) (lf 8389369933) (lf 8389369933)) (node (lf 141304358953199) (lf 1099005860212703288) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 85837127663780156267462668) (lf 1134990677303099416) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8412670172895966150788) (lf 950352990869733412) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 8781587005880947834894) (lf 15638257863) (lf 15638257863)) (lf 3391773)) (node (node (lf 7181033515) (lf 1135019264605519900) (lf 7181033515) (lf 7181033515)) (node (lf 121509793800333) (lf 950367286131720252) (lf 121509793800333) (lf 121509793800333)) (node (lf 8657952849) (lf 8707664933691781955620) (lf 8657952849) (lf 8657952849)) (lf 3539279))))) (node (node (node (node (node (lf 155653) (lf 3490133) (lf 155653) (lf 155653)) (node (lf 2885984269) (lf 1144027563506122780) (lf 2885984269) (lf 2885984269)) (node (lf 8707800064226900869260) (lf 1044957721713770556) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577380159482921549904) (lf 882795691481956388) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 110511187370119) (lf 107212585041944) (lf 110511187370119) (lf 110511187370119)) (node (lf 134702322573477) (lf 900818886352961588) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728711) (lf 936823494652919816) (lf 1728711) (lf 1728711)) (node (lf 141303956300009) (lf 8707709972986590625834) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 29139004497941) (lf 136352529055808) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362575925) (lf 1117009263874277460) (lf 4362575925) (lf 4362575925)) (node (lf 16980353229) (lf 7674647252368028483596) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099197104318) (lf 7231979464182001549372) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 105014032031895) (lf 954846690329395224) (lf 105014032031895) (lf 105014032031895)) (node (lf 13490512007) (lf 122606552809508) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 6936714443421567451156) (lf 15503777959) (lf 15503777959)) (lf 3359007))) (node (node (node (lf 1335443) (lf 3309923) (lf 1335443) (lf 1335443)) (node (lf 61026049810447) (lf 810734800788160542) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092566125265038) (lf 1044951125986181200) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727597867093) (lf 9445588739837034741796) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624254603) (lf 113262784528412) (lf 13624254603) (lf 13624254603)) (node (lf 65424767508519) (lf 918834384642506806) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120967257) (lf 8707800026287440527368) (lf 8120967257) (lf 8120967257)) (node (lf 2072827) (lf 9445795908718429044778) (lf 2072827) (lf 2072827))) (node (node (lf 954846693886673028) (lf 136352529055840) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823350956087) (lf 936823495659749384) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925349) (lf 8781496932788888633356) (lf 1925349) (lf 1925349)) (node (lf 70926889590849) (lf 9003056046445689634876) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 6510092317) (lf 98959536537628) (lf 6510092317) (lf 6510092317)) (node (lf 128107132035269) (lf 1153037514090479652) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960491) (lf 9445534687845413175316) (lf 7449960491) (lf 7449960491)) (lf 3309863))) (node (node (node (lf 11074084997) (lf 3195253) (lf 11074084997) (lf 11074084997)) (node (lf 133602810945683) (lf 9298077834343338311710) (lf 133602810945683) (lf 133602810945683)) (node (lf 14027432137) (lf 7231754255613330292744) (lf 14027432137) (lf 14027432137)) (node (lf 136905641074869) (lf 9003083054849314373668) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1171471) (lf 89620801650718) (lf 1171471) (lf 1171471)) (node (lf 66524816023607) (lf 1117002666804314176) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007691) (lf 666609714423037964) (lf 1007691) (lf 1007691)) (node (lf 141304224768189) (lf 8707800049377184710706) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 12282159239) (lf 954846689523630104) (lf 12282159239) (lf 12282159239)) (node (lf 8657575999) (lf 122604942196748) (lf 8657575999) (lf 8657575999)) (node (lf 7315726437) (lf 9445804899425009385484) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 8707908152260916215888) (lf 3195139) (lf 3195139))) (node (node (lf 10773348927598900822020) (lf 954862082686615580) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893197963) (lf 1062965521945559082) (lf 13893197963) (lf 13893197963)) (node (lf 893005) (lf 8707800032884510294036) (lf 893005) (lf 893005)) (lf 3277113))) (node (node (node (lf 11208351879) (lf 3441021) (lf 11208351879) (lf 11208351879)) (node (lf 33538930286629) (lf 136347495432238) (lf 33538930286629) (lf 33538930286629)) (node (lf 134704470204565) (lf 7674584199774221926408) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130743) (lf 8707800042780114944038) (lf 16712130743) (lf 16712130743))) (node (node (lf 1171593) (lf 100066497658934) (lf 1171593) (lf 1171593)) (node (lf 12685041819) (lf 136347495694400) (lf 12685041819) (lf 12685041819)) (node (lf 1663131) (lf 9445471633052583362572) (lf 1663131) (lf 1663131)) (node (lf 9445872513900345000124) (lf 1153024867290284088) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2080612379) (lf 810731502253277208) (lf 2080612379) (lf 2080612379)) (node (lf 125907840344261) (lf 950362884998135822) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 1098956382189060110) (lf 15906676901) (lf 15906676901)) (lf 3244301)) (node (node (lf 15637733541) (lf 136347495432220) (lf 15637733541) (lf 15637733541)) (node (lf 130306155323595) (lf 116011093688376) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773452495) (lf 7674611236765148987428) (lf 140203773452495) (lf 140203773452495)) (lf 3424585)))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (node (lf 7315218445) (lf 1144030862041055260) (lf 7315218445) (lf 7315218445)) (node (lf 1695823) (lf 1071979319478042684) (lf 1695823) (lf 1695823)) (node (lf 1657395038999347280) (lf 1098968476816965668) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 10268778629) (lf 107212987154460) (lf 10268778629) (lf 10268778629)) (node (lf 134702859460757) (lf 1116991671687970868) (lf 134702859460757) (lf 134702859460757)) (node (lf 2023647) (lf 7674692286165279014920) (lf 2023647) (lf 2023647)) (node (lf 9445854497302812360920) (lf 8707718980185845383210) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 83417800140907063963435012) (lf 954873085252239432) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8389140541) (lf 1144052852273938528) (lf 8389140541) (lf 8389140541)) (node (lf 1040479) (lf 846753699786588172) (lf 1040479) (lf 1040479)) (node (lf 70927023841401) (lf 7674728343549600366652) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 999903581552459926) (lf 86864505847836) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8486430125394151096454) (lf 1004407181514620964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121032777) (lf 9445471637450629873684) (lf 8121032777) (lf 8121032777)) (lf 3490079))) (node (node (node (lf 872488965) (lf 3260777) (lf 872488965) (lf 872488965)) (node (lf 61027123585039) (lf 9371765731446508404766) (lf 61027123585039) (lf 61027123585039)) (node (lf 53331750412365) (lf 1153037517043269712) (lf 53331750412365) (lf 53331750412365)) (node (lf 112434676557187077582389300) (lf 8560226089090658467876) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11476885643) (lf 13087014940) (lf 11476885643) (lf 11476885643)) (node (lf 105015642841239) (lf 1116992771199598646) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564368585) (lf 8707908112678497615880) (lf 14564368585) (lf 14564368585)) (node (lf 2056435) (lf 882803388063350834) (lf 2056435) (lf 2056435))) (node (node (lf 1237015) (lf 139648916504672) (lf 1237015) (lf 1237015)) (node (lf 34638307647519) (lf 1062972116733624328) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925351) (lf 7674728317161321299980) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 9445795918614033694780) (lf 8658034785) (lf 8658034785))) (node (node (lf 1297089473536049176) (lf 112155286683676) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 8560262142083443769540) (lf 950373881725190182) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726059) (lf 936830091722686484) (lf 15906726059) (lf 15906726059)) (lf 3391789))) (node (node (node (lf 13221601413) (lf 3375481) (lf 13221601413) (lf 13221601413)) (node (lf 8929043885775664726162) (lf 1134993975838244894) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728707) (lf 7674485120582419595272) (lf 1728707) (lf 1728707)) (node (lf 9298276040563618513108) (lf 6936741474914936373286) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9961593097067773902854) (lf 112163272884270) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 66524279119897) (lf 1117004865827602496) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810643) (lf 9445399575458545303564) (lf 1810643) (lf 1810643)) (node (lf 141304224719085) (lf 9445777898717966041138) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3825410069) (lf 1143997876691763224) (lf 3825410069) (lf 3825410069)) (node (lf 8657575993) (lf 950373879980359692) (lf 8657575993) (lf 8657575993)) (node (lf 7852630117) (lf 738668407972724750) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 9445804936808404729936) (lf 3293443) (lf 3293443))) (node (node (lf 1368103) (lf 100059853537308) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 1153037514493132842) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413930598604) (lf 8781695095570539806740) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3408193))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64325255864357) (lf 112156629106734) (lf 64325255864357) (lf 64325255864357)) (node (lf 9002984002601856041108) (lf 6936723444023752441864) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783927) (lf 9002812842170206535722) (lf 17114783927) (lf 17114783927))) (node (node (lf 1712269) (lf 109964249595968) (lf 1712269) (lf 1712269)) (node (lf 12819259547) (lf 1144050653250650176) (lf 12819259547) (lf 12819259547)) (node (lf 6510321749) (lf 6567806579146423091212) (lf 6510321749) (lf 6510321749)) (node (lf 2089087) (lf 1062957271447273528) (lf 2089087) (lf 2089087))) (node (node (lf 1269907) (lf 9150404799263056248856) (lf 1269907) (lf 1269907)) (node (lf 125908377247941) (lf 950350790772703252) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 8560136005003482988558) (lf 1892455) (lf 1892455)) (lf 3293455)) (node (node (lf 1351817) (lf 927851479636181020) (lf 1351817) (lf 1351817)) (node (lf 130305886871693) (lf 129756532932664) (lf 130305886871693) (lf 130305886871693)) (node (lf 139654017630414) (lf 9002776810074652622884) (lf 139654017630414) (lf 139654017630414)) (lf 3457357)))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (node (lf 7315365901) (lf 1135043453861691420) (lf 7315365901) (lf 7315365901)) (node (lf 100949364644900102929465358) (lf 1153044112770859068) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 7674692301558441803812) (lf 16577896691) (lf 16577896691))) (node (node (lf 13490135177) (lf 100066497314844) (lf 13490135177) (lf 13490135177)) (node (lf 1098981675319574676) (lf 9150485879449511854132) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2023575) (lf 9002857859474782650376) (lf 2023575) (lf 2023575)) (node (lf 1153058410315186392) (lf 8560226092389193351210) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 99516071190675) (lf 112163273048140) (lf 99516071190675) (lf 99516071190675)) (node (lf 68723570810909) (lf 1004392885984198664) (lf 68723570810909) (lf 68723570810909)) (node (lf 1826975) (lf 1062926485121597452) (lf 1826975) (lf 1826975)) (node (lf 8658083961) (lf 9445615774628938547260) (lf 8658083961) (lf 8658083961))) (node (node (lf 2080612377) (lf 900806791724777500) (lf 2080612377) (lf 2080612377)) (node (lf 44535120437257) (lf 1044951123033391140) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257865) (lf 6936741465019331723284) (lf 15638257865) (lf 15638257865)) (lf 3195173))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 63225610018867) (lf 954849988058808350) (lf 63225610018867) (lf 63225610018867)) (node (lf 6510223439) (lf 1153051261139943532) (lf 6510223439) (lf 6510223439)) (node (lf 136905641320629) (lf 9445669804630327558180) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1946263563) (lf 138551552344092) (lf 1946263563) (lf 1946263563)) (node (lf 1107989974220161190) (lf 954863183003811894) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564270233) (lf 9445804897225986129928) (lf 14564270233) (lf 14564270233)) (node (lf 68727329366077) (lf 1153019369732112434) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10268893331) (lf 711652306021744664) (lf 10268893331) (lf 10268893331)) (node (lf 12819292319) (lf 1004384090159480844) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 8781587004781436207116) (lf 1990891) (lf 1990891)) (node (lf 141304359002361) (lf 8707800059272789360708) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 417827) (lf 136347495284764) (lf 417827) (lf 417827)) (node (lf 8560262142083443769480) (lf 122606955462698) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846250155) (lf 1153002877057695764) (lf 16846250155) (lf 16846250155)) (lf 3391797))) (node (node (node (lf 7231862348606289805445) (lf 3473785) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339638579221) (lf 98962489376814) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 8707529810309797806088) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298262528114529304756) (lf 7010609516003201613862) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10671480967) (lf 138551552344110) (lf 10671480967) (lf 10671480967)) (node (lf 11511308765289750364184) (lf 113256140750912) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1827027) (lf 6936714439023520940044) (lf 1827027) (lf 1827027)) (node (lf 141304224653501) (lf 9445831941913494585394) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 119307280490633) (lf 7600770210677578252312) (lf 119307280490633) (lf 119307280490633)) (node (lf 1630403) (lf 1071972719187050508) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 9445471634152094990350) (lf 7852564517) (lf 7852564517)) (node (lf 3514795) (lf 9445804950002544263272) (lf 3514795) (lf 3514795))) (node (node (lf 10847144912193109418018) (lf 100062001020956) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 59928551661581) (lf 1004406082942500914) (lf 59928551661581) (lf 59928551661581)) (node (lf 138554371768524) (lf 747687701855387684) (lf 138554371768524) (lf 138554371768524)) (lf 3547567))) (node (node (node (lf 1188989884648439812) (lf 3539327) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 64325524299797) (lf 1144030862041055278) (lf 64325524299797) (lf 64325524299797)) (node (lf 729111) (lf 7231889363602151653384) (lf 729111) (lf 729111)) (node (lf 70926621122617) (lf 1044928579018096682) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10134659219) (lf 113262784528448) (lf 10134659219) (lf 10134659219)) (node (lf 16845791403) (lf 927851480844189768) (lf 16845791403) (lf 16845791403)) (node (lf 6241820749) (lf 7674611223571009454092) (lf 6241820749) (lf 6241820749)) (node (lf 115457138711701987074490430) (lf 1098992666072973368) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 4093878293) (lf 954846689523925016) (lf 4093878293) (lf 4093878293)) (node (lf 7822338331541218279556) (lf 1062965520469164052) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6912794663) (lf 7674728318260832927758) (lf 6912794663) (lf 6912794663)) (lf 3293461)) (node (node (lf 127554490237064) (lf 927853678659469340) (lf 127554490237064) (lf 127554490237064)) (node (lf 130306960662733) (lf 140751649374264) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449976913) (lf 7010564478907416199204) (lf 7449976913) (lf 7449976913)) (lf 3440975)))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 25841409253391) (lf 86865713938462) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717199) (lf 950373883738456132) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315699) (lf 9002857874867945439268) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885804043) (lf 109962102112284) (lf 2885804043) (lf 2885804043)) (node (lf 1499191) (lf 1116991671688233012) (lf 1499191) (lf 1499191)) (node (lf 5973385289) (lf 8707745983091911983112) (lf 5973385289) (lf 5973385289)) (node (lf 8523833451) (lf 8707908131370195288106) (lf 8523833451) (lf 8523833451))) (node (node (lf 117108257235077) (lf 113262784675918) (lf 117108257235077) (lf 117108257235077)) (node (lf 16912982196) (lf 950363984107126792) (lf 16912982196) (lf 16912982196)) (node (lf 942183) (lf 7231970430594467725324) (lf 942183) (lf 942183)) (node (lf 8658083905) (lf 9002947960054632546364) (lf 8658083905) (lf 8658083905))) (node (node (lf 6509813785) (lf 86867861291036) (lf 6509813785) (lf 6509813785)) (node (lf 99135754527527676485877828) (lf 1071972720797663268) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16712016073) (lf 6936777493816350752788) (lf 16712016073) (lf 16712016073)) (lf 3162407))) (node (node (node (lf 4630683653) (lf 3457393) (lf 4630683653) (lf 4630683653)) (node (lf 12282405043) (lf 1144001175226941470) (lf 12282405043) (lf 12282405043)) (node (lf 6510223433) (lf 1153055659186454644) (lf 6510223433) (lf 6510223433)) (node (lf 139104933028053) (lf 9445777891021384646692) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9887797112474035109892) (lf 89620801388574) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 35737953558581) (lf 918844280247222336) (lf 35737953558581) (lf 35737953558581)) (node (lf 761931) (lf 6936615359831718608908) (lf 761931) (lf 761931)) (node (lf 114852675792889672121417788) (lf 8707709977384637136946) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10671546515) (lf 83567178907672) (lf 10671546515) (lf 10671546515)) (node (lf 139650796011678) (lf 950352989259120652) (lf 139650796011678) (lf 139650796011678)) (node (lf 1990819) (lf 9445777877827245113356) (lf 1990819) (lf 1990819)) (node (lf 17249059064) (lf 9003074065242245660740) (lf 17249059064) (lf 17249059064))) (node (node (lf 1466531) (lf 98960341893148) (lf 1466531) (lf 1466531)) (node (lf 13893214411) (lf 950367284923760682) (lf 13893214411) (lf 13893214411)) (node (lf 8389501035) (lf 9002857866071852417044) (lf 8389501035) (lf 8389501035)) (lf 3424567))) (node (node (node (lf 2617368583) (lf 3219847) (lf 2617368583) (lf 2617368583)) (node (lf 64325524299827) (lf 112155286831150) (lf 64325524299827) (lf 64325524299827)) (node (lf 102762974726246480931749908) (lf 6567779555349635563528) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523800631) (lf 8707709970787567370278) (lf 8523800631) (lf 8523800631))) (node (node (lf 113810124955783) (lf 98966986031156) (lf 113810124955783) (lf 113810124955783)) (node (lf 12819341483) (lf 116554675683392) (lf 12819341483) (lf 12819341483)) (node (lf 1728715) (lf 8560027917512914272268) (lf 1728715) (lf 1728715)) (node (lf 139104664395965) (lf 1044938474622779448) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 972861642219094152) (lf 83567179055128) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 97926681079912863791333380) (lf 1153044109549633548) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 8781415869095107444750) (lf 15638241477) (lf 15638241477)) (node (lf 3260681) (lf 9445831974898843418734) (lf 3260681) (lf 3260681))) (node (node (lf 15503646887) (lf 112155286831132) (lf 15503646887) (lf 15503646887)) (node (lf 100344827939109294114947084) (lf 1098994319501459506) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449731119) (lf 6567806592340562624548) (lf 7449731119) (lf 7449731119)) (lf 3260741))) (node (node (node (lf 10268778631) (lf 89620398735384) (lf 10268778631) (lf 10268778631)) (node (lf 103915996995749) (lf 819754092523339828) (lf 103915996995749) (lf 103915996995749)) (node (lf 1827033) (lf 6936777487219280986120) (lf 1827033) (lf 1827033)) (node (lf 113643749955258445950943288) (lf 7010609518202224869418) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013723795) (lf 10939531328) (lf 12013723795) (lf 12013723795)) (node (lf 1126004373065121946) (lf 954876377143345230) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 6241755165) (lf 9002776796880513089548) (lf 6241755165) (lf 6241755165)) (node (lf 141304358953151) (lf 1099008059235991608) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1302559) (lf 1143997876692058136) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 1004396186398179364) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 9445804900524521013262) (lf 16577847527) (lf 16577847527)) (lf 3440925)) (node (node (lf 10994736874783047434250) (lf 954876376337989660) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 130305886822541) (lf 1004410481660166204) (lf 130305886822541) (lf 130305886822541)) (node (lf 8657936489) (lf 9002812838871671652388) (lf 8657936489) (lf 8657936489)) (lf 3375445))))) (node (node (node (node (node (lf 155655) (lf 3539285) (lf 155655) (lf 155655)) (node (lf 7315218469) (lf 116554675683356) (lf 7315218469) (lf 7315218469)) (node (lf 8707854109071898132620) (lf 1062965523153518652) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657395038999380072) (lf 936838887815708708) (lf 1657395038999380072) (lf 1657395038999380072))) (node (node (lf 13490004103) (lf 1135014318682636312) (lf 13490004103) (lf 13490004103)) (node (lf 134702322573461) (lf 927840484519837748) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023635) (lf 1062924286098341896) (lf 2023635) (lf 2023635)) (node (lf 141303956283625) (lf 8781496949281563050026) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 46731190542357) (lf 138549404860480) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738221977629) (lf 1144030862041153620) (lf 35738221977629) (lf 35738221977629)) (node (lf 138553297895628) (lf 8707664920497642422284) (lf 138553297895628) (lf 138553297895628)) (node (lf 9445881518900173848766) (lf 8560145037491505184828) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 105014032031887) (lf 1116976278525444120) (lf 105014032031887) (lf 105014032031887)) (node (lf 15503843527) (lf 950362886474530852) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266164902) (lf 7674584206371291693076) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408159))) (node (node (node (lf 1597587) (lf 3342691) (lf 1597587) (lf 1597587)) (node (lf 34637770711055) (lf 819741997895434270) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092016033906830) (lf 1062965524495695952) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867061) (lf 7674728330355460833316) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10403045515) (lf 116559171977244) (lf 10403045515) (lf 10403045515)) (node (lf 93696104730989123407855638) (lf 927841584031465526) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288921) (lf 8781587002582412951560) (lf 6510288921) (lf 6510288921)) (node (lf 17114816755) (lf 9445804915917683802154) (lf 17114816755) (lf 17114816755))) (node (node (lf 954862087250813074) (lf 138549404860512) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35738356146207) (lf 1004417075240370184) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990885) (lf 9002857861673805905932) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 9445777904215524180028) (lf 8658067553) (lf 8658067553))) (node (node (lf 6510092313) (lf 100059182383132) (lf 6510092313) (lf 6510092313)) (node (lf 114912455598217) (lf 1153044111160246308) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 846758097833099284) (lf 16040960235) (lf 16040960235)) (lf 3162411))) (node (node (node (lf 13221568645) (lf 3277173) (lf 13221568645) (lf 13221568645)) (node (lf 12282388627) (lf 927828391100006430) (lf 12282388627) (lf 12282388627)) (node (lf 114912791199944) (lf 7674476113383164837896) (lf 114912791199944) (lf 114912791199944)) (node (lf 139104664461525) (lf 9445804912619148918820) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 43433863536651) (lf 107212987695134) (lf 43433863536651) (lf 43433863536651)) (node (lf 66524279136281) (lf 927853678659469376) (lf 66524279136281) (lf 66524279136281)) (node (lf 1007643) (lf 6936642381429482881036) (lf 1007643) (lf 1007643)) (node (lf 139105067245805) (lf 9002947954557074407474) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6715326495144419672198) (lf 83569326391320) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362575929) (lf 950362884863918092) (lf 4362575929) (lf 4362575929)) (node (lf 7852597349) (lf 9445831921022773657612) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 9445777915210640457808) (lf 3219847) (lf 3219847))) (node (node (lf 12148056197) (lf 98962489376796) (lf 12148056197) (lf 12148056197)) (node (lf 15772246155) (lf 1062972119015325738) (lf 15772246155) (lf 15772246155)) (node (lf 8389501005) (lf 9002947938064399990804) (lf 8389501005) (lf 8389501005)) (lf 3195197))) (node (node (node (lf 13355835527) (lf 3506557) (lf 13355835527) (lf 13355835527)) (node (lf 33538930286613) (lf 138546787123246) (lf 33538930286613) (lf 33538930286613)) (node (lf 9003002018649834406084) (lf 8560027915313891016712) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783987) (lf 801734195918815274) (lf 17114783987) (lf 17114783987))) (node (node (lf 14026924169) (lf 107214598307894) (lf 14026924169) (lf 14026924169)) (node (lf 12684976283) (lf 138546787385408) (lf 12684976283) (lf 12684976283)) (node (lf 2056347) (lf 747674507715854348) (lf 2056347) (lf 2056347)) (node (lf 9445872513899808129212) (lf 1098982770468175928) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10671579283) (lf 9150395792063801491480) (lf 10671579283) (lf 10671579283)) (node (lf 112713432342661) (lf 1062972117136277518) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 1152999578522812430) (lf 16443547845) (lf 16443547845)) (lf 3326221)) (node (node (lf 1368201) (lf 138546787123228) (lf 1368201) (lf 1368201)) (node (lf 114912724082829) (lf 122608163455032) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654017663206) (lf 8560054952304818077732) (lf 139654017663206) (lf 139654017663206)) (lf 3457353)))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 4093943821) (lf 136347495694364) (lf 4093943821) (lf 4093943821)) (node (lf 61028331806735) (lf 1098994320172548156) (lf 61028331806735) (lf 61028331806735)) (node (lf 1657395038865129552) (lf 1153011673150717988) (lf 1657395038865129552) (lf 1657395038865129552))) (node (node (lf 1253513) (lf 10939121692) (lf 1253513) (lf 1253513)) (node (lf 134702322458773) (lf 1135006070465888308) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826967) (lf 8560136001704948105224) (lf 1826967) (lf 1826967)) (node (lf 1153058410315284712) (lf 7674728333653995716650) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 83418980840614172431630340) (lf 109964249792584) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 68723839311901) (lf 9372081032898448162936) (lf 68723839311901) (lf 68723839311901)) (node (lf 778271) (lf 855760899175546892) (lf 778271) (lf 778271)) (node (lf 8658083965) (lf 8560172059089269456956) (lf 8658083965) (lf 8658083965))) (node (node (lf 999903581552459918) (lf 810734797835190300) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1646665) (lf 950367284521107492) (lf 1646665) (lf 1646665)) (node (lf 13282196222757368004680) (lf 6936723450620822208532) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3244321))) (node (node (node (lf 1409359877) (lf 3309929) (lf 1409359877) (lf 1409359877)) (node (lf 11142328850567594819598) (lf 900806791725056030) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5436465229) (lf 1062977070374420584) (lf 5436465229) (lf 5436465229)) (node (lf 112434528969722038816768052) (lf 8707800041680603316260) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13624500363) (lf 136350381572124) (lf 13624500363) (lf 13624500363)) (node (lf 100617327796375) (lf 1135007169977516086) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885013) (lf 8781713103371979554824) (lf 16711885013) (lf 16711885013)) (node (lf 2056427) (lf 1044932977064607794) (lf 2056427) (lf 2056427))) (node (node (lf 3691192343) (lf 139651063988320) (lf 3691192343) (lf 3691192343)) (node (lf 69823216672815) (lf 1153037512211431432) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990887) (lf 8707745985290935238668) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 9445804925813288452156) (lf 8658034753) (lf 8658034753))) (node (node (lf 303139) (lf 113254932529180) (lf 303139) (lf 303139)) (node (lf 7969930299079227113608) (lf 1044951123167608870) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846282987) (lf 1062930883168108564) (lf 16846282987) (lf 16846282987)) (lf 3457327))) (node (node (node (lf 11074183301) (lf 3408249) (lf 11074183301) (lf 11074183301)) (node (lf 1482805) (lf 1144001175227203614) (lf 1482805) (lf 1482805)) (node (lf 1990867) (lf 6272559592575707807752) (lf 1990867) (lf 1990867)) (node (lf 9298276040563618513076) (lf 8707628905994274553894) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9961593105863866925062) (lf 10939531310) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 66524816023577) (lf 1135019264605519936) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810635) (lf 6272631652368769122316) (lf 1810635) (lf 1810635)) (node (lf 141304224719069) (lf 9003074055346641010738) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 31337759285257) (lf 6641539518842936737816) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806492703664705601592) (lf 1044951121422778380) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315693637) (lf 6936714440123032567822) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 9445831958406169002064) (lf 3318163) (lf 3318163))) (node (node (lf 30239724199943) (lf 900819985864507420) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535388872717) (lf 1153044111562899498) (lf 44535388872717) (lf 44535388872717)) (node (lf 138554371817700) (lf 9003074038853966594068) (lf 138554371817700) (lf 138554371817700)) (lf 3440961))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 64325255864341) (lf 954876376337989678) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002017000365523092) (lf 7674593206973476683784) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9372063017957968363702) (lf 9445534699940041080874) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1712265) (lf 112161125400640) (lf 1712265) (lf 1712265)) (node (lf 12819194011) (lf 1144052852273938496) (lf 12819194011) (lf 12819194011)) (node (lf 6510321741) (lf 765688906225369100) (lf 6510321741) (lf 6510321741)) (node (lf 115457138711704186634747998) (lf 1098986069003108408) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1269899) (lf 900803493190172696) (lf 1269899) (lf 1269899)) (node (lf 117111747289221) (lf 950352989795991572) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 8707709957593427836942) (lf 7449944167) (lf 7449944167)) (lf 3178773)) (node (node (lf 1908901) (lf 954873077803057180) (lf 1908901) (lf 1908901)) (node (lf 121510062301381) (lf 129757338239032) (lf 121510062301381) (lf 121510062301381)) (node (lf 1144045712696983758) (lf 9445498667844487168036) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3490125)))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 1138823) (lf 1138823)) (node (lf 1351139265865924644) (lf 1144050653250650140) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 100949364644900102929432590) (lf 950367286265937982) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846332147) (lf 8560136017098110894116) (lf 16846332147) (lf 16846332147))) (node (node (lf 1138699) (lf 107214597963804) (lf 1138699) (lf 1138699)) (node (lf 1098977826827436180) (lf 9150503893848021368884) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798002143725928598) (lf 9445579717244617195528) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1153058410180968664) (lf 8707800044979138199594) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 117108257235091) (lf 1135019269370642508) (lf 117108257235091) (lf 117108257235091)) (node (lf 8389107741) (lf 950352988990685192) (lf 8389107741) (lf 8389107741)) (node (lf 8657838161) (lf 1098955282677432332) (lf 8657838161) (lf 8657838161)) (node (lf 70927023808609) (lf 8560226102284798001212) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 4362330141) (lf 918821190502694940) (lf 4362330141) (lf 4362330141)) (node (lf 57730333745221) (lf 1044957720103157796) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835899593) (lf 7674611227969055965204) (lf 136904835899593) (lf 136904835899593)) (lf 3260709))) (node (node (node (lf 2483134469) (lf 3375473) (lf 2483134469) (lf 2483134469)) (node (lf 11289650596080848748562) (lf 86867861569566) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 53331750395977) (lf 1153051261945249900) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664576213) (lf 8707908128071660404772) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5167489035) (lf 139648916504604) (lf 5167489035) (lf 5167489035)) (node (lf 1107989974220161174) (lf 1116992771199860790) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16711884953) (lf 9445831918823750402056) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672658419804) (lf 7231970451485188653106) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10671562903) (lf 83565970948120) (lf 10671562903) (lf 10671562903)) (node (lf 17114325175) (lf 950349690724188172) (lf 17114325175) (lf 17114325175)) (node (lf 1925315) (lf 9445669791436188024844) (lf 1925315) (lf 1925315)) (node (lf 141304291885304) (lf 8781587035567761784900) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 1351843) (lf 138546786975772) (lf 1351843) (lf 1351843)) (node (lf 8560262142083443753096) (lf 950362886877184042) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15772246187) (lf 7231970434992514236436) (lf 15772246187) (lf 15772246187)) (lf 3506485))) (node (node (node (lf 1105927) (lf 3506553) (lf 1105927) (lf 1105927)) (node (lf 64325255864371) (lf 100059853537326) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632900) (lf 8781316786604770230280) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298276040562678857908) (lf 7231970444888118886438) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 13892706439) (lf 819754099167117364) (lf 13892706439) (lf 13892706439)) (node (lf 11511308769138242404376) (lf 1117005965339246656) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1827019) (lf 7010501415318493364236) (lf 1827019) (lf 1827019)) (node (lf 141304224522429) (lf 855787287454646328) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 84122707067016) (lf 711652310450946072) (lf 84122707067016) (lf 84122707067016)) (node (lf 1663171) (lf 1071979316256817164) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 6936723447322287325198) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 9003083094431732973676) (lf 3178761) (lf 3178761))) (node (node (lf 10847144907794593103878) (lf 1116992771199516700) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100344827939109294114947140) (lf 950373882530496562) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 6936723459416915230756) (lf 1957999) (lf 1957999)) (lf 3178821))) (node (node (node (lf 9740205143286557491204) (lf 107212584484888) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 64324987297813) (lf 136347495694382) (lf 64324987297813) (lf 64324987297813)) (node (lf 974919) (lf 7674611221371986198536) (lf 974919) (lf 974919)) (node (lf 66528306077753) (lf 1062942977796014122) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10403094675) (lf 116559171977280) (lf 10403094675) (lf 10403094675)) (node (lf 855787295240175770) (lf 927853679867445324) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 8389369941) (lf 8560054939110678544396) (lf 8389369941) (lf 8389369941)) (node (lf 115457101795695841518534718) (lf 1153035862406725688) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 4093878285) (lf 83569326686232) (lf 4093878285) (lf 4093878285)) (node (lf 8412634141899923931268) (lf 1153037513016737812) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 8560226076996030562318) (lf 16040927463) (lf 16040927463)) (lf 3326229)) (node (node (lf 1400875) (lf 954875276826345500) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 140752454680632) (lf 130306155323533) (lf 130306155323533)) (node (lf 8657952873) (lf 7231925407792333471780) (lf 8657952873) (lf 8657952873)) (lf 3457359)))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 61026049810471) (lf 86867861422110) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125297862) (lf 1044951125180874820) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224480056519836713138) (lf 9445579732637779984420) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9597722763) (lf 109964249595932) (lf 9597722763) (lf 9597722763)) (node (lf 31339772796967) (lf 1135006070466150452) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901717) (lf 8781532959386884407304) (lf 8120901717) (lf 8120901717)) (node (lf 17114833147) (lf 9445777894319919530026) (lf 17114833147) (lf 17114833147))) (node (node (lf 117110136316053) (lf 116559172075604) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564735) (lf 950367282642059272) (lf 1564735) (lf 1564735)) (node (lf 942147) (lf 7674692288364302270476) (lf 942147) (lf 942147)) (node (lf 70927023611969) (lf 9445669817824467091516) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 6510092319) (lf 1116979577059786780) (lf 6510092319) (lf 6510092319)) (node (lf 99135754527527676485877768) (lf 1071979317867429924) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1117020816129425608) (lf 7674647256766074994708) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3211559))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 133602945179827) (lf 7600959365160463040542) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912858317001) (lf 1153055659991761012) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104933028021) (lf 8781713118765142343716) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13758472331) (lf 107212987432990) (lf 13758472331) (lf 13758472331)) (node (lf 31339772813337) (lf 927851479636181056) (lf 31339772813337) (lf 31339772813337)) (node (lf 1007709) (lf 8707502790911056789516) (lf 1007709) (lf 1007709)) (node (lf 114852675792886373586534460) (lf 9002857882564526833714) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12282159251) (lf 900803493189877784) (lf 12282159251) (lf 12282159251)) (node (lf 35738356260921) (lf 1004396184787566604) (lf 35738356260921) (lf 35738356260921)) (node (lf 1597603) (lf 8781713105571002810380) (lf 1597603) (lf 1597603)) (node (lf 17249042680) (lf 9445795923012080205892) (lf 17249042680) (lf 17249042680))) (node (node (lf 1351717) (lf 900818886352863260) (lf 1351717) (lf 1351717)) (node (lf 15772262603) (lf 950373881993625642) (lf 15772262603) (lf 15772262603)) (node (lf 8389501029) (lf 9445579723841686962196) (lf 8389501029) (lf 8389501029)) (lf 3522871))) (node (node (node (lf 9597689991) (lf 3375485) (lf 9597689991) (lf 9597689991)) (node (lf 29140480991253) (lf 113254932676654) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307415701) (lf 738665109437841416) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130803) (lf 8781496947082539794470) (lf 16712130803) (lf 16712130803))) (node (node (lf 927828394254614662) (lf 100066497396790) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12819341467) (lf 1117009263874179136) (lf 12819341467) (lf 12819341467)) (node (lf 2056403) (lf 8707601870102859120652) (lf 2056403) (lf 2056403)) (node (lf 139104127525053) (lf 1062952873400696888) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 118757524684936) (lf 83569326538776) (lf 118757524684936) (lf 118757524684936)) (node (lf 97926681115941660810297348) (lf 950349690858405902) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 846754799298215950) (lf 15638241445) (lf 15638241445)) (lf 3293449)) (node (node (lf 15503515783) (lf 113254932676636) (lf 15503515783) (lf 15503515783)) (node (lf 100344827939107644646129676) (lf 1099000916571226162) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826438094895) (lf 765702100364902436) (lf 69826438094895) (lf 69826438094895)) (lf 3293509))) (node (node (node (lf 1122439) (lf 107212584779800) (lf 1122439) (lf 1122439)) (node (lf 103915996995733) (lf 7527091336166825705524) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777863) (lf 7674647250169005228040) (lf 1777863) (lf 1777863)) (node (lf 113643749955258445950812216) (lf 7231970447087142141994) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12013756563) (lf 6442999872) (lf 12013756563) (lf 12013756563)) (node (lf 1126003272882405530) (lf 9371900865823608832078) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 8389369885) (lf 9445498654650347634700) (lf 8389369885) (lf 8389369885)) (node (lf 141304358887615) (lf 1153051255569743928) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 4228112399) (lf 900803494800850968) (lf 4228112399) (lf 4228112399)) (node (lf 5302198343) (lf 950357388916310052) (lf 5302198343) (lf 5302198343)) (node (lf 16040911047) (lf 6272631656766815633428) (lf 16040911047) (lf 16040911047)) (lf 3473693)) (node (node (lf 15771984011) (lf 113256140750876) (lf 15771984011) (lf 15771984011)) (node (lf 130306960629901) (lf 950373883201585212) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315726417) (lf 9445534696641506197540) (lf 7315726417) (lf 7315726417)) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p32428 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8042d98ca6821f3eac11b4057801232a40878ca505a6323402b820b18ed015e0048ca9021e0b4c646856918de06c42a68c53190a06dc19f81cb03de0a146518c7f01e60a7c02b80970152028c6268c4700ba00d41db879f0e8e1d143d9800b0a3e08ea02bcc5318fe03cc2b881b116462c9c10085370b6e16cc1778ca7046e1ecc3a3879f03aa0edc1158057189a00a408084930312107c06f433f994a012c10a8c4685a732942b481b70516072c0258c47041a0b7463b410f801232a40878c8d05160a9636d831c821f00246548569036e2c8c593810f18ee044e0048ca9036e15a41048c470096072c1428c7f18de06c4642829f0a9a314c07982370f661d1c3cf81ef194615c40898f9e85471ec442d87c0821f16b42e782010db21b1c1778f92801331bc087800903de328a004cfad18fe32141508c9905b632340d8857100121ac435a8ca50aca173c2d085a70b5a329c63b821f0226313404e8f9b0f3e1d1c3d481fc822703841048c46801332142b886770a8e3eb463f82a119320b6c2a68c530012163c1c782d30c62210c3a1879d190a19dc2a3854d18a615c4004858f071e0b4c31888490e9e1dd4423874b0fba0a9415182a10c42044c1a4833f19350d261a980530ad60dda19fc54d18a60e3c1698547164a2c841a88359007a0e5c1c8836108f220343a987f510de0cfc2e28ca4867f20cc41185710a8e06c459285650ba216842d385ad0a42329c63b8c9f0c2217dc7cd86f10bc20eec20941138a9a314c1e5811319360d4401e83608227323464282a1193215346298b2306a6014c2b583790a0211ac257833f194a0ff4623803502f23d84089433f8bfa17c46558ca706331bfc39e42d388a6115464d827d86a6014c2b583788013321433b8547054232647d68c7f0a9a314c0db882b0e8e1d8c3b887c7108a18c4229845519360d4c029856b06f6072c13e8c8d0012329410582eb18ed002664683cb07fa311c0bc8319191a05e401a8c850586043400480bc821f31bc2a68c53190a07bc65185470cee15c4087845308aa326c1a980530ad60de41c7858f105a1d2c3e2862c821f31bc0f78ca30ae2321433b85471f5a31fc31081b10a9a314c0db8b231f66326c1a980530ad6072c13e8c8d1f6a163c1c7837906ee1404235847f090212bc19f82d30f821f0c3a187470f3a1dc41db8001000e043a19fcc8d06a631bc6518571190a19dc2a3862103622c9c1a4833f0e7e1cf464c86b10df21bfc31886e9194e161c42183e91ed21d0c20f823f0f3a2acc2ee81d49f6b19dc2a381b1105220ac41687430e8e1d2c3ce8771108a1f141db863105a60004003830f02213ece2a68c53007a0d641a881ef194615c464286770a8e06c47d987430f3a075431687c30e8e1f64422835f1f6a18c2316c62d19093ed63588fb50b8632927dac5650b9e169c2d68c9e9f670d442a387d710860d8431883cb0b821ac42e98ca4821f3d8408747a790b61e9a7d8c5ad0ba13ebe10a8ca49f5b321414f81b10c26153462980f304761ec43a187c103de328c33b862d9ec20b522a6cc85036e013c2a68ca50aca072c0f181ef049e0a0c1478c6f194631fc65481b10ae20a7c2a386130c5a1ac42e785a70b5a329c63b821f03aa08e47d5c79f14ff21743d9454d94fe093c1448283051e323463f8ca90d6a1534316c613036a18b46424a7f94fe311c0278c85036e072c293855f0ad2078c6518ca918de3eac63b8fad04ae31fc07c8cd90252048c09d84b102bd3eb62b880e1189a027410e805d1f36269452987a1032e1d243b580ca9f5706dc7af8a7f188e2a5e051820094ff16ec02781b70166083463b8fad03963e8c2af856b0ad2078c10a8c9b080a32341ea82e3195232146518677152e31bc63f829f1f5629fa7d6c289042a3232316c1e303de31bc651829f0cee18b442187430f3a1ec41db800704753eae33282b909061a4a205c0170401101620584cf08093ea625a83b49f4b1d943edc84b0fb53e8e7d28c531f4632127d3c2e319193e8e13382551f453e9602781cb0ad23214654826904ae3e8e6468fa185c631fa7cfcf9b18993e766268ca70bab02a42d982008ba7174c29285d49f3706cc02e821d03ad1e1643587849f3315742cf4f978ac61b821a4cc8d19560d246424f9580b615c40eb4f93815e13a27c8c85110a61f3a3f3c83f0fcd327e7c8821f194e0e4c64f4f9198ee0e4c63a4f718a223dc21d4c3a90746125a7c7c5b30bd116d62da82009f1b1abc35685409f173db40c98f8982d200a21dbc57103b10ec61db847f07613e1e1a984650ace0dea7c2c6fd0e793e0e2d885af09d13e0625a815c9eff12d40af4f7d902e3dee43187fe9ef305a40584f779002214c3be43d987760f627bac3c5084d1fe60db81b903e91d563aa87f89ee714441c083bd087e10827b8c38108493dbe35587048bdb1a9437445eb8bda14b42f542f9896e057a0b0c5b709d1055e0b0848302ad0bde17c84e705ed3db609e816703253dae2ad859e9ed317242e585409ecf05ac0c64f658922120404a83b29ec70d4421e843b06b92a0e25582c70cfd25b62fc85f51e41259e4b38a83155a0afc546496792f225b415e896695070b241618a829ec3314c0a68c848143028405284e89ebf14e4292804f0395336607c824c988b336401b80311889336666c802d18c5) (ReplayFast.packedGroup 6 0x415e26984e70dd11f9642987e48f071f543c15055826e02440ac486990d6143443486f0a0a718fc34850518cca1a52827c63f0d1d3f5e30284110b763f5a7f1c5150702110c7f1504d8cb61a02235c4b108d52c9e28a833b164d119e060802888b3112422c436988ce3f741b485d09fdf12bc7f74fd39fa618b2825c7350e9b1984348400b8016204c3a64cab866e32aa235c64b08d541260b79047878213a2629c51318a541161d790438926056281ed03d10a9201640f88048fe321ac3f850418d4a0c6c31f86e49f9b1a9418d8fcc80af06ec02b4fef88963fba23ac47508e60aa281fc449093e042c31484f908b53f762258fdc98ff112c63f503d8c1a20f641f883ca077120c24a8690a07314143704cab847a32aa81bc36908cd40d628987350cc21c0a375c44b0a06192c37545d58cda17547f24c9f8672144c64f4fef8c7a3fba819c515193d3d9e28a8f6688d7112c281846aa05f04dc28a818b02be056c068902ea0631414373502f822a404a3d7c83f0f5d40b6225846a90c319fc15ac2b510c140ae7d787cc8bab1aac19b816b204a175417e5029a02a19fa813c121023200a2812c515028605ac0c95023877a13a2810c11700511ffe27b87fe856b218c42742b38566125415a47ff8d361964224849f0c4a1ffa1cfc39f0cf5407e09d901d8962056a80dc4490c4a116a629c33718a5406619b8fbca02f02447bf47ff88b61ffc4028863103e213c43688670cf61bbc2f886b6a02b3dec4275013811201f401450118c5219fa7d5c5151f55403e32c8ca8a01b1a6c7db47bb90d61eea805cfc1109940261bf880990d6202423c50078cce19ac2a047d38faa1f4a802c8710fef20fc3fb50038c96140c3725001893e13fc22486250d7605d422d4fff8a2a0ce47b3446b823e11aa7fec4a91ff716343404fc98a1a0ccc7e44ff9894610f428c4ff781b23dca7fac44f09d13fce0508028873f11dc1cf4ff18cca1a427f7c50308d51ef642987bc9fdb198c32f85409fd7218c43086bc9fd31a943724f619ec221a27f3c0490246007c06146a7889e1a9c30f4fe58a261aac19c87089fc703642104fe1889614042354fdf889611aa7eec36308cd3f6e22083bd08053f662ac85ce9faf0ee42044fd58896119a40ec81f10393f4e2828fd18b4e2c827e7c6350c8615027e6c23d05f53f2e25b815a9f93176c3794fc7896e3e827e2c16901a2062a3dfc7d50f7d3f0e40a8fc190d621a27dfc66502863ef611e82b69f77143432e83250de13ee60b585151ece0bec09e814304993ede286865d06621bc27dac65d064a32a27d9c38107693ebe43188609f5b2194400845a8fc71ffc43187e29003214c4004fab866a050c7b34ca98a1a1a6c3898ca90de23e9e430886310d93e8e2bb87009f4304ec0ad4f9f9f0615027cec6330c7615023c6c81f0f191dee431877a9f0f207440f88569ec321ac3e54cab827619b415b4ca98e26328e34d86ba993f04dc7b34c9b8c8a3266257869098ff14041b184688f3b01d42c2c79d10b61d5a2c1c5850b06125a637c5b30bcd314e3558b278cda1c0a592c04901852c862ac85d084530a842b98228956716042f348498b02211e2bb81f4867f0cfc0048c6505d60b6c63b820319190cfe0de800918ca0cfc6238849108e3232424c849067e311c64c82e318ee08840708c4c90930cfc6238c99190a2c9c4248c8d05ca03840c78c4d152f0d0c528c17f1439212619f8c47037a002463288478422080c6528c770b5a2a5a421c4b702b9102e2c085b308160782419c6610d2520b62bb85e6904f12cc2ce8692845306bc11481d4901b02a410047458092030c3a2831c87d713a405083eb01851f7e40987de867f00246328205041e0cfa3fac51f0f251f7606187c787da0ffc27447c387060ed23d9c98f127206744e347b181f21ea602481228f430e14014446188c204a23c8c4ad092d1dd6028846502511a5e0288f868d1f1a3c24086968ee3169c2e7476382de05b4014475390ba1d8a3a8c5050dc91d3e29a85e68e831d04005474b8aee15323a4c2a114a108e60d8829f04711d1e2b285ce8e8b1b7c36580a086f70d4c1fe837a8e870d442a9845506c11be60db804f0512072a375c4ad08d51b8e1fc83e909d11ad642d87b08c63138c203462d8dc61344375461186a60dea2f0c06b092d153637f85e68a3f216c3ce43b78e921e821cbc5210ea2209a1c8c8350f210cfe7d38c7685a716a42d584e88313051415d4113836e15a430c81cb00220932087c6d10d0e193a004c1b7190a15346298009049e09547d1826704de31fc63b8c8d1952078c0f78619036615a46378ca3039615c4008804b049a311c16d829d1932044c0ea81890f3e21743d4400983c6002202bc5ad040100262a68c53190a06dc63781b1001232a42b4805719320a840878c8d0516072c0f7804b1946311c2b8811303aa1e7c3a387a90f66062463b8fa101e608da0c4c09b03fa16842d18ca50db6173a089c21b05a631da087c11318ee0624623833f18de321402b8c990542002465485690362153462981b7001e02a40e58c4d03de0a1402e8ca318fe0edc079810e867f06dc10085ad1f5d0b4e11482271f3906266378c8500ae32641508009195215a40d8854d18a606dc02580a3039607bc1428ca318fe15c407982370f661d1c3cf81d50452)) (q (ReplayFast.packedGroup 6 0x457e312867ea2bb092411e8654a2b7176c37a51598ab218b27d6c69b1f591d1e2d68746a2af43a420a5155814608028a9c35709d13f360b58fcca2a3012c0e5459b8b2a166c2a0514f8b4e1502407c80f0fbe0d728a6c59b06ca0eb28a5c6ab05f5452634d86590d6e19ec2f886eea28f167434a51458bca178c2a051438ac60dda8a0c16901b6062a87ccfc121f21bcc062831f032144fe1c684968fd31fa41ee513d88ae405680a867a90af19ec23cc47910ad44ee1e084088c2f185c3275139858219fa89bc6ab0e1144d624883b4a267110c898c381083d44be09d815ea25b3f143ff512b9ed2416c3704083810604e40ac51298a023f84234862106b23f5a893c4c507b944960488156a2470eec26451218cbe187a88fc04d06e944762728406a237013488cc56706f1445e1bf8f8aa16f13b424d843706b642da88ac0d70051444e1bc8563080d444603281e0a21f1a9418d86e8a21b023c0ab510b8e6a1a7c884c6610e010e7e1cf810300de055a883c08f02bd4416124861ea08711fc82150ad8cba42b2881c5990a810e7e3f28811073d44062b58610a1ff12540af50fd8fee206a87dc13702bd43e67e087f10d3617643778477082943de1ac86211fa943d619d818ca05340a422d50f3809a0dda878c4e3081143be1ee87ed0efd43b619c90eb8d561c0a874c7f70f15439e82d84e8a1cb176c37950e3a1be0eca870c59d0d1d437e2488694a1bb3da41df8400847f19a411f861ea1b71314377506389560b3483150d98d36196437750d785ea13a2405c449076a0ec41be835910163dec22b50d5803e048a869c6ab09d143462d98200a19f3e0c20e83c8a09b0b1c82650cd87021082865d05b0dc943261e08402a18f011c1ba439f8c4a16341cf50c58906064a861c5610b9d43061df84e8a17f027c061413f828a04fa83dcfdd06c641ea7becf7d08ad42f604984b30b3a420a1ebc35b08b20f5c85dc7ed100542e60a58c86a13313b43149098a16f11647bd88170a111f8e27a835b0fc6116285ac4110c0a1d563aa8840a16703dc0c550b1827a00a2857c659215b1a6c37850ab82d6062a854c4b30b3a429e42e83b2a14b162434950a38ace0dda850c70b0d1d427e06280f0a13b0ef420f46578bba1052328c6570a4e194284dc4ed0e46189484cc509212f3df422d5095827a0402849c58103c142467c185e88e0b1a7c3824ffb8e5a3fea005c00b101d0cfe19f80090525423e2ae83768313076c0c4508d8146030a7ebcfd70cf5422e2e086048e831d043b7507380a615ac0e550718d3e1c0a7ebc47707393f2634f87009f170eec208486b8506079415c48638b3a0ed442ec4910d25216e26286bc90a701441bb4851877a1082425c5db065e1bd2422c3e509d120fe2ce83b0906b1a6c7e448318aba0dca412c043008e11a21b6c36d1fa9208e2b085630d1a12441d6413f827e00a23f4c7f10fd1207e2858fd68fff12c4838436988960da23eac5a70ba11bde28a8f8a8a331c543ff440b84ea41ca11dc1bb0815074e0d881d2836b06d411d4237836a08da0ebc1b103ad07560d881d483fb06cc0fe435d86a20d721afc35106bd0d861a883608827142c209445b8892116a22bc44908ad1176224845c8a13142428c46f18a1a1bc20c0c50f03011bce28686f28ddf143437744198a1a1bda20bc50b0831105628584168823142c20841c58a1610520d7c1af03891ee63ea87b888f3207c23c4781903e1e023adc84b0eb5204e42e88448fb321743ec479590ba1e523f6c83f0fd9204642988508fd7218c3f547b590c61ed23d6c8630f59132643584c88f931f2441847e18f921f823b6c8130ed91d7e409875e8f8b20d43e24773906a1dca290c85b0a411d0642d87408ed3216c3b4452190461482407c8250a41132640884c888f3203c23c480b901611e282ac57103b306c40ec4ff98a123fe2087c55b021d3f7625685011fb91bd628686f49507196c54150378a0640da7d1c5131f45414625b90508e8712d482a403d807a1d0a406c1bb1019044e14281128b6b06ec2da4f6f8a263dba7bac5111ee9072e0db81ca86e70d4c1b9437986a60de230fc44f0c3d0406228810083c306e40f0446f889611ba234c44b08d111b6225846c87930d5c1e4437586a60dd21bbc35306ed10862888420871b0d541c6420183760802211c5110845107e288841e884b144421244278a22109a384c5130e111c0628987008e0b144c3824c6580123192126c1bd049933660de8cd8a11304ec17c41918a2a06420c5c5150315063628a818c8e07144c38147078a261c1a812c335204940d634f90348d4f199c3534f6d8a2a3db2843c13502b1064e28a8192a10b10ec2e08f4aa1070e0422183b4a1030eec1eb507f877a101a83ecfc50051063e28a818ea017402c33f507b8d9a101283cc445075d40de2258647206d3e8e3358fa2a0ef12540ad50758a220e0424b507384de09dc700507182b6057c08b90129f8b14547e2506f86b20eba836c33502860ada7d6c62b1f5941ae04881371efd1fbe40f87ee9f5b112427f83151f5941a640288669f5b1aec0858fac8fc71f8c1ce506781a20354014506589260ed2831c6590e1a1a6c27f83150c4e218435d501f823e407a7c8cf91069d418621e860ca0bf1f4c1a7505d9ec20d3a82dc6a30d42150282cc4410801) (ReplayFast.packedGroup 6 0x2fa69209232978f1234289847d0d9a49fa5dac5130a2a1c4c3958a13168b065c5274345968a0d149398bf8868b0d145f4834d18350d161a1834517ed2cfe5da8b3f040e2d4a5dac20504262f1a5becb3916fa08345cd4b4597f21234289848f0a2a0cf411e82b905ba0c6c9388b45176a078c5d34bb597f2123423e834d246e49bc5c24b45a5060d345a2820517694a0e5e7820516b92fe6911928316922e2493b820517722f9c1a68343182a2fe493886cd05d60a4a4abc1a1034a255a941d223068e2d141078b84a4474a0c5f3834317f2144c28a9222a507144c28a8341068e2fa4911c1e324460cf2940c213186d49fe349873ca4ef49dc109820f181149f63cc875f00e149ee03a875f0f3149e629685d0a4ef2e2410a8b9aa4eb136426586e924e149ce18d92718a261cea937c28b0d212cd60bb81751669496e92d851524de29340d18958a4df06540cc8988a4db29340ca8988a4d7145492a9263a4c628da934c90124cf22fc0cc889aa4cb278c0ce893ca4ab06540cc8976a46f144c91b92550e561c4c585526383462542930ca630332287292fcae7147649760cc89e6a4b714544a589a1033a284292cc9e724af068c4bd5223891a123c15d82b905d6488a92ac51324aa48dc587871f161149562898aef15ce1c5c57552538486187a928c5dd1409493e195833114ad49360d189a8a497068c4ae5249926e144428a8943019224d2923c05900e1491628f92308feb1fd49185243891e145423e8993146e068c883895092ab144c28a81a512aa293c2ef8a1ea483144c366873aa47f28e491ec19915c948ee02d922a961b1ccc38e8729161948e602d81d8a46f144c38c92358e621c94586523389b2144c265873b0e7a18fc374523180ba08ac91552238a261454911833c92ab1444247851508fa291c0d1910712a948be28885130bd548b60a88070a45715cc0eb522995d2489e0cc89e8a44b01742b881d6a447136c26c823d05fd488625b8694a43f099c1358e1ca307054c8c14fa580720d747d280bc80d701ac0328420a43b16b4406521b8b4e160420d85e8a43301d490bc7e10ec148562ef86f288270dfc2188412a427196438a86ee8563125438087030b020ac40f052118c320932907d20f04d609546fd520f9c16097c7584af188762bc2906c42f08662bca578c435087a2bc2842c7272109482e25785030c7a3f5206dc0db1ef142be38690aea1cf141487343ab875615740238378a14f12cc85352098ab215843465207894610c4284520581ee029c0145203894648062788508a3ff25bc7ee8970a3fb01948da51fba1fa10428fcc87110e61fdc40e841108e21422044c4b1011204740ac51f7894610f409551f58b321a4a8f9c61304710dde023855d07560dda8f8c5ad23df15942e851ed8096030a8f5c58d113d47a641e881aa3cf140c2828610a3cb37d40bf8d4aa3c7158c2b3862ca3c316cc8aa4e698a0a172c3734ceda3c2478c734820f19d9478e10182051a0547866ee8df3041233428efc4910902110c1d651dda3ba38541028d1ea3bb08241018cda9f2f3a0467a820f1bc93b167628f9719e2081c66a4f97841a3e5a762cd231c3208147424cdf99be08241078de899bf33e41018cde9a0b3ae468282151d89476e1068f18a3b303840768420a3af003c00f8124a3ab003400c8124a3a7129421d91caa3a347448e98e8d041234aa8e9c20b042a33ca8e8cf091cfa083468d51cf8392192414951cd8036007480351cb8e5a459a8e4c62923913e5e1098de09bab375472991a119cd191e28186471f2e3f528e4d03f0216201c3dc827a9cd709846e94c1198221a02683ce6b2392081c1028d06a39337ec1068cd09cd739ac6ee821319d93b3600f81289b37366c7668dfd04de3602766c26d04d6368a6cdceb31b3609dc6f84eaf9d5e3ad476a86771d993abe8e48ecb0cea3aba8e4c6790ce63aca8e3c0490251471627e80bb02f544462c09110a387014401451c189de14228dfc4ef087614228dec4ef086e142206ec0dd01b600a28ddc04f00a611a28dcc5310a6e17a28dbc5250bd146d60f0866b0b021c22260c4c1082146ce2628410a35f3f548d78fdea3633f7c7ea80f9235f014409147bf8f7e1fea8d6c3c5005131fe2568c7ea35716ac1e451a98a5a167a8d3c049009a11a2833d19120cd46962cd859ea0cf419c7c4d1910322063c0a08f88a347022c03f8028a343012c8b9519f89c610028cec16b031d466e24184930765466622283b0a32f0e248cac0d70841464e29a8652a323059c09e818ca31f0974153509582ce425215ac67f056a1afa8c6c75f105d462e0b384e8a31310b4858c3bb03892bfe0a090b094eb2bfc2ee8a7488f311e434050098a1640228c3c5350ba1455e064915703011ede22d87b704f146162e386bca30703d40a35181809e45fe2b481caa2fb0144308517b8dea3f0c28451798af615e424b517789da116a8bac49b094212744bf51598ab64562095c12b0a1145ce2b281caa2e303640c5516f89da40a28b6c62909ea40a28b5c35b08b141a68348ca2a2d3189c805c69b20161bc28b3c67f18233e1c2844bd5a2ce30445c4826117a9459e8b38bdf04e62e028b3c25d04b22e8a8b2c49f0c4a13dc81447b7900a1eda8b1c09510d304ec7bf412b90d22052093c12b0022049a8b0d0fd0829))) (q (q (ReplayFast.packedGroup 6 0x189c18492b5269a065c0cf8a12a69b067c99f8671032e4d0c4ea83230612189c16585c120554cfe0cf933ea69716342548811073a11dc7fe44578872115a9a4c19b128d4d1e1ac83b0a68b284c9a1c73f18a54d0607c8300a67f065c5084961858a0b2c1678960a67b0d6c2c68f3a88af13d41ad858d08ad4cee18492cca67310a483753378cda0cdc89b53358ac60dca22bc4a908ad4cce09d8a80a27b0e0422192b88c93192431c85409faf127c89e47e7876e1d9222bc45710063dec3f3884f1fad4cc62db83c8a65f0cac857532d8b1a4132995c5230bd11e861aa87a094fb0b341638a7ca6530d641ed53278b760f6a87bc4f50b1a45ac3f18f7b08ee213c7fe46838ea61d621cec8110fca1a0c87b839ca64b17141ee53238cda1c0233fc65b058a19fa990c5590b3d4c7e195832315754c767ca805b0f3901fe03f8028a4670bfc91982fca637110c7b853198b1a10e430652cf885e0324967407f827e076c03f80d7071201b2874c42f0192060487492cea62f16242c68ac3088612b41c0931581260ed2989c53d0c9d4c4677182711c194c3e8cd81588cdf14c429d866f25914c3629585330b3d45e68bc859ea51314c41aa853706ae4a22985c49f20514c2609d82baa60f2e9c5bc825f17c544060299100a60b15847d85303809e45ca8c3c52b0a72174285cc3850f210f86293918687b70f6c25e83e098ab315485c53018902120c15c508f874a423a97fc0f905f54bf624f901aa5f7147c0e952f98ac616ac2e652db8906120415c92bb25b54bde29285350c9931560a6815118a94bd62b3804d0c214bce1298da0a5e311f427452ef8ac2158c23752ed8a4e14d42e650b9a17236ba975c3bb085a177c974d1f90de94b9e1c283b4a5cb10b48e052e39ef6406a970c0d3222945a632c9168a5bf1a7c37352dd88fe01b296dc1db00513df625284ef0c523df296cc6251ef94b5e78f8e9b04163d2a96ac69b025545f62b1917ca5a70e0492451398cb644e27bec43706b63df42844f938a261aac7c982fca32714948c94291836e0a421b4c4ad06d11aee18486270d7540ae1a7902b0d714b462ee92cf0eaa182a967c5dd2161449e25f9126a59b189c2e086b8a5973a8c79582031c81356e6b78d510406356a964c355089a125a963c5c50c154b16446819f1159421e2588117210d4b0e455819f111504061208100a58311ec2448158820304d408052bf88f612240ad5077890241da95ec13900d94aee0de81b9057130ce09d8c3302bd4ae61da83af2023157430848a9893e4042453c8a7115200a244bc897112a00a203dc11f221901e603c800100f519f633e84730d054ade09d9106a56b19641958ca8a19b110c86646678cda199c12652b38bb210bc305529d89ea45aa7fdc4a31ff5433e26790cea133129484c47e3893a1f8a411c559104549560cb9254a49f0ccc927520d886a48328f9c25723e5212e32e884aa48704f40c5521f84de487a41ac70f10694136255904ca483144c94e518389da490a881c56724810ac634d910280d301a4158406180c2460a06dc3c501b547b605191eca1eb050c87a4fcd866a3f3230dc61b0a6a14bc2f4861d0e114ac62868518a3030a3c8c05037895a40da957c6a5255b0c6c80152ab84861a9a8d9c5d923661bca378c6590de146b62128423071246b2954cff9087a206c41e860e8f23112c3c852a788620dfc20852a589d2433e05590cea03319b480c48618cb2218465152a385360a4430c864ca54305ac28a86a50a0a13a294fc13702be3f14809529d889a0d5425b929b8cc2125a949c35306aa12b494952998c7e18b25edcbdb253209a41398e0aa5333b7c795826d1c3130ce24082b897b73bf472082651e552e6e5ed8b9b04c230ca94bc48d09d14a564368faf19454a4e04983aea4e31114938529186a614ec29484b108d23f5408f864ea51f054c24b528d9b3636cc1298d8aa517123c0af52898bce109a8e9c4ef23a547768cd8f7e9f2f47747cb528783e6055a93bc1bf1d8a084466f42ef85de13a2938c35306aa024425a83ae926349c4398871f126149c648287171215496e938871b0e66150492d9276a50b12dc22683550cca04ec24b5277920a242c93a8513089a19841aa84b7092e04dc933527590fe068c44d527382860aea938c54124b62494480871d125e19842898901089a0d5493884b7092e04dc91b5271910a0684456526f8c7e12dc8255237a46e22b2935c1ef0d1d496e396872f1201492606983c50841490e24d8508a48311941bc51038e263eea35fc59322051ae635c84bf0d7d489e2e1860aa137129484d5223815243427e1c5091f861bca1bdc04d0ac60dea61dcb9317832f041018c0097d3489c51e4be78a2214545cfc00d001e037a46ac517128d234e46988d50a812d5e5ab820f173d2ed60f081f4868b0d145a9c48f08fa441a59cd27716922ce41088b5292ab14d41004345868a49ac9329242868b25545f38be912aa2ed45f3834524ea0a4c11e84db09b2144c28a833d05fa2f1e0518056976b25549114b69978e49c2598c1bd03760bfa4aad27306360d142888513091e11f407580e102be496c5da8bf716622da40a885eb249230ec0cb8954a46f065c4634f9583623e52919c23d0679306e247847d02b12fe600980c297cf2f9c1a5834717ed2f9e5f3834d1829) (ReplayFast.packedGroup 6 0xef48cb50f7887a10ec55e47f9a61a1fe2857c5630c2141be03f9264a03712c4041846906de00a242cc0f9009e04a203fc19700fd1efe7d193211ed61b82191c2c5059e25aa03fd169033e0ad43df858d00fe271c165901b13aa196c1918ffd10b21f4c28c834ea037271c16592b7096226cc50383270c5214649ab407f8b1a22ac45684a90a1e11ac886808d022a281c081844900fe2754098865b058a11e487b837d06fe27e44ff8441077a492427ad115084101fe2c688ab115a12a495b847f1366406c9b889ff00fe418406989f91eea13d48b585d7100620f498c5061a69201fa80dc8ab115a10a421989ff249201fa800c05122053f5e0ed806c9dd30b14167893a9ac3120487f48578b1a4182405c5db13651efe9aa880b033e1efc6b0885722c64c7c0be91630ce2359e19e8d638e7a3ba26b0c197202e04e4080808d056a0c6c2359163263e12d404886a502fa22b445589d500521d8c1628fd713fe26cc19e9233019202a46b048a980521d8c05084e9015603c2080c11502011efe0cb819f26aa202c15a916313aa196c16287bf138e26cc6b18a07115221643e9851926a5358e4d988ab115a144c04886a50896140c8438825202e04e43b1802909d20f141e089ff13f2032421785c525a11efe8b189d5058a0c8c32d88ab115a144c25a809108d60c6c892808d022a405c24481390ec600a44d98fd713fe03242ee87bf1ac2359c37f8d628f7f04c435280ab015213a417f8505046227e415387bf259d3f5e89e80d31ee521a616282cb1375209625a811d104921960cb89f090af0b141659333202d202e0cb819f13e1146618289c6873f06f40dd82f6856b459415a925d15cd0ad68b2850f10ca0ad42248625093e4b341cf8fd70a322aac098865b101611042228ad515860dfc2c688569017127c31284f710162b0c2c6901a9017127c31284f7012212d44054519a2ca3f5c338873f073e0ad4287851910d22a2a28cc10b0a3244a27ebc199073d21a68b282b5073e0664966886910da42ba434cf7b1f5e32ac574869b2001202e40585890cf6055c427810325c50e7e43292cd056a127c27b916526d221a44ed843d1ff2426c1cf881890d3127c31284f70a1e111404884b510d22734098865b1016162480b8fd7092641ba80dc67b109e3dec7d785c3203605d435c42b5a2ca4b3415a87e595ba185e0cc89e0856b21948b286710c2e1f9427f935126d612a403d819915162aac31383150582196c2e182b4a253314c57447e58ce2219430b84b122ca4da425284f12626206440887e526a2273432d89db0b1a10f47fd91290582047c4de4617888a185a989c5091ff210a44ed861798fe047408f8616a1a70f040b790d28c2f3f748cc86170ab64c4a9b5c19915854cfe8cb87628c2f12c4280844b18fe0d8c0488617022e0ebc24587a101420f0499f514990da3dec7d7900090cb4dac8b28865229225dc9b48acb15ba13fc312849f08ae2b0c04884b526fa2aac32d81570206406c3fe8f7b0fe2213c531867b259e16248418ad4a6fb189422b92d9a2c62b0a857ccab15d242bc1998a62a293459498b936b10ca45248b2819913c24b64048843b21364dde0818156a62f06644ee52d989e212944f092d913b54b369b59149a2ca495449e4865a6d645949bb914912ee4da45658a8b09620c5431392cd10be21943f88811256e2aac160867d262e2b549678a62a2934ddc8b28671094a066427889dd137a189c39f843b0a12205440b88191f823ebc4089149227227a462989cca6f7421c0145377a6ee01ec92a5379a19a2b529bbd36b22ca01ec49e53758ac615847ea537388664dc61bf8755819217743aa536f809204929b6c5630b9d4dae0ce819526d112ae25582c70cb611e29b4d16513c521462208850a6cf06644de5365833a25c29b1c19913b54d8629685cea6bf04c40c0535b8a72173a32bc37f0cad445e1899116a68f10a4306533f888a0d8c201532fa68e116287bc43921ed017e02f8028a2cb130c99f515f896a11141da46bb893e457a261d165265e21b47bd819b033e065c2618947221a047c35d5165a6aa4d6c0cf819713aa196c162935f140e4594081910ca6bf01ec261535b89864d540cf819726b54d762c6893ea6b732ac5095359844a07f29a6c031035d04060b68100a227444c201408d811a046c0ab53498882492235dc1030d76281a9a2c3bd0882101a97ec49302bd445e2e186b8904b0dac41291a723760152215c42b222d130e261934ca56b040c35dc4f725f9130e99f935505964ad43138197033e130c99786bb10de204433e85890952127c50389f913e246661b180912331130e0cf81970986284a8b4c19f26911aee165832b22d1130e9a6819f032e130c508465188661832261c2cb0986189c338873f0ca1130e95a8197033e27e49a2935509620c2431382cb033e065c28789d50cb60c8c09884c31f2219f47fe858913e2023c1b183b0898714041658429088211144ff84c313e119463288f02898712a42c6837f269611e443284c309761aea9a2c19f032e19c49a253579f2219f29a2c6ed26894d560cd819f032e251a9a9c327069d4d4625892b6a08f1d8c823461789c613447ee83630c2e158420051fb86fe10c48fd534f89e2459e25291668eab18343aa8414a56b4ad49a6c197033e271a95ad33f09f6)) (q (ReplayFast.packedGroup 6 0x1a528a6d18126061ba289cc6b704d21af2892c69b0d79440e228844f0499418637a84772365411e1cc92a8a0531c9c57550238e362bb280dc71b0e4e2bba80ac38708412c3e393871b161d359e21e8d669feb170c35e4ecb895e3f8253eca7d12c60b044b44bff88864b4a46cc4b5261d21561e080b0905711348a9481f8afe17a23f1c58d0c091e265ff8203177d1dee6f78e43041a33923aac44f0ca50a460de82908cfb11042cac3bd084513d62e18f2c89771444811447986de11a222bcf730b3d0f5e248806c856b48641ae41db8fb220aa041c3bd087e44c203fc5411f1a3fd2032d06f011e01fc83783d700ca076c545808315ba18a422b858d09520e3c15a8505221a040c4f1816509f240fc2ca87fd1006201c7bd84770fe220f43c1884f0cfa298c1ce847900a20de409491030aba15ac07c8e3b04a63b2a23cc4791fb62b5223cc4330bba207a1cec0b3062205ea041c45720de0f5c03f81db0b1a019454588fd12020ad4282850f0962421c4f18165256e2aac098865b05823ff4426884f10aa1e143dd877b107a1a940418103023a0e74531832d03020aa4062822b268e03c21cec8fd120212a405980bf00520c440bd84bb08f20dfc56a844121fd020e258844b08d2056c041901b06de123c82341db80ca115c03f839d03b647021cec4f500ca115c15a83d70a0a41bc03f84b1210e443408e843d0332226c44c839d08820ef48cb8029017e1d521cec4a90a1e27344de89df0262196c2c682c106fe0e7423c881909763fe23aac0d301e113d6032845720de01fc95b910d0962076e0818199137a278421e909880cb41bc04782b520de0f5c23584570a0a01fc032858d221a023408a81db11fa24041c787e30272057c23f8a6326e62b541de919480cb066403282b520de0f5c2358457095201fc287889b139a278444c81310cb611242768ff9102a20241be837f13be44340468441077a492408a84f480cb41bc047906f056a115c1eb807f0f121634032842908822b5422b837f00fe16343aa41db88822b5421488d880cb055c08d846b071e141403290152225019648081570236045409d8d61257644bc23f80bf005201940ed92bca02b0ef45a9cad5086623669b88a628f1306643c448a98b1a4aa23c4d06f02ae046c08a813b1ac244bc23f83d708ae01fc4f1858d087a226c95d906113be4dc44d44595a02a116a032c065047a30ca22bd06f00fe1e2422b80910b2a22a45a98a8b15562b74314849f2272213c7bd903f11b12d4e454859508ae41bc048878900fe066446c459587ae115c222906f24e212d4048807f056a4b8c5a988fd0b2a44948374b53833241bc22b8091096a4b8c15a83d7088a49c403f8899221a165608d8b53202e12242498139076a45340148595078202fc8738ff3814e03c26b3c435157d23664de89cd13c2278c31482c10cb6127c2769377205122a6837813b202e115a3f1c029078202fc8894789a0de0f5c03f82b508d612c44548457012249c42228fdd06c618841d78637070223f446c88df11e62264252865b058210d427991ca8c2f066444c445780fe4d8c56143d780fe185c56587e30f12185c03f83d715162b7431484569077122409c8ff28f13185c03f8acb0c2e1f8c45482b500fe41bc6b384b10a06278c555816508720b049a587891076298c32d84a90b1a1a0442687bb02620cb40c082a904564c627bec3112389359e2358a8a8c2f01fc98b8d6722ca1f8c03f8f7d0c2d459603f9317094a13bc3f184370a12359c03f88a91032066440889cd0cb60b047fd4d6780fe0f5c9b348a9a6a241ba3f1c07f0fc622a457483d7151619c40be916515560b041988d66a2cb41bc03f87e325b142e602883aea06f13bc97548a987ae01fc3f18acb15862a2c4f191651556196c16088a915ba127c085916c915301fc15a906f1596278c8b28aab02ca02442819087206e209445481310a26298c19690e915aa035c866813921720f0c8e648a98a06112c09888fd12021a7c28988a908864cca3aac75514c545968b1906e8fc701fc83787e301224d8a3f1c7e300fe4c5a3f1d16503320f5c03f843b2382040c3f189e0a3834434837516580fe41bc1eb916526c6066483784b109de12941eb807f139a26f421d865b0582142440a88190fe22044340858921064b328b2d163256e443454284b1020643dc84c8ac08fc742644de43d7a2ca01fc8e08acb20de0ad42358add06b6278c1eb84a9071e19c439e843908ae1884886808d02060dd494e88030fda0c6c78a862d02ee4c9a1ebc07f20de0ad423591c115ba459456584570c4210e42c689e3269204c40b284fd09524434081929d0fc61ff4401837d06fe1e1441e8ad514c60cb40c080c526a6109c26783b9221e16ec1eb53538bae4c629a4ccab155547060cc916520de0ad4235807f221a040c4ee90b713c145968b2816520de0ad4235807f2382024425a912f03322b2c5558131011a44f4999cad514c60cb487452e3826a04540ac51c1a2ca01fc9b55165a0de0ad403f9165093e27744f189db0876470440a87f125c54c4e2ec89dea5c701fc15a906f012212d44ee846b011a44f4966c9df259e26a28b5c62123a5459623589e0a253041c22d511580260094091506fa4aa41ba86ec0a1018518de282844501263f741b186370762165486e859aa1ff) (q (ReplayFast.packedGroup 6 0x47c765532b8aba1a3a958c107256146ee2d3932b0fa917868dd917e8b0717842c1518b88a2462a0b0c1610601501627b9404a71318649c44f81892a3d9404a86971f015006281844b241618f47f7868f19320d4c2ae8051222a1234331865f268e150482d9400a38707bc14947518d421d441f040858122405c0428157026a470a98bc033262d501624e845aa8071114203540185a61b829ffc2df05c21f1a9fec21d00ba3e6c9fdc0cb0eda1e92861c5a721854fe63ad8070a7ef0fcc84743eb809a0faa3d5c55d21e507f63d581fca7eb1d5c03853af80b200cc2a78395275e0f329f9c4b11fa94fc683b92208e831d0408653ef8f92163a9f6c51f105e1d8491c858f058e01da9f5c399006617149b3537781e64dda9f4c05b20a906d614f81b4a7cf144c39e462f88a618ba9f2c04722854f8e36a85d2a31b163c8c68076a7c30a2c8bf4f37811e0be2653cca707323cda871c4b321c54f7e3978064a7bb2bfc24b52ef8cc2412c34f910b0e6a18cc34a86e70b4e1afa82fd2ef2305208682f8820a7b719749ec44138e2e129421893db08261fc43fb881510e2142425f86f0a7b7129432c84c5097a04aa805c6250cb2402a11fc6a1047d461627f831723094f6690385df102a1fc47e090dba1b64a9a9ebc10708b14f56281844b1fde18f490586e100a21b8c8a153d38cc243aa9cdcfff06721aac24a939b031d4f460b584e8a1af0bcc86b512989f244a29e7c66121d93b2e3228ecaa77f16749df53cd8cc2209a9e5d0271fbd4f2628184e8a05f12dc8174eb38c8a3aca9e3c08f02b94f1638f8329206d4f0e18f834ea0eb12cc83a539d89de10b49ce53c189ca134c22283670182100a9dfc4b307694c5e2a493169d1f05ac355833905f935de7418e5b043a35b2626cc4d1aed35d665a8f5507323d02626cc4d073235d263bce8f073231da713c3991c4d31160198c44a77b0ce481a53bb9e5e3a2c10f8e62836b095c0da530b8c524c2a807c4f70c4a403a12dc6b104b54ee68818cd90c3a13a29dbc135022a3f2a814c72d20514ed631482cd26154ece1298ecea76304dc0c553af8fc21d8403953ad87323e929d5c3d51f494d862919360a5ef4bdc861534d8aaa4d3240fc4971f06207a41dc13510753efe19a8fbe92db4eac4b68f170be23c629d5cf1b1e4617fc79453a981c2062a859c13702be4a7c07290b2a74f05a40c54f25a74e19e433a8f24a74f3cc433b8f26a62315dc6d9c5a724b5102e6d9840b26213aae1398df084bb097412842d585aa095c1368df285ab38041308eaa854712dc8a341b585aa0a8c0da41db805e151c1cc845506be076c2c753a58fe23f047c584770ddd3e1e38d86591f0d4e8e33282b69feb13fc18b8ff4a7433f1c84480430251455e1bf9156a73f162430350e58d3643929cec5df077647e490a50f5964e139c87a50c1a18215029cdd2a50e113ef63328fbca5df401440a50239d82387c1298ee4810b04e40428f7e9d8b3cb470f8ebf840e3a2a70ed0071f9137f611e83009b471564347439f8d361c3c3774189873e1aac33682fd03121d8a407c351101d367633087069b034bbc2378fdf07fa12b48794cdf8dfe17aa3fad01b15d21c3c57347158aba0de21e6c3cd072a0d72261c3a506e509d6811872f0e5a1c5457442718fea06ba12dc7250985096612d827119be09cc12c8da284b7360412d8e1d04c637ca12dc25b04ea37f26c0cd811b0a09746c54cdf84e236741308dbc84e309dc138825f1d7d333e7628cdf042a082c66741b58c2606d29ccc55504ee00ec0d747ab819e1db43d553978a9606ba9bbc29f26ed4e562738192a7271c4c89250619f821fc42ec900502fe41829c8c177069d4e3e09c80d50315432604884b50a020d8c63f8445104a0ebc08b87a1017e43229c6d38d04d6097c75a538d9b6a094c6d2410d81e604329c5cc9707323c529c4c28719b14e1e01f87d90b8a0d729c2c3c3084d408e811871d0e662c2a811d02315c94dfe098937ea7071764802538189da13bc27989f6a69f1c8c9a74c11894a30429a7c627269d4dfe0b290e8a6fb0ce40b590eb1ede12549118192a6ef147c35a92390a3a06d29b8c549073201e490b835c9f0f12942c68ff91f0e19ea6eace511c96082c10182091ba94db6228844b02514dae02c9369805a01d29b3c5491f2a4d5e1ae87d90f3d47f60b586ab1fca488c17e502da36a47f40a081929d6712c4816425184a237f475f82651d6509461288e1d04a63b8a128c25104b23832802c7f11f8240129a9c4b70d21360e6c182631c19160e2c1913e92c325844b353498cba1c7c0954dd39ba63c0c1358e48a68f03dc09146558896113c32a515b8652456a999c1372155401620a81c508ee436a20bc6f5200a105a993c6ab0e014c664de8a8b0332288a98bc39906b936ce6d38db304e6360a987c10b0622331a817d02f02ce4a7a97cc5b704014bae38d8ae294cf1c9c5334aaf8e4e2aba320c13b0cca4aea1b6c641095e0db2867c4e5219d208e2598822a2ef126c8bb51058cd24412971c3e925f14a7624e929ca5b3059c92151f78e3647da8b7c49f22dd3ee61cf8fb8a5a74db420152cd877e16e28e6c63d1fb9472e14286190ca9437e23f90dea383160463751958b220e0c1d6516d8e662b82606c6630d292d5e5ab8c0ca2cb013c0e551538b22) (ReplayFast.packedGroup 6 0x148c29285e69b170f44610470d8ce248d416a87170e1a2b9a389c25d05b6360a205c4b5012a3eca16ad2350e3e1c643898b0884bb102c6c5921f1b0a09b46de425184ba0b54128425d84ba3aaa6c5c40b243e09941348d8a85e31994330833c85df0bc417750cf9a4a386c1098f28a1631cf439d86870dd1417e07c8124a06f05ac8a548e9a28a442a468cfc11269232e46888e9119532961cc8ca486bf0e641af500b867247f27dac03326cd3e4e01993709ebb155c9c34e0d805a491a704c4a127ad0f362a783cc99971c748ad43618aae0d82661c5a71fb131160378c4492af128489449358e1a4362498d289082924a626e90ce923302bc9984917815e4be21b6c50106d9245621792d091531cb445449118e424cea487c16f1f250a26144804f02450d8601f83608c1b18348f49182921b04dc044906691f31ab488248e7829e01da471c2e51f05236e7078e090ce63832466c25f04c6392223cc50108f1232628a84e909120632452c1bb001e008c0548f88912f331466582571985224669b8f4b042638d243dca3b10f328d43128a388e731ce492a916924c91ce639c8993126a069c4ce473992ae498a337c729065243922f7c129005204e43ff44158bde105444b89008bdf10540be8197258910562f78415110a22b40d08900882b1ce443d81370bde145420a8671114a0d5c2268901125e196438c8fab2066239c33788d1063e0b1424c84b1096a242c2ef8921121e21c480587f7125210ac43c4739993e21ea234cfd5051e11a22f7c87b082a145433888cd0bde224439c9274912317bc4668515082a19c4a1a8739826e12c47d5866e8c9b140c41545ef919a232420a8671114a005429b853b004e008c2988529003a236c39c864d11c623e40d288b5114e189444885df0bde3d72485c5df06521bd247cc8a5082a232446688db11c614ec33885290c9a1ce429b853111f2242431285ef1196177c7ae48db919a232420a84a5114a0d5c22692a1121a23c444d88f912164b9432c88171ef640fc46d8fcd11c25034465490d86ae113495088cd286e49dc20a8659114a4f14474c1a51121238ea1b890a919b105433888cd11a73ffc24a873f21d923361ab844d2542233493b88f0919b0ce48ce88c9114a105425292e5102a1fc421680c52162175c440c8811fc9232620a86710e1624c4444d0ed110312547ff487b911a23a44634877861e3ed220ac4151202105443b923690f34a8448a4877882a24049ce8415115a0684a098884882b4e74488841511a621dc0d39413111121de469890a882b4e7443b8911082a2294443842d09de0eec43c887b0cba1764974487b90f63eac4644879863e21ec21684ef233a40cc43c80c5094e14249c1881490f710b427785df23661a6c23b903727b20c7c197919d018a401482f8815121a4b9425984a7286240cc43d4477885a13bc23984770a1243f47c54415914a496c7d588e311a6233448c85df065e197493889170dea21c443987f7103a142423884a7082a22049a4c0c5266549c638f88f0a4b710d445251f9818a401248bc4eb097e13c44158916a37320548c151b389de0eec8fc93a50dde20542398508a1b712cc1d9487790ee4e72499c65d0bb2436a48ec325236521de43b8911912e2234474c1a5117d225e0cc819f1135221e29d853f8a7e14a429b853124b521de4528357089a4a8446994411f5621dc47088771136242c465865d28664f640d1887f24e223b243bcfab28660d5c22692a1002a009c011801d110e069421a88b9112e2244192865d0d364f649a4889f094e49c443b48d38cc246e47f24887a86614dc29d85310a5222d447488d3123a221c920927112664f6c4885441a8821c7c3958932a8832424388890aa73b22c449281a51209245e4948917273a24caa1ac1a7286950fe8df90fd085550f620480ed080112ae09784aaa72b19dc1a752919c86350c1028ea4a51b081c5e75277834a228a6cdc50125212c9e19d8b2702864e526c1d28d1b36095c1308d82999f49dc6674eab84a250e475582d4a873094413482d4a86750e445684ff09f250ca486c353121a482c488543b896e4adaa1cc4f109e613b49d15437834a22e2a1ac1a510ed490609b9240a8670d4c494920b12414e8e1a98015004e008c00e88a7241622d248ec1a3125120ae352882a914b229448e48f58c8a4e8a452c8f5034a2292415c51502d620aa9d1c4b127454a366cd928d04aa097c70654318cca14540a192c8a85f137c26c8496a85b334c67782071a2950ae0cc8a3ca8532b6c2ee8a68a46b48d45878b0aa847123424385b705ce13a291ad2352845509e2818fd4a84b345c33c8d3aa8472bbc3918ae8a8431994336873ca83f0b4c7ec534d84da4d32a0ec39b00f141967bf84b520c9472e2b491caa03b047c80e541b8ffe29ca1cbc1b10ae60e5aa0cd20f1b5d505ea0b8da702a23142a0bc14d0296320aa0ac0d91fc613940c75413826e3cdaa08c50509754586903837f22c1503e21a85d920bd40862588fc502d6056c9c79020a81b0cbc81b540b831613947f1441786fe105a3dfc69f0f7d4ed61da83b106ce1e826fec1271b6919a608284f9276908fe31c823e8bab40940b593370d5617549118dfd063909263348249056d4e8e08f846c848f4e8412393a2a2df18a432d82c122dd502632e93c4a80f))))) (q (q (q (ReplayFast.packedGroup 6 0xebc7da8b1d0872039458f839b183e07a407080e909ba1334201843d241a2b2c4898af701a6107c06c8a6d039a290c61083270c02305c1568c22963b03941e7839507262ca40f480e101d21374266840301ca10f49068acb12262bdc069841f01b229b40e68a4316560c9c3008b1d055a2cba5a5c0e101d21374266840301ca0ebc5a68b1116960e547da507d9b7a1f527dacabd08762b0c9068af510cb03644328a40957b2af4579caf3034a27aa77bc6330c3d3aae28284069b1700b498e4bcb9796298c3978a7694f312bc1bc4245848a187a533ca6714c61ca453c4bcd895e125a29cc37905e3140483f42ad8dfe1d2c17883190e760cf429c85a70b5e1a1c345920b211207bc5e682ad027e0154093831b23852f3624b82b9099a0b6c3744bcb8e5a1ccc5324bc98a0a100a5e2c3471ded2f0e25983ae94cf1ccc5334bbf9d2e34cc1028e2e977b46bc093494f929e06540cc8964929f253c0d18a249777042c3db48bb833222ea5dbce0f04aa37fa5d9c199144d2ec61cc8ac29753042c082897496f7003c86a4b6f833228e25b1c137271e41f259ec06513252c5e39389e2961f04244f04ab1833a26823d1c4830f4640ea54ac19912b1292e0cc8ae693a3067c4c748e7832e2892414c98f034a28923d1c55b0d291e660cb81a514951e5e12d899c8f27404c0ac47738212251a39bc21d044a397a38ac1a5032e2932386d2d30ba515362a68eab184d1be688687388987157426146b582921ce201ac037006a2daa32ac44b090a11ec8579335008e0ed22a6c3cf1b1514764e881a51561076e0af844c80ef122423d815e8003147458b800116f601dc8c08b6f005e078c0f78ba917662f0c02d857103b62ef41cc88e70eae147c0ec829d053e044c5d841db80b600045bd918116de00bc225827d20e60e3c127828511ce43945d840778a3a00045bd844b090a121c23d8bcb03b6078c0f78ba917662f0c34985470cee01dc880827d0ad60ed437c83f107e62edc5e28215167901de5e18571162e016c0008b7b090a11ec5de83b300660e642c78829105e147c3af81d900ee0afc14f8a9505062ec20edcbb30a3a2c5c5b7802f00022dec225814f03c607bc5d48bc300b615c42a3867703b62ef413e838f2319147600081ed16f511362258451024907362bb81cc800300045d942d58e1a0b545878ae487570e647da423782b21ce20e6c44f089a15648a740078b4e17a2000c001000e01242258451024a122423d80eb02bd001e00084e109124afc9d487388003001c59e8037039a00045e193970f321d7c5e18b1703aa2d8c0a8941d01d22efa000c00103d22ea20eac1511c19073600081e71751001e127826504d609b45db8b6f1796017c0038b3c80bf01249b64007800e00ee36d8654800f084c5e240018002001c1328253176e0b6c5d84007889600ec3cc875f000e155c2a885550a962ef45e28bcb17860dec1d58b3d162e00dc02d807500e20e3c0a7900116dd001e01d87990ebe07345de803f0a3a2cf4003829f176206f411b805f03a908de28e8b3d01d600ec0e68bbd007e2d8c02e87990ebe48b458b40078a3a2cf401d81cd177a00fc3cc875f0f261ad428f800703e62c5c02d80ed00ea0e545df4007978615c482a9239000e017458b8b6300be06f411b8bb08a3b000401d87930d6a07345de803f0a3a1e5c3b9820f176e15345e582db17621c545b7814d02e6043238ac043051a4db22a6cbb705b647cc5d8451d807607345de803f0f321d7c0eac737162d07360e68b3d03aa083c5db43a789ba112c266851c83ab1e643af81cd167a1c54000844b03aa1e8c58b83ab074e431c5e1837907e2148c2928bc50bfa2f342f8854d17911e8e01b873780b648b20eac1cd167a00dc0ea8715808e014458b8b6f0473016c87e41d5977e1e6c3e487990ebe137422584cd03aa2f0c2b88239071e147688983748473163c30185ff0bf219dc5e68bc517922f2c36890c283ab112c1d58715162e0e3c0e9c05b00e907363cd87c90f321d7c225804d03a62efc0e68bc307561c5458b838f0062016c0a8807683a7013422593f707e62f0c97a83750ae22f2c1c786770b1d0736225837b0bfe2f1201dc03b035e00c401b8b1701d62cf201dc44b0075000622580010077155c2a885550a962ef45e28bcb17860dec59e820f176e1b6c2e98cc325ee0fc45e48687177e17ec5e6400180021e8c3e2879f0f2a121c24481cd057607545dd82a1089611440d7802b00762dbc1a182d102920492000c4870912073415d81d517760a8422581d30d6a1e4c000905503b22f0c28d81af007e00c45de83ab162d0006225800100b606bc9cb8b170aae2f0c1d58bbc83ab093c12991031761074e5dd82a103a6075491c8227162e03945b141d38e6e2edc28e81d304722ec20e9c5711786146c5dd822917920a842438489039a0aec2278451037a093413f828106362dbc5e58cc327322f143cc87df2296074c1138b6301ca43f458b514b8896017402d8b63162e0eac02f8bbd167a0f5401e473789c2137c18182fc813f1bfc39b405f80821134228809f00bd235e14f88d6a25344a45cc820b16f544a610882031789441623d92f0a1fb00c4135814f24fa06ba872d3770ead43662078fb3a4621e943b680ce9f0b09b49d942f185e23e12755c3d5183919562b086549b7b) (ReplayFast.packedGroup 6 0x65c92d52638d3e1cfa92dc71715b9216e19c919c8983182c41b88390fe23ebc42d81c48957142c32d82c70b1a10cc7fe837f109a12ac3f884c0a27344e456e81a1130944f69e0876294eb12d4048913c94df29d42ec85db14dd491e26784e30dc92ea605d932495c7069c4a24ac181b21052320c5150c824a1481747178e2e2ea456089b113c21ccc0cf899b2666327c06c8a0d0e7a27f42f585db15a710d40748f4c958327840cf941313352aa6064865694c31c6c42547179752066438b81a51f5628d238bd247034a298451a8717193e2b8a38bc4f315be1c5c554865b2666036456993d920d62b02923c1a5282628d27dec4270829091e09d8fbd048d48de4368faf1fe945b63858c5304e9401621a9004975345b45d452358cc21c228b6c1a322d9119e05f8466a31f12240c8516d834e278289cc1a3175325140d2897495f34df47474ac98e4e45b24fbcac913ee069457c4b7381222dca435c665096e04ec11e831b0c7e0a54149886b0d251ef63de8ba91c2e085466e4ba98422084c69047bd9a7238dc1078f208d6f1a6c32e813106623edc436886f1f5e1ef435b86bd2272463a46bc25311ad187628a824d220618749e84b0f97522c3c49e521f998e36ec1068d94a3fb34a479691b3841a3a2a8c6cf9d0c5945a6738821d1abd456e1068c86a29f465c1de90c6921f243c73b942d040a382a8a5d037238d43f626982fea1cb196c6084f038896469c86e4eb581462c92595cb2b1d6a37fc1368ed496ff2dac5bf826317412cae5958e0f04c23c0a86ad17322fe18b2863c00d002e030a845c6a505fd41fe26784d3016141661aa8357083e1052829c03f0aae09c25fcc02117f140de00f801101851ece4a787b29fe3112c9e44f779eee3df20aac15526da4a3a7dac019001a04a27b2c0490096360a627c4b11ba50f6e21c835b07b50536627814b029a31c2627cc4f02a2364a766c4a50a11374e28190730bc2509a237c50308dd33ce2f08fd4905b169c41647dd802203fc3ee4c35a5e650625dbd38d176e3632616c00f1d9930ae12b8b7e984f010c0914c259ba6308e611826d04de3632611cdb504ee383a610c56922a1307e25b8ff0983b047c0ab474f8a5e1d3a378c69b252a1bc25d7c6610e052eb628084af1fa92dce25a908296db139426980c108820364201804701e12d361de9058969710ec8454b43812642a259dc69f0e6a1b9a597c6ab0601160e2c182b89657094c12b8e4896533d9439c4b1fa7be267258ec12720be0a4a588c201122e05bc2744a6b81ee0c6c0944a5b892a1204077815e930f261c52d8de3041a335a52dc213040e33ca4c3cd2b1c420814746490fa85a08341098dde8cab261c0d08a0e8b0b028459244cd921e0802226ce791cf619cc73a44078d7e1a3a1d3c4b720a50ab619c903683b7153c01c835c831b011c1d34035892e112c07480e501c20ab401a818d14b62cda0c6c18d03b603840728b1101d2004c0288b330296101c2268b51099a2d342ff8b4e899b15440f48b3b00b643f45a1444d889a1952203c0e101ca2c440288b330296133400980e9169a13742038367089a2d3c1cd893f12fe06944b7444da43a000401881e9039a2cec5aa828180b6087c03885852475076e07080e5162200c407484dd099a0e9c535838f076a101c0f4921d1676000402d80750eae1d643ca844d16664e645ac81db04062d1a0edc03b1686093c140937716810636072815e806b0ab424b80e5031a00d402881da806b112c07480e514b6056401a4a5b84fa07bc1da4035899a038407484dd080e487400080e5006a07a41da8a5b165e2ca41028b91163a052c58f4b29984a052c0b98947087a24fa01ac4cd01c203a426e8407243a0004072803514b708145894035899a038407484dd080e487400080e514b600d41d383b50aee001c06c8738806b00d490e800101360f2c0098367039a2ca402d8b2b165f08145b54b2b829605cc05e93f90ec92ca65b68bad175e052c0b98b1f873624fa52dd09d14b608145948b6b0296251c21a8942831b0ab424b80e901c20394535800d001e01440c68b1e9653081458e48d58876251a432c9370bba250a0c6c1590896440426684e109ba50bc05d88d500024874911880d083e149406f8373031a3f941da82dd21624efc13a886491ab0834102891317222c4c5cc8b6b27c6052c46a8ba4963f125c07082ad01d20394535805102b2112c8808b23163a2c7c1028000964727744fc81a712812c7e270873902e605dc0c682dd16e52c760b98b6a94d7112c95c83a694b708145c84913840a08245c34865986a084c5d2454d8a4649e21e9c21f1b150ab607280e9092e0ab45918c1d1696038426e84cd08060ebc1e98abd073230940748865184e07bc2a64865a43a000410281ef172115361098b9087a703940748497055a2c8c60e8b4b01c213742668403075e50bc2a683d312262b0c52d88652375296e26e841f18562bd42ee8a6a92274874000844b07320d6c612891f03d207345d68c2b043e29ca1e9c3d307aa03940748b23089e112c489839906b64aa4612870b0e664bac2ac88f726221c02489c9131356067c0d2899493574d8c517491381d213840c680d91226296c55f85dd237630aa489c733034a30b466f8c2b13da17744d542ada592125c5a580e101d21374266840301ca)) (q (ReplayFast.packedGroup 6 0x20dc9558fe50fe2175c8a2842b130504860d281a11106221439c8ecb02420ce483348f59f1a05842a0483f812620fa435c86b1256288208fc4b70c8a047ca0388f502ae41dc86043778c8a0dda23cc11d08f142d6225850108820ef45d684bb232e0d4c3b146518bba19427f5c31d1dad181630290b5107213147f54377a0760dda8cac3811785443e257864527950dde322811f11ea501c42183770d1d43061bb86929663112c1b68501156f3e3486047158e76326a326c64d063619140b5844b0a2a1a9438a850324161b8c2f645839242247c2c1898488ef177c23b93c486d318f4281844b0a2a05ac3528ab70dc20b4c1b447158d4a05ac18d8b310a2a140c0b5844b1fde482c028863d095e1c54887914305a64dd47f685410b221a4a891c05307613d86399872915f52c062108414958317049324ab78a2a05ac35293d4953b1ca454f4a77895e18f48254a59888a4652516c2d30b9d142e241818a83a3142c891408b834a07443cc81d1011609d40e88a2d153a022c5858a5906520c1c2de8fab156e21dc32e82bd04f22c0252cc1a503a229da516c1a503a21e642de81371f8a248c492810102d64e3c4adc08d005124b6194832b143d21ae194886a92170ca41928a5890ef03649994279869e3d8448541d18116256c0e8892d145a21dc0d284b7032e2894183827914370ca438e8a1a945b24b40d2928e8b0704dc28a84b7253e160c0b391709437212c15e905c925b504c4ad41d1834a0742495c327064228b2435c325249e286a0e8c95b096e07440458197276e24b45608475143e1c744358a29109621b47bd910d0206231c31f84b7011e48dc6b08a43104e24aa560c1370d4a0c6c0b590ab16622b0481752378e2a18fc282910f0b963da42e48fed0b261a4a8bac01703c1256e39c9175011606840d28fab1316257c4b2896b12b60a5c38e884b060e41728bac1d1011606840d2898b1f9a0c2c38e81a1034a257c4b5884b10e220f44368f7b0f5a0c6c2ed863f09f245d40818173053606fc10c85bb0b8a443c2828980a2eb45d44c085c5253a4acc4bf90bd130545d638a8883110a18fc282910f0b763da430586070cc6209c8ba897f07261162895c505225524be2ce8f81054524b6496892f253e293a7edc13900fa057a495d29d148121de0d28b448e2b1a9432f82431ded19062828fda8b0704dc25b86650c823f1c9d0906b08a203e42c141d1811606940cb923703a23eac09d8fc7202e040c27c873b161a29345278a41183e0c3c24e862120d1074691b8197034a1cec58681d128261c520e8c4b703a221dc99980e521f521de25b84f9145221dc310903b220d074618784f9157624ac527892d125e40bc53d81d1154148de91b92739f561ce24adc329064a256a91bc1a503422c344b5898b13120ac434d9236a0d341a422d43718a0a3da41b884008117022c93987988c7318e49555273993e49ca554c433155149ce04585bca4c7158c1d84f9f81ca46725facf6d0499239e0f4866d067649ca461c6d50e7d203e336833b0e0d195632a8fe48e0f1c1c93187088f6b0ce47b7467da1da195619c8495032116fe19c816b060116f60d2865488eb06940cb88c4852f259415e896a850f049414b40a98a5e19f2045c1a5011602a423a828689eb134c0c54287832e327c629828709ea114c3558a25118a231c51482bd221212dc33086910d2a18cc31d8fa311d24c440478f8f02be055c09a8129238e013c4874287993e0a1c2de830711cd16f69e986ab032e314c25b8a25118a231c51482bd2212198428986910d2a3b945fa86330c763e8c36e82df1f3d11d6054808b0cc20e9ca09808f08ea13d60cb927688eb198499383a7251212dc34a8691074e1c540ab828d198613d2054c08b0e161cd4054828683a3042c0e84287a4f212dc27c8c9f032e1c545128a1f1186042c0e88279a56e28a20e8c62b06420af41a7902b0f961f342e085bf0b7a1eec3da8f7b04f209ec22d940508ba08d401f847503a2203a054c7350116504c94480a9011502c607784048153065c08086ab193e1cd4385851308a623144638a4d016218842e1808f221a0be404686b902060a1c146848902721d8c014886705fe0bec40289170152028c177940501e2141c2228a408163327c52688c7118a287c08086ab096e198428984f908a61a4c95585c3011e209c35f82f9011a290424481390ec600a41e381ff09d2141c05f80b1018a034c52385dd08661302947c197143d4a2618787149b53198438590ec8cfb14d42f4408b834a022a0c7c0d90cf9022e39c86610a26114c3558339277a3f94045816b1ece063c244928881170684947896b12be0c8419c86ab02d640b49de86611fca220c442818f20ce0344060808b0216259486880e5038e4a92045c1a111060ce44429067018205ac0c7928f12d6257c19086ab205a4ef43308fe51b52488c0e3808b254b261c66181f49b53114c0938965057a36a294ac0d910a14a3e19d81431ecd4a2628392a4a50b1ccc93b527d8bba4a9a93cc307061e2a7a93bc72914992ae639987291571499621d860aa27317043034a6f94de2b7c0d28b0494df496c0d2925b0e5e499455a8a73032e292419082c50cb644e49998c9f01b21cf458385eb14de332c43a80e10fa64e446a25265a4ca496c0d28fab149149c606a806ca4cb) (q (ReplayFast.packedGroup 6 0x226a09813701162a2c572827915ba022437741a589fa022c34d85c7230a219c3c081a5146e059435b91c51556040c0328fc715c9069604588e50116240447e81a504f20c7c4868adc847f022c35d8977047e233c51b847900ca2b94a1d8aab14c60cc4098808b00ca2b940b2884b10e6443479b878d026a060409491c7019201443208ad488f3022c0328ae511fa4324561863d08f2059435290b515aa17642198911155604c41988668922323f48648ac30c7a11e425b8665214a23f431e86a5216a2d4a485c441077a4cfc25d48cf81162a2c4bb86bb119e2b7413c88e5a8262b9213cc08b0cb209e2467c08b12ee11e4377c08b120223f409b9020847f022c54589770d762b9c27f86ef146e233c56e810b1f5a08fc64d849d10be2b945618fc1012240348448aaa919f022c3778a3715ce13fc18e8a8b120223f44bb86bb096211e40328ae506da072c39d8e1f256e1bc45558d2904261ada377c6bb01162b9c34d8a8b119e2b747d6823f08e6127442f8ac31f821bbc2eb808315aa177c53148cf811625dc09b890111fa44b2463c5d10b5644c2462ce1904a63af2461c0f9238d20962e185c5159d1f3670d8d25040a3a1a38cc2d30ba11bc605f87ff026a04e423346bb81162ba2340d1811c3d19a68ab8a628c4f0b049a5430f810a0eba185cad50bb217ac6d842b78bb6176452f42a78cb219a213cc1a11f562aaa11fc62b09fe328a0e7c5db1269069631384ff0de106861608b06832f17044b8408b8342022a096c65b025e0c84153408b834a065c04541219076057a045c279056e29340458a2506360484096823d239e1a9411f81cf118e2314376808f020208f495b808d18664b6c0ee816f0a8207fc919408b824204b40e782790116196438c82cb160e4d4452442b7824204b409d81cf04f224b4045865909fe0c3c8078ca91492189c80e8a24824304840e786ed011609e451482c50e320cf44968d62839f0c2c0cb868104f2293c13c812d0276073c80c8a24839f09e4045872f025a19b409d82cb0d7629240e7903f0462201c15b87d327851aee9a8812c8d03065c35d8279149e022c13c8a29058a196c0968a1f06421f342358a49093e287c18d8ed70e5e0d3c77287cf0dfe20447708ffd0d021774520858916e6291a3e6c2791452022c397812d04f2289450f832101160b1432d869f0a26231c4628b07069e29243e7844b0a0620447fe8a410c6e209413c8a43024243742e280bb1a3234544618d0c8d771f3446786bb195604b235dc1970f9a09e4096808b149a287c51487250642196c162834f0f9e204435d807b14911f3646787cd02424d0a3e6c279025a022c4c58197144a293450f8a290e4a196c5838a490642189c39288c5069e19fc3e684a91f5e290486489111485233e5a28279834a2aec0968fab12160c2c04586ed026e05ac57e81011f8a21dc780938f04f2233c4ad42798cb21c64046802911ca246c162827895fb242c185808b0cb21c64376813713163f1443b8f0115fa09e44678a55160e506a57ec08b13162a6448d8b070ffe2bf2780c41501b224c255dc1a5025a022c0908c9f10ee3eac53d8b0315760b14397873d0bd617747804bbb81124dea598c6db121d073e27c808b093e0b2c0e74a81801e2cc24c5c2cb058a2a023e5cfe1069104b6096873886471a6c7fa412d9f560694185812d0116196438c8323160a257a096cfab0259073e3148bba8267073c099412d834a262c045896b0cb60ce4191816b0e5e0c2c4af8321069e1f2c3dd8fff110246740969223054e08c45974ef78bb24012704c73f1997222439c413382660aa264dc49f0c4a41a233fc2c50cfd2eb618f90328cff3e4433f4b318782444a583c4f902164c2a582cccb0652417220bc5df082d25fe2da897e956b41648d64a9b8c8647d21afc54906bd29ce12a93768feb2c343fa447588ea4b0a2dfc6ab0b7d076e1ea81da94431ab492949898cbe3bda3d1c4950f45261627c8e08879b00cc1e64479896211e2494c4d7125104863388120930700b43ce491d8e3a24722eac3350ba9062619b818892671c6c499497fa8460802042c353010920ee247883a8e8b017c3a2492b894650fa492c09d27f91d463a8862c924736e40b98d2092431e841da491f82de0f0403f4885826e40723ccc16b27351c5612090948b7b08f4836408b834a04843cc85bd0116048438a8b048f2704dc7e287928b7b04842de4715924a248c215c13722590c1e1aa83571f7904860458197034a0684090842b096e4adc0d28197023e504c512830714521c545278a1b143d1c56a098475034a065c4638f37023e443408e813914ee4a143558513144a28a415e83070ec6287c190834f0f9a3ebc0cb9285034a2934512830708960c742e191171dbe18842e986e31759160e06c931a88572924490891f0b0640bc55a8a9b060e327c5838a1b14e504860d281a10e7226147d581a5034225ac090898b0e2a10ac4b24715834a06841838a1b12bd10ae0d281a10242262c38e87390a2a220c442864502d619344af89890e761c5433785db0d1e198c32f88710b122cc441e913913010a5e45290d0824306840d2896b0e72257c1908121052e259453b830706723faa090c1a1034a1ce44428883095e19843228c9b23ea1c2c39a8693279a26242c4897f024226042e084390c1e) (ReplayFast.packedGroup 6 0x34a40f38a4f9e4e02dc1e58c9712360e6c9c583f11e3d28a670f85511e5e02dc1e581e91cc628a474593bb040a34a41fb83fd1e3e3c5452781f3192d293e2ab803f00b60e549ab922a945302dc2a88e1f03d2398c79783cb0b5a48747ec8d73145234a411f803712b528a605b85050aa248746b98f2f182630541fb83ed1e3e165495082ef081e3c2c0bf89989197016406745519e5e154479688cb03e228a2465cf2d1c3e084c0758d288aa33cbc796855103de28a22a8cc971e5e3cb470f8a4f1cc628a47978f2d040e3a2c1098d290062154405b80e11ae608ac138824f0146304c60a8ee504da094c1358f311d8236fc2ad861919b20bcc17a81bb122e080446584e90a5a439c280915c949f3cb479781e9145128961778f0a92b748c43f3c7e70179246e016809926d6244634180bc816f02dc0f6895b016e03ac694823f1c3e244478f891b1e4e081474587ab1e2a158c7d8491b9c3e256c05b80eb149d244607780b792b602dc3be8d290aca1f547978c9723e23a2c0f78f2712360e3c488492da202400c839491b816e256c2b281ef1e4e47c4745877d1a521f547978c9706924e2c488c3d303c6398a3bec5650faa3cbc0f780ed1e4e04162fc8f1e816f256c70f80b71a5204144888f26820b1df478f80b71a52256c11f87ab125a3c5205bc77d1e3e256c0708105016e3c9c1d885630faa289205bcd731e3e256c05b8fd11e5e3dc4207843b13e904163be8f1f192e02dc082843b13d51df664b8e1f12b603b4694877d071e081448d8e8b0ac248747988d7326d61d643ca934d1dc91df64ad80ed1a5208fc64b8e1f016e111c074840d1ae6016410285d31d163ec43be936b0eae276c3b4819f0199293e69489118ab22442524c2051d15256e7968a491e3e256c0f78a4c9493293c52481ed1c3d29265248a559a52084c796454f8a9e4eaa527ca491a5203a46b98099149a325c0168f2d03de3c9c2d08f1506920e3c9b587590ea6171405e4a4d9492233e69488cf1e59292679680ed1e3e29240f7895a9493387c1038e8b014643442fa8f2e945317c47934a258bf23cba50fd1e9237d262e2ff8f1e92b717fc793492d8ac6246e70f8911840a3ec4745490d83de0ec2467c2131c3d231e1c9835c8f570e4c1e786058a923e922d0c54507aa4eb211fc09b0132233c74541fd8ac643ca082c39b072a3c9c3d58f14816f02dc0768f1f01d603844fc8c13182a10e421789f113fe433426784e309ca0f0c0828b2107d60ec2082cf2d0dce041205bc0b703fa110c0748d7313fe26cc11f80c9111226720fec9f91a523c7c1e88f2d079e3c542b180b7085e27fc3ea88c6816f34a44fc80b703fa0f441e78f2d27ca3c520fec0ef1e3d02de64b89f11a5227e421c8f1f088e103430280b70b8a3cb43be85d10faa168479780e91ae601647d88e8b044a07f23bed1e30ab21df2150c2a120a923960f681ef0ef9233e90e8d7290032b2c56e835b15851e3698f8ae906622aaa3c0d31313d11df69c58f268d6f1adc2ec85db135d1c669068af508722bda11fc5eb1e5e1c642ed823e8e332c0c2ee8a7a8deb01944f246efa6ba252235dc99f0b1a265235bd25113711a061028d288cd3279431289e08c0b174c1668f2c86db2b14566835b15bd058e27d9124820b28442e089f88173149c29a85ce8113022c54580b902c606940448149020a36fc5bd836d00921814091436d9a520a9c9818e1f040a0db2302d0d501f2408a153cf2d0c5a084c34040b98172022c54540b982c6069404482a7017111e6091934725fd0a9e0a481270a06112c39e920b0c7a12bc839805123624d1c5ea85ed0d8609e62b184788173022c04481a502c6041430282a715ba02e4366825d20e607bc0f68db71b7231441cc90a9158502e60828279017118167f782a7854e2b9213cc0eb282d02e69878279017202ec83981ef03da078c6db8db918a2363c1cc931700b648622f0cd0d1c02081473844798dc61c6220bcd0d1c02084c76f4163834a1cec0b18a9f154229542ed85c31e5e3cb46de877086db015c7454163811205240d2873b020a36fc0938c13182a022c5738ae909fe418c34d8ae50b863fd479688672606174c3c08e1f0a020db42e78a2d0b5a058c745820502f50c2e1bf8604859b170c2e28afa854f0b346d342799b0a36ec1098cc6834b022c0d28a8a847f176453841a581120524939831d011204140a4808b15d22aac15f8195146e08fc0d283691bf90696044808b15d208fc5558105057e065451b814901160c7436b86d502d6145457486a5034a049c5b88daf09d2171456583bd0615069618e86d70da205ac28a84af034a46bc16e9190847f022c5558105057e065451b816b0a2a197418e86a502922b941538add1fe20ee45318917065e08fc6e981a51b6a39ec7078205040e346477f83ed1fcd069618e86a50da21b540d2423f890612b40c58ac3018a036420b8ad4834b140c2258dd31faa0fac4874181896241cc2f093f281131aec0458977151608fc5658089146e05940328ae5034a2b7408591c50ef21df43c28fc110024a74561809121122aac09883310cba060437a80c50bae4c6c56a80c914c506960458acb00ca2b9425b8165034a2b9c9058fef0c7a040c8e287790efe3f043f682791556422433290c084f3482c1ac80bb09fa3edc26285c507bd)))) (q (q (ReplayFast.packedGroup 6 0x2f562ac8e1d1fb12f362d68bcc816f1fd447282a7243a0c1c5ea85ad037602dc13a4da3960e173a05bcb07016d36760458ad4816f02dc3474bd584ea0a9c2ac88e50b5a06ec90e85cf060e2d1435f4bcd8d4a2c425b8c5f71e352d4e045871d0e66284a53dd10909a2139c51648e591ca03a453d855103de17ec5a948e591ca154253dca7b0aa117f66ce85fc8bf7180c2fd8f22922700044898b46968b18cc3a84b078ac2368a53dc8e501c203a43e685fb1f2d29a670b8d21040a3a0a526ce111cfa081468d495b9f3a432a2a8cbcb14ce442c53487330e3a29ea153c2a703c6154452648cf832a032a2a8c2a7119e15442c0823b18dd233e15388cf03c6333a467c2a701da07a458345518aa22dc22fec7050b0d15460f482a78bfa256c6948551119e3cb4772803f0116170c0b98dbf23020a9c3478f2515d5233e2fe88cf12b717f42a88f2d1e4e17fc4ad45518bfa3cb40f78e1f0aa217f40f78e1f1e5a081c74591e11e5e17d44adc0ed1e3d0f5e24a83d692471c0496690068bfb256c58380ed01de07d45e68b452302443449185fd1a4636ec62a834d02e624f2491cc8f124605441a6893c968b18b4347858696073a048ed8d1e944b0a7c1758ebc92b7256c5818e5d03de28948f085f31cbd2c0e0f787e692b707bc5a28ccf03e6256c5ea80e924462c0a5eacd23199e324470c80311dbe2a7c70090d10aee31bc7c7800f26fa1aac0788441211e054439c8f111c1a35842ab87590e061e5417581af04a62f52700cd23219e075691887a50ebe07525a2c0e112b63b7c6b780ed1e320d3428b8b0314c647845a24dfd9ad60874740495b83de37f466781bb0c0217cc2e2895b219e43442bb85b324463e3c01180af08824334395862d231a3daa6fecdfd23c203b45814dfd83de180407688c69be7016c9b445a1922e17ac63792230b4136e625784b304f918c626886309b6f13448784db183161ce2534ca690e36298a6c7c1570e71358e2bb8f8e8e531c8c3948733142132a6269911c9573298c04589b2955f2ae45578aaa993731cc648820d18852f5675e8d03042637ca5b8cb711e4217cc7914bcd9dbe17f476e4b718bee17f47944b099ce23b7c1038e008b4315fc21045878b42161c57287291611161e397858696a73964740821f1e35249e5a987290e66249a5a9c8fd0e4e241a5a2c21d1d092c5e1368f1c960f2c1c78c85fd1e2d2c1e30086031e412c0e5818f1b0be63c62581c5fb0c023ca2035c3bd00d52bf686f93be95f72bec787839b19152bee1c98395191d2bde8b48e50949f293c7904af598c232441038c72918f231c78c4acf9e463a0c1128d6c957739f470882071e112a7e6b78cbd0426353a538c2131a3528965128e5c8fcf1f9c72e4a4f9c2e081c7414a499a9e081c6ac4a2988962f32512cce90426375a4c5cf1912b738541098d1e91cb239472f8e4d044a355a472c8e50e6e087c6b848e59d0e08ac6ac48c79d02081c70a47e79bae081c72647df93ce1eae0d3894a8e573d84567872715951c9638d89e88e472c5c4f347218aee31ba334c34905e209f21dbc66913cd043608683b70e621c9450846838aee15f434a45a18e6640a22c3c72115cd0fce28a93dc8477314c11d413f827e0ae21dbca0f0e562852086c9e513c61c8c4f340b79f3a3fb434a847f0b0d000e00180ce812f053c086406f82a2357a01fc3b7007e07bc79381ed192e02dc1e5806f1a5208fc01681e31cc6016c04b83f11e3e0e6c05e868300e9025e05b83cb076e00fc0f681ef1e4e01bc694823f1e2a4e2c302406f83da325c1e583fd03de3c5479381e311ca152401993171cc63b943eb87df0fc2016c2b893ec807f387c0378c9707e63c7c01f8e8b01d61a0201fc3b7007e02dc6098c15178e015c1f78d29012e14141fc8cc31e2a1eac79343f3876e00fc05b8c13182a0fdc1fa8d2914920fbe2d38b110d4a1aac6de85ce80df387c1db80b700de0fbc73183f31e3e1684745868100b600c41e583fd1e2a155c1ca82b48b430edc01f80b7182630540dd921d178e015c48b8d731a52008c0568a4f0ab215dc8738cc287e701bc70f83b7016e0fdc6948a49076e02dc1fb8d2907ea00fc2d38c13182a487402b8b111ae602b4352941f149d0fbe037803f076e169c05b8581000e179c1de83ef00d6314c0f043ef876e00fc05b83f7243634a46b981e9149d0ede4ad88c71e5a1f9c793898b0fce3c9c5148e630ae202dc01f8f2d07e634a401683cb182630545388d730132168405e8f150eca0f8c1f783b71f2a3e6c1138a251d1529c601f80b71e5a1f9c79383f31a52488c8d94a2983c6256e70f80b7007e3cb43f38f2707e615461098d2887e7154470f83f3118f07b464b43f38aa2387c0f18e631316478474583cb07e63c541d5821d01c235ca3f3c7e703de387a3f3c03f14aa3cb40f78e1f0aa3478475f403f816e0f2c7978551007e07b464b88c71e4e28a47318a9f1a5208fc016895b1ae648749dd87e72475256e016895a9453078c01f48c783de00fe2a88f2f016e387c5148f27007e35cc90e8aba807f387c5148f2714e2398c2a88f2f016e0f2c918879f0ea61f6401f8d29047e00dc05e403f8a960f2c1fb83fd1e3e3c5401f88c694e33cbc5148f271c3e154405b8a7115773a2c1028d29153f0fdc0824a719452154490e8d73178e) (ReplayFast.packedGroup 6 0x167434b91dc8bf7119c20245f794fa259a2efc86702ae201495a41058bba12aa01fc03f0209127e29291a8856f0adca144197832e25ea1f7cfa722490f7e262912726720f7a1d5c08b10d10d762ec894285630ac419282c320b9058e2e0816286573eac4ec42a7854e310216cc32b13190a9e8ad8c70847f26d450b85df140108ee27b8625093e218201fc03f040e081469f41059d4233ec1098dea807f38fc1068ce0800701ac1538003243a3a2c01f81e3047500fe0358e6300d6041478f8c9700b6000c11f8f27073601ac153921d1d16325c01f808b01c2233c6948e1f26d205cc3ae8dbf1dca1f148c0930302a23c9412782d8847f0a9c035921d1d1607bc11dc8cf1c3d0416074800380d6000c73181e91e4e08ec797810500d6000c73181e91e4e078c70f8c971dca00fc15380ed10a234a474580bb02a23e4c78a856307e23ec211dc06b0006398c0f48f2703c6387c64b80311dca35cc02c82a70b4e16042fd85e9081a08ec745809d10a23c7c1cd80750eae1d643b48795019e4e5c9a6822104d6094c7988f0b1b7e3b041559388800701ac64b8d7300b20d74793823f1e5e48c42fb822b0f4a3c7c3af876d0736103c0018074847f01ac6b98c97047e3c7c1d58e8b23c203c21d5c39b0ae2016403582a7043a3e6c6c583ab0f4a34a43be875f1c3e00c403a423f80d635cc01f808b182a304c15380ed1a5208fc319821d1d160fbc1fa80bb1f6246ec56585631b7a110c0cc938b0cfa28ba1aec06b192e35cc02c81ef1dca387c018835d1e5e48c4416c7a50ebe48b21aec06b1ae6235c60a8c13054e169c2bb835d1d160fbc6618457105a3fac2f4435d80d6235c78f8c9703de387c01882a70ab2016410e82051a521f541fe8f15072a0d7403a48d780d607bc70f82a70ab2325c60a8c1301da17dc6948f2f040a3a2c1f783f51f61233e070868090a301ac07686808c6701ac64b805b054e3e546c587a5071e4e2c3b683f1019e103422345f780d60a9c01f80ed1a5200b411f822b00b648ec3d2875f0eda233c038435d854e1d5c3ac851f0fb2075c28d835d07961f521d5c3cb0736016c03582a71f2a0eac3d28f150ebe0ff49b48d2888af15643ea857708ae001a05bc4f3255101ae03585870fea198428980b703d20a9c34a8b0708f629ec153806b0b0e02dc0f490c30d1d01ae428806b054e487405b81e911ae17dc13a869f2646486c0708ebe8bef02dc46b81dd10a201ac153921d03d21a3c58386330bee06e46d948d7816e214403582a7243a07a488885f781c217da428c1e3016d1bae57d8af08bf7169c55945519c36353c1128de0860f0464375406b816e0a9c0f4830701da2f1c0358551159e17ec5b8406b860e03b405b81e7054e169c2c085e90bce21441f6806b23b2078423f8b27256e1ce2428c0b7054e174c3ea869f0ac201a492386e523b2134c23f93a902be1ce2183c0b703d2078c0dc82a711ae0c1c42885f70b5a080448b80ad15ee09d42c385cb1cf92bde583868f1fda173c36c8f010d29214646b8307016e07a40f182a710a217de3e685f714d123a66ac82051a9d21462a685d3037216b4100885122da45d246bc0b703d2078c15385a70b0217a42f3823b14d2235c22086031f2d239670b8c4291af02dc0f181e90b020a9c2d385e7047629a42f086790bd2174c3ea869f0ac6158458386e5248e140c866872f159a2b7c56289e506b602ec68e435f80660d7a441d0db088d21467ce868e8d6b2c0445540fb81161ca205bc0fb016e0a9c2c385a71b4503ee07d80e101f603ac15380b701f603b48f086b507960ff442888831cb23c5c6fe8c8d07563c32441c5170c0635dc7c88a6290a3214434f80fb0d6a141437282a707da172c05b80ed11ca07bc2bb80071ee64764990849309222d14474863f05f24aec88a88d7282e145c44148d7837a396470a8edb11ae3ae235ac2a7016e03b48f087d523763f442b0924723b211fc248920915ed03ee35a80e501f6214434f80b7054e07d42b287d50a0a1b945e5d181221a332a57bcf6117951ad642886b5011e3ef235ac0f101f6214434f8513054e02dc0778fe123760f2c28283f10dca3fd45e58af707de300c58c8bfb15f21ad47c94af79aee07d457b9181069a19e4886941712f13fd607d80b7054e3f842d385e90afa21449108cca9fc303bc07d80b7054e11043ea856503e9256e5b789e481f70a9c05b8577000e3f8420d921d03de1564428869f0a26169c7e889130bc23e5c28284bb0c82145c1a6835311fa401c4ad9321278203ec1d44fe1854e02dc2bb800710a21a7c7f04feb899e1b64210847f0e993f862bb85590b4e3f4428283bd1ee61104372932111ca18f44ad801322251cbe045872f0e66283a7decaf90e713e9619c87389f23022c39989b29f1b2b940458a0e9ec335dc3018dfd9bfa396207dc0fb25c13c7628982ee90a309d415380b70b4e214441685eb0bce36f42be80e501c2173c2a686410d2a36e40fa4851816e0a9c2d385e70afe21442f54f018d8e4412578cf17191a0e64786471995e21c6275fcf970c0629a2428c8510a99385e639820518c12f5674182051c2d2c0604588fc91cb0d541ab8b00816f02dc15388e51cfa15945ea4e7da43a0c1c2d681bb200e4c9a5eac2a711ca06ec2d680b7243a0c1c5ea8af91c3b07d4700c08f0e71)) (q (ReplayFast.packedGroup 6 0x22c4ce42b18e72073e387812b1572176c0e782b10652278c572823b06450ac62e185db0e1e1a6c18186f310da21c443a8faf107a1f4c19186b90562278c9ca8a0e839f504c0e742b18b86181a11dc8d110bd073e095810d06061fd40e7894713c60ac47d589d4839f04ac08687f501160c8c42f8fc104762aac7df8ae5039e298a11dc32310be3f04045884b14c504ae11d812b10c2067c92e423b821a04ac11d828d95de022c50c423b82560c0c08687f504760b544508659051a022c4db8b05058a0caa146c12b021a1fd411d8885266621dc062828c85ab0b5404588b3116a40ba16ac909120e40ba11dc12b047604ac3ef428d95c2503c56c423b8116495a095c12b04760a34939812a851b04347e3828d0e76307a11dc2d50e2204ac181927302760c84045819f203e16e41858329068608ec4d845b99f56267a190c12b05aa49cc80f813b0e2213c419080651f5621e480b8f87145d0c864f28fab16dd0c2e278808b0d36196480791f7202e27ba16ac12b021a0b54045819f1f56268a16ac727021a27a416a942a825704340958b0d0616022c27883030642170c9c9885f1f8219bc4d343218d3613c41818fbb10da3ebc2e1939286170434095808b0642069c4a6830b011622e445b902e864304ac045810d0b8613c450b8321115227cc83584ff834e2532190c08b0617067c4d1412b821a04ac3fa84ff0d360c842788303061627342e1912510be3f047db89928617043409587f509fe0c845d9832310be3f040cc830a89ff2fa4190c2d50642273418184f10b86449442f8fc114c226a2190c32109fe237c470902e89ff0c8c42f8fc1175a42b2190c321034625a2190c32310be3f04530924a85ab0c842dc42c392e213fc4b7412b8256043416a82c312b617540328a268bab13c418185c3224a217c0328fc10617298450e42c395da019451e412b821a0b5427882c30b720c2c34d8969155a1964252903310ee41ac18f8d6702550c2e161810d05aa13c418185b90b86449442f88671f82207453090ad063e29942528509237e40cc18545b989e20c0c4be85c3266621dc83580c51ace2b6c15b84c085870b0c08682d509e20c0c19085c3224a217c7e08a6124990c860d189e88587068c4e6410d8b720b0c53e810c85870c84161810d011616e42ef8729128e26744d984b7020222b445586611e6e2a6c046910d092604e4014828d25561a4c413858913e24dcc4ff92e1228a3dd2190c1490e720b0e161810d011616e464f89468587043404585b90bbe198418188ab0e5217542e183391fca27542eb82c313660c84815834f0c421f4441e939f159d16e630b85b90bbe0434045872913421984278819f0b8612dc886828d0d26209c2c492a90ef9185e39c85b98bbe504c2ef810d01161ca42dc808b0f5516e63308fe50bae0ce4045830309e2069c8ce80c501b2170c5018942878f23544a0427f834e25220ffc617117904364ac83c715ca04345588a370cc212dc47e8a63020224040468f37221a124c09c828d04fe1d8c01492ab104e4d4c34986bf15861c2c2c481ff26e62cbc56a86ff25c23dd21e3c10d0bbe0f1c0dc81b7120e249c27885c3011e07d42c4859d255223aa1e3cab124ce177c330810d096e1aac0808ab10a26023479b910d091204e4146827f0ec600a4955882726a61a4c35f870b0b1207fc1e38b2f09d21bfc27585b90b762acc0cc92a913b52ace9548a2e9563327c086460d837a06ec2df45bd8e4e16f2185c30b12e116f68c191e9244d0c2e21e8435061625ba27fc509086a0c2e7fb8972851710d42ee860c821b1ce4086866d0b7904360868977051628dc0ca89e2851704344ac828b15c9043639c810d051736a4145410d851625644bc81a302190a2e39c8ab312b22b94185828b15e10c2e5598ae713c613fc4ac8ae50cc2240447e8303104e2b0c19c8fe52556175c2e18acf0b1216648a28ad508660c2a54acab1152a252a558c1a315612ace92c85df15d62bdc3308827156625bc901881b107a1ce43308fe50bae489a575c5df15d62bde145873915e31aac9e7833902d61a1c8168f9f03e92bae27885df0cc2209c0d187391ffe276c24185c30d2616249544acf8d26120c7b34ab38cc2209c21e896e92b319c44ac4a3b94fa2b9a2efc5df114225662ef8a3b12b22acc64f8ace92b3177c51d8ab311a61cc403281a712b12b3e04589a1833e2682559c5df147629f60458a109477177c57389e71476327c92b4a3b8bbe497a3cbc1991475177e46987970bbe266e4f28a0f033e267a3cbce09193e1e5c2528e0914fa177c1818cab1566096c4c8898d064219fc312807b13352ace53e85df16791e5e7048c9f0bbe1e5c4f14a7d821a177e0458e090bbe29f464f8a3894fb022c2ef923c8b8f171c05d84ff0a12205c3f58faf224e46122efce09193e161c70484ff060629f403285c311521df4048807b011629bc43d85df0d7129f62c38a7b8116019451b4a1581b24a542498190940710d426041a18cb606824ecc5f7121d26564b0890e92cf13f405d91c50b8a43ba477d02517e9058e3878162919f233c49c82bd1275025e017809691af040c7f78b0e919f0b0c16489ba914328540458aea90d3280c0458ad890c328ec04589a084e300dc138485191de022c4504805946a022c4cd477d945e022c4ca4633904e) (q (ReplayFast.packedGroup 6 0xd4c29b85290b9a2b4c39d87f515c2022c45188b50b82421479f844301de227c8238cb295c30c2c44dc89b02c6499a569cad324822b66394926895a70c2c568d43524e92b3e25191bc9583176c01f434b869601aa559c17f12492ac670182731dcd21d618d863f10e92ab63108b42954f13c496a418796c6061c8334aa38cb63fea4ecc5c513f126564ca89d895433b145508e43041637ba550c20304223a9243fc87f153727e42178a859b3a27fa4fccacb011627e243fc43510fe10ec53ec08b13e929ee06f80f094b3067c4de4a3b947228be91e89e4940702fc1e08eaa93d70aec16d82b8939f058c04449a7967e2df2199c9a913d20ccc4c949a3a5062e9a4d0cba725022d724c4c1dd260125f61058d4892f325e465c82151aa125e6108820f197d25be093825c829b053462a820b282d11b6142846c92d741cc67947dd937e1f744e44969a4da28424b0cff9237e27aa4a7c94f2131257e28093f292bb129c900495b86c6111441f413f8022009c07c813e92b305949af494f887a273a49dc0c91af5247e2219292923315648d249019396058c55048f79276058c4b548f38bb61752475d10123b923862c98c0c810f021c97348df853603e414946638cc612cc8a941a58606069246ac47f25f90fce26f905b0afe0fca43cc72d10f123462108423070e31ba467ccb71942115462c48b9a00e43aa3e5c95f033224da236c2830f9611b2455c401178e100a450c43d269522169a9868f22b23fb243ec163129d1f7e2ec917a861f0e045ff830e82c7104c64f81628e2f046c3ef4413910a1cf413a84130116058c43b933315b617ac15b8ad288271c6c45084128ddb14c429b85e720b1104e0b188770dda058c279808b1ace104c47988eb240e4ccc15b91f91029104e2098163082a10aa209c1630116104c47988f726921eaa209c1631172221443b816320d6058c279808b266640cc7d580c5063e1c5c455887d08262a140d08aa29173058c43b841502c604040b588b902362d8a45cd10d02c522ae5568ad7158a4f6c53248a1a0d6058a442d41302c521fe21d843511e64324563487d81162a1c0d08aa68c570c6450a44c1837a06dc14942c381b2502a11dd1e90fb9071600680190bdd065e0ba81771999058e0b181970e1622220cbc1a304763eac0cb85f71142058c045897912d2068432d89750672071406c81910cfa3db42418493252a1cfc4b8850311090716045897302d622847d58969032e25e40d089750cb608ec2fb81630d5614542798879086a25bc9a79167095a25ec31085031fe246c47ee89190b7d065e0d18163032e036442d419782c61984045887d10fe0b0c7f285d7067205ac4b98435114229dc4bd83150d561454279919d20ce03140e28197098107162eb8973086a112c280836f1f0613a42f483b90f3207144b787f1102a3fe2161c8a102c613cc0458b0f12ea126c9de897b0c56425c16148a1811608ec0d1896290bf0c4403541638346058a24cc505252a121425d43ef888646520b1c08b114225f411d896309e625742ed927310be25a4425886d10e221cc0b58faf0fee20741618ff9093212944b7897902c625ec28191cd0c7a25c48d783ef2485058e04583151946058c31091fe910b45ac8d74879887a163460848678e362b421f7c0c501b246244b942c39ff20b0a11dc31b07de219c11d83ef063621e414bc339052d21e67e6873d255e21e211dc3ef06361cfc57c83ef0346022c4ae897912f625f42ed823b06450fbe04583ef277a22140d188a18e3625f2442c3ef277a19347df88798346217e279808b12ba25a44be897514c219742ed832f0936217a1f7c08b10f2406c1f748799f7e0c6c19c82ad1d1e19848058fe50c1a06442d984830402008c2ef864523962bc21f7c1a31f7e05ac045831b09e621f443f895d12d225ec18b85c307de25f419c86ab055a3a3c330900b1fca40b412181910b66120c35f8f9f0bbe07d432291ca87df0fbc53048758d3e1cd488586e51fa61a3a433c70b15f209d242fc87322f6207421e82c290af346433b8d46906b3c9477247df838e0a6a14bc881052e3a3a3eec72d10ad1f4638e8b04854b0c6c15245198116146219fc31b067d1d1618d87448f571c6ca07470f8116233a2fbc9610bed069618d81a486471c3c1914145828a3f5a3ccc4b314b11ca604592c48e2311ac627410f8636043a14cc31b05310a5618d829485370c6c14d429386360a4a18ec31b063907f61fe81fc8d431a844c4403b863600ea02fc31b00bd0a4618d82908bdf17bc09140218042247a1b8c52306e11af600f87dc8d73022c58f46af8636470a0aac04302a905863578160821b043495146178a2a1e62303c7271695177e51086bf0d2517563938ac089ef167457e406b8e1601aa18dc31b0219059e1de8441232e12ec0b4816716da00a2264c4c903a20ee49bc43778936129c4a2432b8e3628f2161d1bf05850c861de8441268a465c233430b915a022c48042b19556022c4ea419b8336290a12dc9a3011628f20e7c3fb07d504ae67f82131bdd04360958a3b025604340e78ae90116284a0e7c10d0fea073c09582d505620c2c4f1825b141d0c2e0458a7b15c90ac609585c3039e043439d87f505620b541bb830b0d360c0c50384f70d7a217c7e0883513650c2e191885f1f8220d455c42d5946e) (ReplayFast.packedGroup 6 0x5489e4467802a119a577c0151fd9101e00a84068bdf00542f74aed802a44aa575c01523452b8600a92ee95b300549704649802a1922569c01515fd2b4600a902e9077005441d4189802a0622559c015216501fe00a807e8c6f005431b46bf802a1afa53dc01521cd296600a92048ec700543b14a55802a419a526c0151f11166e00a859a943b00548a247ff802a1ffa4c5c01520b5255600a8fce928300548094919802a3e72478c015204d22be00a90068def005437b477b802a3da22a0c0150a8100a600a802882574a443bd820702551a063408e8b19fe083c6f74847930225040b1819912a51d4664685f9191d187e0a88ede8a5714ac9ad45fb8bf638dc1018e9c8bf708441058de685db262c4578211042a336a090c01501d6030409040b181d602c2139c0150bf502de37f8dbc80d3048c0938051284d018605b82ed0daa1b2c24a84830d2209cc3a8827500d21c0c7e490ed0e260b6c030861f1fa207d230fc015092a187c12781ff108e3da23a8c0b70daa1b2c2478489049e2cac6128e0f05ca0b8c66c8e7b07c21f1c47842ed863a02da139c0b7063a125424180b70daa1a441398c250e2643ac13a4273802a02dc127849509061b5434885f7026e1b7c36581ff00c209cc595861f04ea3f2403485a703ea15dc48c4273849e17dc09b80610272123c66c82e527720f841f283c1077a0fb453d40b98daa1cea05bc24f04a2097466c846100a2255405b8137024e120ca138fd50a024bb205bc46104ba00343a8870b12aa01440218049049e094466c85350a5e149c24785d1017219045da8ab126421cd405b8b9f01e102de2c485050b76093c12e825107ca03a49dc81e905e60bb41398a1d06860ccc43580b6943b2954526486b8332008a05bc77d146e02dc4c94273849e29641398dd502fe089c4358a1c9563124c241907884e735346b282731abd1d464aa825d049e094466c87510171255612e8461049e09440248ccf19b2003c4aa4a5994aa3b5a011c24f0045292e189830513cd1186127825d04a203e42308122932f084410a8cd288f34344667426984d22c5c70a426984ca09a4719446184ba093c1288cd901f2118423c84830252509c4af92ec910f292c43046ad9462022c4cb4479802a118452c824f03fe09741288cd90d5a11e407c813900522ac42808483284e2f6c09b82cd17b6221c0cf882494b3005412781ff04ba094407c8139185a00a2230c015049e07fc12e825101f204e40148cd90d5a11e452c846115630054247848909d220ec0578cce94b30974127825119b21ab423c848f09121b8c12e824f04a20f8466c4479802a07fc1768763027211e252acab104d209947114a539ace2b0c2198ad4948b023c0ae8135027648424b0c96117ed287e0cf880493a3263c5c18bf104c22f424c7c98f18562e824c7c25304da2f724b2cbf7174e094c5f14961974e09b461f4931896e1a4a48fd1911f5609342df49099212345c1308d009213094c1368d08920b39241028d4691e3081468c48c99a7a38f41028e9e8307467446481831ecd23b664c9353024d237623e848d0d2123364668e7904a639b2466c26d04c2399a45fc581000d22ee561808b13e122de8c882db212922d66f5820f19f51a0645a82030d0122d670f820919c922c64588e1f19ca085472148b194aa08441078d42915f38bc1078d32910f170c44348ad8732362a453cc2d21a1228e45188a71d62098c77e48a7914609bc12a8ece9147373c6d082571b5d227e2b88ab290fb259443e8938913709b413b8dae9127224c6bf4895911e37b2449cd89041a3302447ce41041a338a446c88d04be09ac90782071ccd223661a82071b26094c6c8488b97222e4c27448878b8a2912415cdf91c66095c7034729890212441d983f107691bb673d8eff041a346230ac043217117367a48e99040e38c2298c2051c1d07fe29886b503fe14fe0b1889883ff14c40ff86b48a6314c435a85cd0a7d1756194905d0cdd1736184808b037606f4447819f111616fc45b8a1b1f56225229fc53f011622ca29fc4750a7e022c0dd81bd0a6222dc0b586a521160c041818335112a286c447457d811622ba29fc1bb037a16fc23a453b82d6422a29bc8cd1cd63632298c89311ba058c45d4529802a169c2be905b0a82185437244158a4646da1abc4d1233d0c2e045830b15150d564d2808b14a5035e1c480d725790d4e04589d08617058c98c423b8476022c98c423b94b2263a00dc01b00fa009c0ab41c59516022c4e34089841e379a013c015002e0712011c311011100560118015011622fc0b1830a802b008c00a80270a0620ac44640238046221c0324027804e008c44383530a6e14c429485cd06aa167c11d88ed121223c42c685c10e7e3d4a11dc08b0a520d4c1aa80270a6e173445a88a30b821cfc11d4355802a247c20a423b8046221c1a985310a52167c8f58f52804f0c2c1a980151b362b42011c3532739007650f85d4802b221c00a80270046007429d88a7115a13b456c83531162129420a835706aa4a5406c8fe3084e258444f85d7047514ee045888706a62414185816300ca22fa1a9c41506a60d5494a9269082a0d4c1aa92950e510d4e1a9830b11361ac429d808b114614fc9d1843b2306206c41e86ed0cc21cd47e485d7258d1bb637680e912610d4e1859433082a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x726249813702864a5449e89cd13be129c197865d086a2a9a0d5c1790172008c3fa81b702d606ac24992950bd60c741bf41ab8fea06ac278822f102a3fe4184938f03163f1406280d90bd60724192883f13de3d340738af8864b111486483571e990c261178815034e13c47fc893f088a0b0c2f58325128508be34d8fc10de619bc18f8193018a036477b89ae83571fd44d9866f065221c43d781ab128e0ee44e38309059217520d5c9b302fa05240c580c501b208bc2f589ff0356038407280e90f1e351465a8f4d0eb600b402d843300e50ee618d89e30fea0dfc8b885ea86ff0c3479743359fc6250a192c4351e9907263d5906b13d905e60118ba1142228644f3817909a6140450581a7129604dc0c580c501b21eac4344179836e0fcc05c80230fea2e8450c89b70bb605e46a2831d1e5e08541048f590e8e3a9a0bcc5eb1b7a1dc49a240238046022c192817901720f2c0e486a502d6104424c907303da07bc2f586b71a8a3a9c7a08f551aea026c30241c9817205e4282831b0669008e19281c913c6008c0e4832513c606940bc850501720cd6352837e83930c940bc80b90796058c4f481c9077212fc262869902d6126483989df086a1044236930322e60044022833508de2f4448e87ab119e0e3c222891b1a6d0cd60b586db21160bf419a921088db058c0b5849913be10d44f48505080a1b84222862113b624747c3836913c9104661091a120710ee619281c902f202e40db907307720fce05f80c115a61c521dcc163137a19043c089df082210d44f294132416235c0938ccd1b9236641068445116e182a0e4c1790a0a02e40e4831b0d320dfe37282850a7507260b1837f13ca05e428280b9036e071c0e48411088203642ca83bd252a465c23f849107e6036c1dc43f3a52a11fc1de8fe30882465c18d81b7017e0fcc233846d04f9104625289e90f02277c909843510e221cc3fb881d230614244f084bd0c6e4a9c4ed43f38a0a06dc22080d90b2a0ef494a9197169a14a423f83b987e62d2a1bfc31b0a0a02e40db863f168a1b943518406864b0c940b1837e864b09d428280b9064a278c1dc904110be2a2a1dcc32506362a2c57489e304ea02e4352816b06d241cc24c8bd128262b5408581270bb217ac6e181ed03de315c8718bb11b990dfe3998724864b022c38e8a1282f3141405c89170d4a05ac95084990bd60c9437286e7167e46045e38057001e45cc820827518722ddc5ad81790d6d0c9648b82dd030502e6326873b0172014c5da804b0c82013c00885050e1606dc39e87930ee60c0c18d86d5139e101420484290772247427f8a1313fe27c40718947138e0dfc16484110ff61f4c1a783251f560ac227fc9cf12662dc427f8b7c9267460c57144ff939e20543f892a70bb213fa48ecbd113c6277c4ed878123f6460a3b9c0b90e161dcc209808b038e008e0118a8a8ee71cec05c864d00a62ed402586410e16218c3b98bd113c627a44ef89db23061eac40a80c50fe23f04499902513991dce385873b0172014c0258641176a193445b873d123a1dca3c9c4b70f252476029804b0c82504c0e38ae310c624748c188171ef620543f885050c1616ec2048db707721ba43109177141a24fc08489be941b4a9c5b847738e7602e40298bb5009e1cf45039413038e14644a38773138e0b246d3491d89fe17645b848b790c620dc3f88fc1116e278c50989ff13e20dfc9c1891d018a409415848b79082207441b87f1230628344fe89ef0bb23fe425e92a690c720fc4ff843313e120fe21e843513d9193605c8053008a11141d8859d0e790d5e21a89fc81c7284c2ec89fe81731cec05c84450e7a12cc071863f0126218a071d073107d02e6326873d176a14140db80b906ae45fc07183c1017e1022071c0e328260d5c2828ad30e2a1024272824501aa00a409388b68e2b05ac9d440e38a0a038a1abc505063618fc071c6e920ae0d5c6db80e3017e0916569818a8173193439e8bb5036e159405c85c90d9a1b0c8b98aef17760f04569824500522bac06a81e325ba177a122c1b722e615942e48aef17762b4412286bf0e2a2c1a5e8c9e108262b725ddc5c90a0a05ac88285de8e2b45cc2418fc5036e13940c580d50052245c38a905f21152ed6905873c8c9b09f439e873b0c9a41ca5d9c52d077e29ea5d6c0bf02d221525d0c08b02c62b9a5c8c4ff14252df60d3893e96e3069c4a14401a0e610022d8c0d101aa16c42d78b4a96c70a3c8e59094969714548c58b43836e00a42338053080511b60db88f108da425259fc06b18251e5e6858ccd04c6351a27bc6ad13f206640cf89dc887f2b9c0b18796812b02542ce82a309ee1a3c21f8f80964f01ac7724b1f81c2467258bc70b0fea4f3c2c34b0da74e00a2583caef0d2528265378a090b1a27ba582ce5519123c1478393eb1e1111a6234896a8ee71dcc4e3423d847a0a4a580cedf0cee3c8257fc0c114a923364668ddd1bda095c6ef4893840a2422446c88d04aa224a57ec06b1e592bee93d81ae830f16cc2a04015802a061a1f9c01507e5037600a80dc9173005445c4885802a22120b3c01502cd177e00a85de864300541904923802a248a485c01512151bc600a86f095f300545dd4ab7802a2ada010c015004123d600a88f48f2700543c9442b802a10aa1b8c01506e12bde00a910e95e3) (ReplayFast.packedGroup 6 0x1304583401d8e4e007242ac339123d04fe00f813e86670b6419945fd8e1617f215ec2cb0579214e048915e908b0c4452546578866195a04bc255012d0dc62938370830f06ec0c340d780fa035a260c4c103fd0a4614881fe907f06f430c854087bf12fc1ef45ef83fe17ba35ec4510d790dc6009837089a3134487e4829957e022c4f647fb81160c5c1888a8e8fa701b401447d185064c0a3d7c393073631d41018c628f472c243d18ddf042239da3d1c2030416382a3c9d1290002301c1038b86864f255451042d981160c9c16c89b8864f0c9c194825a8f1f022c77447818b4a02749ac47738ec60bfa38ec9e50e1f2b940e78b6e857b022c15e89d68e0b022c4d641878aee061a337c63f0535181616582c107a1145e38e858487a32aac0b189cc869b50e41818d83049e0c7409387391f5617dc0d28a770c0a5002013cd83004e093c072808f069a4b64613434d9c02009a0e7cae502c62792013d439004e0c7435283e70e1e20ac6c1898f0e0a37ec0e786d70b0a1dcc68341cfa8720c743528d83049e2cac392834d0a2e19bc1e88aca804f0f9c387882b18ba360c4c79439049e07fc18e85050d4a1dcc3828dfb1a0e073c7b280270ec5073e2dd8d0701c2073c6a58df702a24eba3b9d439063a1a944c787808e1f03b43b9870f131e50e418e850505d21e0616e816185ce05823b9d43901da19bc07483e70e1e0b748ce8df523ca1ab41a180bb13251c3e3828d0687cf09b412994391b061c3c4c7824f063a1a943828f85040e1c9473686d705ce3ad48f084e907ce3b4c2fa8ec68e4b1b8481c871d8a06452a387c25304da263ca1c866f1126084c7368ecf0e1e16b436586df16211c5638a826d04a62f7a38acba304ae2e02337c9090cdd1c166c1825113a21c3c36a8b2b0e3a1c142ac86df049e07fc38a827511ba23b481d848115de0b4c07b806903e6057a38ac55904a21b2c36a824f03fe1a9c7d185410e2a169c88547058dbe1b5412781ff0ce209d428987bf0d4e166c16985a705be1c1238ec2510e1e1b54595871d1d5e19e433a82531c751c76128870f0daa1a3c38ac2510daa2cac13a85130dbe27445e6872f13ca16fc91f470f863a094237dcbf304c22e12379c4b7221a4adc66c46b98a263e0c884469989624fcc4298fde8cdf334412b8ce28cd70e641c98c848c9b2cac11746379b0608ba302c70b139d13fe11786db0daa13fa2eacdef1b3209dc754403b88f600ec34645b188722b0a2d7c08b24b515fe1fa88448a6f14dc6c38e3304de381a29bc5371b8e09b46d6453784d609dc77a44ff8a6e37fc27f8ed48a773ccc71282771b8113d627a8e331bf2098c6c344f589ea3b1c12f8dc68a5338d47a782771b9113fe13b8da489eb098413b8d9e89e3058c0cc86ac88df10ec21a8a7d08dd1266529808b10c511be21d8435158d11b651b84351465104e529813508da104c2198a4088db10f421a8a3e8827291c09a8ad48823290c09a8aca8283050437c43f3944e264c0d08a38877304d40328a2e82830c6c0ff80e125b242ac999814108ce0eae2e289f902c62c8a1bfd36515950d5e1ab8de7042633da1abc207041a33721aace751df20834689433d857a0b2c51541358116067c19e8a0f026a0d54629870b00c90d56045819f067a283c13a8064867b04d4a1d9354826b04d40cf82b0861f045c0144309812212dc0bec443061d04d60cf8309063a08bc15e829d02fa0d5419e82dd26aa0d5c39a8a7706363cdc88681350f4640ec8e3916516610d561aa835782fa022c35c8a0e86ab022c81a8a12861308bc1818a1b157108be18d822f038909ce8398408845f09cc18d8309045e058c4de43258e3610d483091b8861305f41ab4273861205f4192831b011609cc4e4432586120c6c1bf89010cb20c9418187d106a90dfe184831b034e327c43e4357863608ea192c31b07563eac184c19f045d09ce117816304e6058c18d81a7282624e2139c31b137908be18d882914450726569927100510696387893d137a0afc4e641798e4e279a063cecb04f902e6063831d004605e405c8505034a07242d885e90cd643b20e4c67d00450696011817901d219f20bcc0c700461bfc05c80a90a0a0c6c355851502d605e47b690250322093424485bf02c305845884179a446247a063c023018e14140bc86fb0dfe3a3c80581910b66122426641798046031c34f8505036e1b9c734852921d9031e0d58023018e0ce40bc40c7804619f401186ff018e06ac0bcc0d5036e29548c8805301d209ca063c0230dfe06dc063800d1499031e01180c721a23a3a063c1b700461bfc7b6846702d2229442a40b9877a11048cb80230a0a1a7c24c81691695008e01180b9088203641de9295232e124c1c388d10bce2eb42d784f5169502e62f580238172031c045841315d2072401187f5034a05e418b8f2e8393175c2ec818f15a9031e06385d7031e1ada0d5c5650ee1031e0bc80b900461fd40d58a1313d2031c22080d90b2a0ef494a8fe30afe27cc2f3843d0b4e170c7a540c793720f2c2f58a05086a3d3407680e901de35146be8cb5018e00b40d389111c1906ae0bc80b900461fd40d589e31352072418485eb13be10d41178f4d094611144ed430993c61fd422080d90b2a0ef44688fe31b7a276c21e831d0ee24b5a117c4f10d3610d428490f91029)) (q (ReplayFast.packedGroup 6 0x22c3fa827503a218fc545810b0662219c0b2839d885e0eec188896683a3022c0ca819912ee074424e8ac30662219c385827509f22ba4238808b017617141ce809515a907c64ac80c503e10e761dd85d9085e1fa47c541f18122110c53a83ef009a03c20e8c08b03322ba4385819512ee09d460f82b10cba04c43c684b70662219c27c844902ca143c0e887fd10061e1440487ed12b20df406280bb0b8a0f6c561809107be13220e8c08b032a06644bb833110ce1fd413a870b01162ba460f82b10cba04c425b84f90892059428780bb0b8a07c4545810b253a11647be8ac306b21de43bf88090fda02441be83df178607442218ad483e3022c27c8453209e40ec0f8810308b2405c40041f1908607c414d433183321fd413a86910c7e0654045870b15d22a2c4bb8331155604ec332905110be07a44f543318c7e022c545850508a61124098865d06620e743c28959018a1a9442f86db08b62b0c24e900915aa4d1488d8b4c88b712dc0ff8091088a0484078439d8216188427c816501161de43fe845b08ba12741ac8ac3073a217c36d844508091a4632f8199011606544bb870b04ea0c6c0ff87f50a0a1a9437085c90b96198e57793528cbf1fd4282870b1fd1165e33184b30d1e1a442cb865f15d9219e045886713f1260e0de8013004a0a1a4b9ce89040a349a482c9051d5124ce4b9842f12e1235e2ab805b15f522967b787030b4e22ba022c04522451f5e57a89330422080c63d479784223382311ce35041e34da2f0c673041211322d1ceff042a34622a2c8a50a43148410a821119ad14865388e1086ab235c2f042a78f2e08347ad8ed104c6374210dce6f1b32098c75441fb9c8e3a9c1028d4483f337941068cda8363243c1aa81b103da0a9a0d8c113121e06c40fc820d03c6392a0fcc1e319cd06c6089852100660d442a281b10ae2016c9f581fb27d21f5c677820b0b46086c0fc8d0d1a1e08bc16d86231a011f5e089852100b60e64019921903b514864878521041a08547398a2b1ce114864878d1119de28ac10589be83f71e7c3ec85c5262d044e4878e771a2a082404d8edf045e07b451582a71dda0e6401683510a92148477e81e31ca6016c4c1805b0ae206cc9f48f95053a07ec0898eb10c4708cc11a800a8a43082476f8a2b1dda15241cc82091dbe08bc1a881b303c6394c2b8882f0b1e18a4311835f0fae147c29081fb1f2920be1cc882f0ebe37ca483c5490a8e151479e48b39166022c483491d83da24724bac975089644040f78a2094570c6c8394a21890a11ec22293149433022c4fd4a1796ea30c41318bd892eb07bc242847b03da0eca4a2c9750116251248ec07709c213542428487091211ec01a8db091af235c104891c9427080c59b4a0d941a08141048d84941b36541078d7e93ff285c0b18b0a92d32e945d384e891b7236c33a8e490cf238ea33ac6770cea38f24a6cdf11702009a45aca9512d11f3645a87cc81ff03fc07b8294916b22d4104820319c10d761ae894c93db319c1018c78939736140a58c60880345cc20049b98a5a148c4dc43ff87fe0b4c51685d10d861f1a1ffc6d307fe174a4b7c05115b11ece4b787b2939310842118387870e179a4e3c6bf03e927166b88d53040635724e1c0512225235e46b8d0c914b3884695820f1e11060e48b88a50b6a060a4e0c5ff0bf2246a4dfcedf041a34324deccad191e082c63c466b873619ac77549bb88a203dc37143c981b214d41e44273922e1ae413949b9895e218a4d9c345179926960f683b0932f265c219843d1531265e54984351521263e4768f2092fb38b41088f448fa7122424284510fa525e623f848300d9250676d8ef30422381a38fc71f1575247e6ad8a490422247a463c8c7127324e410582111bc924e674b82031c5d24ce62d820b18d1247e4be8d5a921334cc1048e9691d323a448449018d8628b2476c8ed19ee085474e48ed8416082469c441791da105a044ca6901120824480491d9bbe33bc1078e70923734fc794820f1c7d24466038b51041e2e62484ccbb1972080c65e490184063372177c91705dd215e965820b042237b22fdc5fb149d19ce3398d3b1a2619d469e467390ae19cca1248ed932e34541078e0a91af33bc1018cd2906b20d47928edd0ce63b8a439c167137902260448cf68fbb25e454f471f8e3e082c1018e208e3f378c1088e8c8083010402481568d73015c00791728617059c185465782c62a2a185c30b137910b6216908088ef1c7c23b44ed94462a34396806486a74a7485d83da82cf022c4e3816706a50b0e0ff842a82cf022c46b808b138e022c32b89cb0d561ccc09b8fc503fe13b44e186b901b20b0c40b881b03164b644df8f7b107a134c27084e512821f740b385d71382109c821838902062be494e89c489db022c3998137134a41ac439428b893613b48c1828b102e16247bd932e90e717744df87dd103b20dc42087f1103a49f425e8ff88fbb3cdc3ee46578e66022c4d281371f5626ec0ff8a6110e221cc3fb881d0d72270ca048435138242ac8c180c5138a195c86489be91bb1cd4885904b0d06178c48c46b9826e022c16189c70d7226fa46bc939034e271a35cd14103fe022c56789c101b211041de818b25b2465c5b680288a7b3f1496c8aea864f14f419346a98d521ae2467c525176522de045926090c7) (ReplayFast.packedGroup 6 0x13a4057812a8893112c3aa4419812a04aa199c22f12ca30dc5d382e325190c3e09a873105a90b8639689e285b34244054844b0ca50a2609e82890a2607fc30a83af26da1a5ca08909112450a262898493092212141c0881f1f9109ee08e830e846b0c6c07c82db0cce1c0a0b2c89502ca08141098ea2821f07cc17c40fd890e025206bc03b1009009e01380d70c32043a06bc0fd0e7e009c18d827b05b2336429780f901fa0a2439e859f063604f411a81e901ad0b6613d86d5004e03f40f7831b05c60b6c39e82d9250e1ce216ccc9f163e265215cc13d177909ee07e873d0dae009c14485130cda4cdc2bb827a804f08bc16c86d103de0ccc46682bb13a2360c36286d70daa03f4385831b03fe1cf42df873903e607a415c8027016a243c10380ed1eca161422e8e071efe242c20940278e7208bc6c1810305760c6c10d802707ce10646ec829f027a12c41704333845e07bc16c86d10576274436286d701290b6607e873e827b12d4256812681fb1a2c34381ef0e160c6c181844908b60c7436a86d70d8a1cd417180fd026e050c4e7813d034a02d40a0890e81fb0b6c17282e30e724a1c18d80fd02760934247822f08b2261c19982d90e9e22dc4358ac11479116e22d831c84f707a413d445b88921a2c34382db1ece116c18d80f91e6e01a2224c59d0b261a2c34381ef05120c6c0ff822f1b06274415d831d0daa1b5c36286a10d7e11c417382df08321122238c31b03fe13a455b85b707861c64223858502c1117618d81ff045e3d9441d445b9f961ce209ec13d026e2ef222cc31b00be230c1f5920a889307fc180890f01ee145c0908bbc883308bc46682bb13a20c6c0ff834d04360f9c44781210a2d048e16a843b0d59035e5ff8381088607fc30a812301ae00a21f7d1030a2607fc50e824d003203f489f43df805a01c21cec2bd13ca0b044e642b98276508415c437f9dde36ac1318eac83f307e444b42bb8e2a0aea198c065065f022c387432b834e281a170c22f05620b84195816300750cae4a789d685c329bc4e9403b845e0ee401d808b07e50aee37d8bd285533bbc1308eac851315742ad85590abe149c29282890552166439f82bb250e1b5c9f9873d045e0c6c66c8c2d04022cbc4668a6b0092341c487889304ae225215dc2890552508409d81e905750aa615483370b321cf2154c55f0ab608bc16e82db119a0a240a4855d0ab20aa417080b5121e081c07580e101da35347028c5f275e20aa170c5990e7d0afe18d81ff06550aa6154831b0abe156c1538fb5045e0b7416d88cd05c20a242ac81ff04361c540138253057e1cf439d868b0dae223c195c12122950afe117855f05b6156c38a802704a6148c37f8e4503c2376414f821f0b320af452b42a9851215742ad84b1284e0c72144c55d0ab6157c18d873905120a9c093831d24160ce439e42a78e2608ba144c73905120c6c2cc873d11ce17da144c31b0e72156c2ac855f0a4e1494117831d02d61b141448d8306022dec100428986360b8c47780e1121d09ee18d81ff11f227ac2a0848911c508d635382db0c3508ce3fd884510e5086e1368257129907e60fc8d0904aa345a0fcc26f04c634020f8c4e912d209dc5bb41d1854e086a0b0cbbf02c2084c0fc41c1873215c4417858e82f703e4027824f051204a4388831c82cb33f41038d4082c3336c699820719e904ce1cc8f46807700ec09a86f4807708bc16a8805133e45bc4c8400b96a600ec38d800b13d104be1bf8a30816b1a94117831b17de2fb470586d10dae3bf444d82611d620b8c07c82e5121e0fac28b91c712be1ea204ac2dd05c6058201dc9e3001702540b282d51f561fd401d8165011609d431f8a8b0c7a2b7431088ff11f62ba41588a630bb6002c0e8897680170cbc32e8311021613e4224850d0942255c09782bf0f6e1ff44038233046a1eec7e088090f721e0c09982a9083215d413d84c70d3a070c0e0817b016a002a0e8c165012a0b54a098274832b12dc470403b8116059438587f5012a0b5413a836915ba00ec43380bb0b8a13f40ca81d1248e07c43f783db07ba2b0c1dd8fe315a907c60b2808b04ea1c2c01d88670b8a065457488410d1e162430485db14c5074604581650e161fd404a82d504ea0da456e803b10ce02ec2e2822f02160d4c8708ac28077197c117808b02ca1c2c3fa809505aa09d41b48add0216141435286e106360654011803b07ca0fb4a09812709ea361c66482e3040a365a01dc09502ca0b5413a87f50b921ad42e58aef02d6141428a870b254201fc2c9803a832b022c0b2809505aa1fd413a819503a2294c1de9295090a4a820e8c6b50e16165a0cac429012a059416a87f5011609d43858867087210bc5618ad51fc6133c27183c30dc2208c2e84165812a022c0b1832a812b06640e881650fea022c13a870b0d6a2b74257863d0a063fbc081809515aa49547598a8b0d4a191c370839d10ce17243314095811602540ca8976812b09d438580950e161fd404581d115ba09d4281920b1fde014422586b503e21a9448541f18a06482c31e932b0d3107460b287f5011609d40ca833110ce06644bb81d10c4218fc545810b07be2b540f88ac31eee4a720f8c51101162a2c085838103e204ec3328fc720ea055403b41f189f2114c3c682b103e21e1c7bd809108ba0d641f743df8332))) (q (q (ReplayFast.packedGroup 6 0x121426a84e1123a00d459b8b9503162d7c106873900020b8c16e8b7f17164db40aa817f00a22c4c1d98b8f07321df201fc805026a1f92008c6d700220b740c186d1004e00fc1618738807f004436286d727ce0252008c011007e1b1436b93e70e7a1be418d816b0b7e0ce442a888109d2467420e861a807f02d40bd86d50dae0c6c181870b0e6a171408e8739139e2c8c9a280230bd61adc01f411d8da2009c1614011816a05ec36a86c50dae1c2c00882df04361cd42e2811d06360c0c39c81270a2a273c2578ff124162c8c6e983e312b64d1424c8160843705ec36a80270636086c93985f70361086e08e8011820605ec36a86c50dae1b44117870b04360594110801100a20f649f99033049a0ee4402803b0c520cbc2dc424d82f61b4436b86c50daa086c01382210086004413783d884431b4436b86c504360c6c0ff8a55016a1ce40bd802706ae1b54368870b05860ee42e285ff09ee058422286bb0efa022c2c68a3884370c6c839804f05960cac9a085ee82f702d436286d70da20c6c10d9073009605ec070891d02820914110832b023a0c02052cfab063607fc16d861d049a467457f80a50791086e08986c50dae1b4401380e101d603b410d82db233a363c172831b00be04fc46183eb08be2d845c6817f04c1086e07680eb01c2044c36286d70da20c6c0ff822f0436017c0248245266620ec00d82bb1efe20ac3b185172822104a122c31b03fe1ce49a38b7b048909862458b97162a0ed43be839b1725086e3688636822702d4103811304360b8c000822185b60b9405a86c50dae1b4401380e1233a1ce4161814127ce0fac09f421b816a081c11781bf0da22334089817b8dae1b4401380a305ba060c8f0897f226e086c39c41138daa06fc368822f02260b8c22e41138daa06fc36880b5042608bc089817b0d8a1b5c368802705ba060c04a87390a26086e161873c82272d041308b58816b1b5436286d70da208bc08980b504360b8c5cd82210129086e11780b50436044c36a86d108bb0594136890e87b30c6c939812700d2265422f920a844330c41308bd882f7341c1308164816b1b5408983d904360c6c181870b016a49cc39c89950e6a273c0d28e0a816b044c0bd82db016904763688027058604720bdc08f2066044c1ec86d50436261c6f480271c6e1b443858c6905860ee422d82211aa203a40b0906502f5116e45b898c87b3044c17180b4869f04d40328a648587023c137cd611261086e08986d50da2086c161822f1c8236241378e0a85871b54117821b11360b0a19dc31b03fe1ce416d8afe85871b4436a822f0436373c1358efc8437044c36a86c50dae1b4401382c3016b08bc36a86d1173602d41f3821b1c810cae18d934727e629aa161c05f0636230c09f87b105ca0b6c22f903307d630642458c2f01c203b40758b6718520ed4596817f02f70e6c3be413f8636230c9f987b082271b1436b81ed123a044c16e82e70306245c04a8739220a4a2a089c1e3123a07b4161817b063641cc36a86d70da207fc013870b02260a2488687111ac247740819165009e0b2c2f78931027e2824293873d10aa00ea144c31b06060a249398739034a185c4e742c38da20c6c36a817b05864544293804b0d8a1b5c117832b0676030c81b92730e72093428a8a1701410cf602d879d27d10cee025808f2582306c86e432b80960c6c0ff80bf0df22b4c19542c386360b2c59283cb20e60b0c77e8f3d051205240478f9319610b0e18d804b059617bc07c9073045e0b0c77682571d850b2e5bd871118590b0e025831b164a17bc1e580f501f20b0c165873906573ffc01142cb8292023c7c98c8685870f2c1178257051205240478f9319010a2618d92730e7217dc9de802282f71b4436a802705121b4436a80271ea208bc77c825702f63b22144cf51045e372c1378ef8821304241954193851206dc18d8661067205ac80582ad1d1e064c14285b30906177a144c31b051216cc747428986363a3c18d81bb101a434400b800f06720ab47cf82890486271a144d0930676050c37b411d8512047439f86d70da20a249f9835926a20c7c013870b045e0b0c51d82cb00ca0b5451384f3094a0b0432d88790efa2dcc8cc846d14661ab428488170fd602ec1ec42cb967a28ea161c73f0dae4d4425880270e1608bc181808b026a0cf44cf82d5094a0b0c3be91990d5a20848df42c3860622843e7834e85130c7c39f86d1004e1c2c117830305120b0c0458135133e0b5440282cb094a18a422d867f1321116e8b186bb1df50b0e385871d051208bc1618a6f0662042c16a83f3213210f48b1877c85871c2c38e8b3d0513327c39e411d86360b0a08bc93d02c625da06bc0d708fa123c883873881af035c18e86c90dba1b6c2ad80270636116c22e81f304ea45b47d187bf132a12d408e81171ede4c9c16f8a5b05110476487822f063629144468d06822f0c6c2388117023a17ba238c6c90dba1b6c18d81ff0ca6464c05488b908860b7c144445d863a1b2436e831b0ab6112404a445b863a1b2436e831b0ab6112404a80d706670c7436486dd0db6156c013831b01da03ac13a8fa30f7e1ce40ff910d003601043b1828881af0c7436486dd0db60c6c2ad8449004e07fc1998459083203ac0f48d8f0e720ee40818b25009217bc6b086f1027e035a22cc16f0142) (ReplayFast.packedGroup 6 0x39ec981853080bf00fc07e80110636017c16d81a5014a0afc8198fab0bee1bb2052c05f05b602948ce82be814b0c7402f82e50db61b7c352831b014a043c8b9891d17ce13a2052c31d00761b6c2d58929015646ac06c91ef00be0b6c0d2803f01fa0044117853b0baa07ec1dc822308b5017e01d831d04be017c27f8565123a17440ab87390a2a05ac1f1405f807e03f4008822f03a2004401f80fd0256247418e825f0dba055c14486ec807f00fc02f80a5026a017c18d80a50076012c85f91510a4e0b6c47786f8814b017c01f80fd0022060405281411d490606008803f01c203b402f803b063a1a9412f822f174a2e9c7218c6b1aaa363471a814b275e38ac02690dd0dba3092052c011007e017c11782071ba209ac77f405f807e00ec863831d0d4a03f418d81ff0022017c024851722963f9c3b184cb09ae2f3c61b8181040e25a201fc03b063a0044117831b23421b6c01f89610e8900fe0f8831d0636468427f82db034a1b6c36f8d81007640dc11780a5077200fc314832f133d07c618e86a50636468436f86db09fe0b9408785ab05b606946c0837b045e0044152803b206e097c7a180ed164214a405283b1072a0ee43be410f802208bc08784e903e230f209fcad3215500ee16580bf01820c7428286a504be03f418d81ff002208bc09f8c210db603b407082dd176e040c2f78245210e03d496c809502423dfc01f83b900760b543be8c531312116c12d85db2326179c21e85cc85bb02fc060831d0a0a1a9418d81ff067620ec0ab87ff118504fe282801106361b848d0813e85970c7435280fd002208bc18d82cb02561b6c16e82e9165608d417342e98a0a1a940ff864100a24db448542e781fa00442f5841903f50b76165831d002203f409586db0566308c11742cb84be004416582dd05c746046c742dd80220b2c18e850506361a943709303057d0b2e4448022857f097c6c7413f87fa04fa152c25f002208bc6358c5904ee32da12fc0eb03da097c0088d1901fa08bc672826d1a8e0a94095413f802208bc612813f16550ace07e80111209097e0f9825f03da02cc07e8011040a04ac46482a5002203946aa81e71bb608742b88011124a227c71283c3069d097e07e801104be3a940f68def045e0a94754826d1cf5097e0f680fd016616ec008812a82c30f642c3410f802208bc61f896904ee2de207ec0fd054a043a07ec10f05d20b9c16e80110636245c07e93e10ad2003c86882011ede14d4084864f0ca61b74882896a81fb245c17482e705ba0b8c18d81ff063a1b740d2910501fa0584051915501d6149429685352326112447a91a70a2a123c061943d08ca08da07ec2e905ba004428980fd0e05058616e831d034a1b7448b82e905ce0b8c18d825f1fe2464c1008c2d04ea058212fc2dd0022069413a89a082c30044117930702c211620fcc2e113c9043e16e81a5063a07e418d810f05d2004435c903883f3043c18d86b9021e0c7418d9073037e0ba417182dd002208bc370850303f20afc45181ed03c6055c15985f704be0dfc1ea8b22857f043c18e831b057d07e608791ed021e0c74171831b045e07e415fcf5f0596080212fc22f0606022c05d89f723922b32087c25f05c6043a12fc25f057e0b8c1178d8305d20b74008831b0b0e09d42fe90eb0902191c45342bf85ba0c6c0ff801104ea17f42d988b884bf0b740d2c01127a604220b0c011045e2f845d2825f16ed04260b0801102120da418e41098016042418d830302c2273c04a812700220afc0d28db482130c6c1818161139e02541178b0f02120c6c1818161139e02545c882bf11ee24dc117830314350426084822e86af120489a432b86561ccc1ab44719e360844718416d803e245c2da816d09d111762d685ce883b17ac3e68419856e022c35b441394de2014503819f13c110465818909042a082c67a44099c4e31921e1c2db002208bc34781ef16550afe7d58161812a1ce2087c0110c99025604a8011250e4fc204ac10f012a0c72087c0110d1e40ec0874095896e0c6c0ff80110c7a1b7436d86c9057e0f0c27084db09ca03dc3ba81290812013c4978411012a058422344118dba1b6c1e184e50c7a12dc36482bf063603dc3ba8409002204a4027892f09b613840ff871902c323740058418812b136c270809502c10f0e36e863d096e1b2415f86db0022065418d81ff12320f0c1df840920020144151936d252d0f0e36e863d096e1b2415f831b0c761b6c008819503fe2464117892f082607bc0f983c3088e1c6420e841111162ebc35482db17ae094c5f543c38a220f0c03b84e8883b004449784470e32002c4484411863616dc2084413802224bc36e863d096e1b2415f863b0db6065418d81ff12321a54243848d09d216dc1e184470e3210468b2816087c71b7c16943d98fea1c2c9e943c982c6279a1abca9d15150cae5478727151505e63998178860317245a2863f080d0aee8f0842284df16cc3a542619dbe36ec75e8e5d192229cc017805b27e90936141885884430fa41f886e31fe225d4889421ba6de0a6a0e0c27b09623f6a0bdcc7b19f23a747498e4f02ab15240e04135845e0c6c6108141114504760978411026a069c4a941139a6634c42f88d348023004418e40b582c62782013c43b0b6100460bd8113016a1b44013822f0636004423d8489090e)) (q (ReplayFast.packedGroup 6 0x8a406641b5881a06d40ecc0111e5207b464880051a4601e46b781e31cba0104115856b0abe3c444568f20836b004420a81558082078c72e40418022001469181ed192200b403c8d6f00b201046dd804f2302072c0f78f2b049e0a0c76f8b011e423af40aa85710a8e0a7c3098f1103b20cf43cf838f102618bc13e414580ba08ac86c404183c6004403c8d6f00823c640778c91000a348c0b9814b1c1a1d5c28f81031cba01740f7910d1dbe098479089370542087411a8f088083001403c842903da03c2002c01101d632440768f1900f235bc02c8041028a07bc7908245000a00bc6dd918105063b7c7958ebd03c6088c33b81b51cb9091600880791ade03ac648805901da3c6402081ef1e420e6c03a87570a3e078c76f8e5d067a15c4150829f1f363c2475e823585d63a120a2c01103de3c841cd8c2120e63cac4838f1103c62c040198edf245a39743b0857127dd010600880791ade03ac648805901da3c6470c80311dbe48b43ac8795269a3cac122824f118a09ac0ff82350c3236ec02088d519b203e40a291630052119c9248718848b004476f80eb1922386401880791ade016491687590f2a1d5c28f9397035e3c8428d81e91cba48c47cd8f2923c23a1211ac01101d6324476f815110fa004476f8e19118a09ac3d88dba845305fc0fdcf090dfe2bf203cc01103f6386403c80e519220384691802d01d2488c794822f03d2397476f805b0ae648b43ab851f045248e45128f08845f00444b641fb802201e4074922303de25b203cc01101c2333c0748f1901ca324403c839b03de3c8203cc01101c2333c07280e903f6243400880e519220384667822300a603a40fd81b71e3201e4880822f0e72421c56c887e845f035406c80d115a62be41e3808b1265088e008861e80f3004407480e103f6348c742809b199e0394648802d079608bc05e87650eb601e4111873880f30044648814900f108be008836301c203a43188ca9199e348c0b98dbb049a0bfa111c01115fa014c0db80e9180e302401180b901a22b4c52a896d0dfa0ea20fdc011199e3c640fd8f110cd212620fdc0111a463c641ac83cf080a2af20f8c34922020d5c3c841d180220a5a0d2c0110916144460093bf0e3100868688581004106860088b8717f62d946059053175506060088ba50406304a0bcc0e101d625e20b2c0110b5616b42d4888b02ca2f04169416580221e220aec0110a220d14223871922a230ea0a0c0111c6a3c7c1018e9a812f053c14f8a730ede1f0404b808b05a104f601983cd242e48b209ac6ab001504ae0bc819902f2058c3938860823b2b2456e40d7802218b43fa86ab002218b42c387f50cc20584493870101ae16cc1759121080d035e008862d0b0e1fd4330806b24d6035c9e786b326a622d2087c3171741042600889110422085459b40d78022215a055c0110695017e00881ef199d00ee01d8ea5042a33fa01dc2090416350a00dc2bd0211004601d801b0d560c6c0f680111112017c04ad3031b1d017e39c809501ae02ac0a4801b063a0c6c0f781ed0022055c02f91810e4a19cc81c80bb09ed00ee005803a81fb0efca1e40d78076022c187899a815707e401d405f9472066402f40a5a77a1ce200dc0a50156035c18e801b007603f4008831b001643d49de8994821318140e740d7812a006c01d8c9f04e9006e39c8095007609d435580fd014a02ac48789a7063a0044117831b22da023c00d910d1ac208d48388fc91a0e0b7c849825703ea05942ad80d71f463dac36e8bff05b102ae055803b0022222400540ab8e7200ec04a8275002222240088c53063a1aac04a80a50636443439280eb003635847e4909301d600ec07e833303e9029618e803b015609d428980a50dbe1b6c18d822f22da0e742fb806102120b6c19c83e7202e004401d82750e5e1efc46d923e82131b6c11780610d960c6c0ff801120e2229424085590ac6509c04781f502ba3ed48da40ab814a1b6c1178095069a0b6c0d240a58076002c36586db063607fc00880a50d1e442c7d181cd0b4e3f442f486bf28220b9435040a58022144c36586db01fa0c6c0ff822f014a172c2e488af0e0602ac08482db1199042611782db13a24ffc44940ab80221b2c05285c9063607fc2e588af0e021c0c01d85130dbe1b6c1178b8322da0b7c38980610afe12ec40f8e07027a1262052c0110076144c36f86db045e0c6c2a680a501562e0c8b6888905be1c4c39c83e3011e2c842e881f50ac607849f98fb4815703f411782a705b61d1444988cc814b15341f0801100761cbc28986df0db603f41178f6f20e2169c2f48fd10faa120424a866d0ac64dd48ef80a501561134102867301da038407587450322057c29b8027023902ae07e822f06362b945668adf158a43dc1ad8eef1dd60aa4739827701da33641028cc4814b236c1b68e0480bf2b9404a8976807f1b8c857403b81fa0044117831b063a00ec01f805f0156029408486db2606268c1598b2b04da0b9416d8ba519ca0f8c0d28b210cea266c04580bb1599042602f803f063a1a9412f80fd06360044095918103c61b842818127049a30cc18e86a50022017c01f80fd02564604370850324d60294055822f073a0af42098331065e068451340ab80be00fc008822f06360c0c4448fab0212273c1ce80a581fa004418d86ed1a32) (q (ReplayFast.packedGroup 6 0x6041ff414987fa0fdc1e58149093218ac0c74149802203ac11481dd038a052419f8f931e1a0d1c775422980223c5c74a82031c59077611481ce838b022c11a41538022077404581c502a601b404482358dde069c4f8858d141d08a62c681df9586058c4ed41dd802207140a9806d01121ce408b81cf0b1a2b0c0d189da838b01b40e0806b00021b0c366801b068a1c5c094873d11be06e60dc85cb0b92141431c90490a82077c0144153802211147cb806d0112054c2fc87cc82a701ac222806d01260ec41f48153117e07d20a9c40b1fc61ce2036c06b00021b3400d806d0aee4c84003845711be130414d83bd070247644b7864080db01ac00086cd003601b4260829304861dea0a3c08b02c62b52036c06b00021724299852f0b3615ec39e815300da051a0a9c5791fc9051e00d806b00021b3446f846703820a6c36185cb068a141411e9049005223c408d8147097245e2036c06b03e601b40fe83e907e2107c0a9406d803601ac00086cd053607cc0f486c30a0a01b4320815383d21ce400892bd01d212647cb406d801a03840bc806d1faa054a0c4c011138906061a280f70d7a0a62000c06b000207640c0801103121a0439686b483130fdc1fe80eb07621ad4396814100ca10f4460816311390606008800103b20094009806b00364c340f984c105221ad432581250e5a1a041fe81888003004403585c900360d1428286a50dca19240e2868100020fdc1f683fd0302030407587c702821d8c1c581dd03d205e41d7849883bb05041d88498838b004413a8889003601ac2e485050d4a1b943248fa30b9622bc7e485811c3904a604781f480d714140358129038a00441de8ccf01d60384076943d219a1f5c48f8595118e03d47cc85fb06320e6c38f8a1502fe1df20e2c011003614140e241298022006c2828129038b18fc2f64129802201ac3858ccf0a0a1cf434f812901da1ce44638499096a04840ec847500ca11b2094c0111d1e1cf2035c0110036141496f8aa1253209d200dc01b001601aa07cc4b30b221f0a07ac3bd202901ae008806b003603d407c8f970882107207cc01100d603d466786c30d9a17240e0801b061607fc214825d01f20ef48cb86412822014452c89c881f3004418580f5199e1b3412e825101f210a4282849920f60ae4094809100a206265588f7e81eb1a9400880f501da231c00d873d061607fc28286e921621a2431e85fb02421e8c2ff81270312001207ac01b07fa1b345da83ed07ee1b0c2e5873d061607fc28280eb038a0774288919723b2119c24280f507fd077636681ff07fa0fdc05f80c103ba12643cc84b3075e1dec3d0824b0d41077600882691db5071607080bf01820c1418889e313d2278409f899303020c944ef418181824764242890a80d700441858aa10d0203b407083ed028201ac182831113c610f421a89db219a277a000c18100010706008800112260824509418984ce09946c4820b1afd03d600886bd01ee096200dc5130d3e08a411a850503fe07740c480f50036079207ac50503fe08a40ee80f5038a059c27640f58022144c34f8229046a14140ff81dd03120e74047831100d6091466780f50d9a07041f8895e848b07fc37881c0846b00441aa87a301d608d20e0c011073a0af4209885f0e3a01941f940f5848a08a40ff850501e203d406983bd0c82055c04281c113850916114869f0a2608d211dc23b038908d606080bf02ae01dc2f780f70f8d03d600885c903fe172c457822903123e5c078815711aa01dc1aa81ff0a0a077407a84b5132e0af452940f58d3e144c0ff84971fb62acc07a80df173e04a41e080a71fe1077600881dc8453088c39c406b802201ac00180eb0d01062611181890e71088e0088e8e83bb12dc5704189802204ec0ff822303ba0624667877b066e09220c4c01101820622111c66d066e4c220fdc01104b907ae008831f05ed079643981670cad054e07a81251076054c3fc41d98afa240a0d6c0110d02015c05689170a0a1a944b4820f16ba2d6c5e641a99d3e082469e4145923a159422e89b304e502c600887e680f30044674820d1c9901060a78280806f103c4654005802201e4002814501e210a464880b11e42348c0208e19006e333c6b78c071812245c76f81511c1a1d643ae879507221f149cb88c504d62f6c1758dbb1e124e2417a82f302fe0d0c14e84e905ae06b40d484630cf242642d741d580b2089c0bf93fb1f29051600880050082333c03c8d6f1a4602640778f1903ce397476f81451e52168414b81fb036b089c54b4155802201aa058c011016232440da855b1e56010470c81550f2a4d3476f4155802201e46b780051a4602c4648875902a902c600880791ade0014691809901de07ac78c8e5d0162051479440b1802201e46b781eb1cba01740778f19036a15740588f110a86001469180411c3200dc20a840d03aa089c78480b715f907561e78099019e1dac3ed8f6314d906d600880050082333c0dd80791ade07a472e81f319223b7c0da8f290b661c842bb818708f222bc7c78bff0b3e0c9c57e86ff0d0e3c2447c8bdb044e1d220dac01100f235bc00281d51a45055630f8e0c819b01741158fb280830044066855f03ca010472e40cd80223c840aa801103b206d403c8d6f03da324402c80051a4602642b58dbd1e220e649b587570ed2) (ReplayFast.packedGroup 6 0x45e5801a800301b4385801304ea161c012869f08fa14ec2e48001115e3f2428285130042222470e870b0026161c01282750d3e14ec2e4847d000222bc28290710786245c78e8449091211ec444828f278e1ce2036c0130b0e1c2c13a80250d3e11f429d85c9000222bc83885050a263e8c036844f05de1c2c0098587004a09d434f853b0b9214141e18fa30002192400d9173001a11f441f87bf15e2143a000c1b703760002009c11d01f6004c3fa86610e164c9c66180ab01ad047607d90a10157190c05540fb80260554422832a81571c2c00987f50cc202ac9938a67162e2abc07d87230c42058418f892702aa04ac16a8ae7062a0cac31a8645143a047456a80c912b21e1c3c58f7b0fee255c554897705462b0a095c013025502ae00981710fe9004e01285050ce21c2c294800b0026167c3bd8889032a1ce2052cb971c5a2e542bf402581560292009c69f037a004c01281b703fe0764937863f255a0a1a052c00b0262029425986610e16451a0b8c70b18a504c638e872d00161c2c444815505c205c456588fd014a28dc39c84b5012244bc555813114c60cb4874817d15a902960fc872d014a02ac38e41f9814a02ac2f6800b0d3e055438581f907de27640558add159602940fc815501762b0c565817506a50fbe9568311151502962f6800b10ea17b400580a50bda002c885870b096e17ec341910b015210546298661000e3e3c1f784d10b3d13c627889dc8bf707fc46e85ed8fea058407d85ed1f4917de67582151cc917be4aa93528bdb1cac3fa870b18a62abc2c38661264e299c0b08339096e0c7c49387230bda0cac3a686430c6a28744438727146e4dfc56a45ed8e461fd40b0833902aa0c5444345e7884e220a16ecb33041e2daa15fc177166a05d45998b10835b0afc0d682dc857f006c5e681ad057d06360c686e28bbf13a43638a2c8b7f00ec20886010c06157a2d1c5a30b7d0b6e16d82151ba1004600886ea88e30044238441d80221072180c011060117660088c9a8bab00444744521802214822e6c0110f9916fe0088b268b730044506435580220d52208c011082116de00889ca8b6300444b9459f80224b7a044c01101111666008891a8b2f00443c94593802226f22c8c0110fad15f600887dc8af70044340414d802205322a2c0110a89105e00884168af300444a04575802227022b4c01111c9157e008898e8ab700442fd45518022231a268c01109a1152600887728a8f00443d945438022453229dc011206114de0088b048a6b00444584479802211e2176c01105d9118600884608a6700443a84531802220d2001c011000514be0088bd48a5300445a245278022154228dc011125901be008806e8a2f00443de450f8022422a286c011243d13fe0088b1c899b004426644f580222cea276c0110e6d0ab600882ac89ab004485844cb8022505a264c0112015131e00885ec898300445ab44bb80224b5a25cc011167112be00891e289430044682449d80223e5a246c01123a112060088cec88fb0044734447580223ee2232c01119d1118e0088dd688b300445c4444d80222d22203c011168d0ffe0088d2087ef004460243ed8022300a1f3c0111cb50f8e0088d2687b3004473043c78022303a1e1c0110dc90f060088d1a877f00445fe43b9802234721d4c0111ad10e760088ed887230044782438b8022322a1bfc0111cfd0db60088eb686d30044787435d8022395a1abc0111e190d3e0088bfa869b0044374434b802218b21a1c0110dcd0cfe0088d6a867b0044789433b80223c6a199c01119250cc60088f22865f00446924327802235c2192c0111dc10c760088e5e863700446c2430f80222e1a181c0111c350bfe0088de085fb004466a42fb8022384a17bc011199d0bd60088c6085e7004466342e980223652173c0111a050b960088eba85bf00445dc42dd8022305216dc0111b7d0b660088c5085af004463e42d180222c62165c01117c90afe0088c12857b004458d42b980220bf2159c01105f50aa60088c88854f004478b42a58022323a150c0111db90a760088c948533004472c42978022347a148c01118850a260088e148507004464642698022355a132c0111ca109860088c6c84bf004476d425d802235b212cc0111a9d095e0088cbc84a3004417f424d80223a1a125c0111d0109260088d58848b0044726424380223a0a11ac01119e1086e0088e88838b004473841b9802231ca0c7c011189506060088d0c82a700446414149802234a209ac0111e3d04a60088c968243170c002403b802200ec8fe40e39d36082469b406d8022262c3bd903080d719dc754401b8022006c000863f00d6172403680e307fa482c46f84c1053622149b740e38022141400d80010c7e01b437281350d0101b600d80010c7e237c008806d00021cd407186410839038e00d80010c7e0a6c028806d038201ac36184c10a0a242c008806d00021cd420e408181160d740d380e280db006c000863f0982000403583fd2416006c31f85cb0b922bbc0368931043501b600d806b00020ff490586c30c7e1414345829b02424dba000c06b0b96006c00086cd0d8601b40a983f707fa030405f818102523f741d880910102260c0144129803601ac2e580010d9a1b0c0a981810e7a03040368345029203ac39c812900ee06e20c0c34508a2))))) (q (q (q (ReplayFast.packedGroup 6 0x942c682a704ef06dc0788ad9093108e67f780030e7a037439c4041805600840fe85630ba64b8c29587710b9e0fc41b1836f0b520104800845f035607bc041849d1376126410dcad9084506ae001873f106601ca020c5d307e2158c3b8802b03fa01042b4833303de14ca020c0210ba60d8c0b8836f07f20fc42b192e3005607f40d581ef008200bc018831a835706ac0e58ecb02c106ae24e839b011101ce39d80028057158c7d883f1243a07f4078402183fa158c010827d06f20dcc007802b00a20fc41fc83e900ae01060b8849d003615a41cd870d0ee2022424f85cd03d20d5402080df00e6053c2dc82f281bf0914102846480e70a0417482390aaa0c7c10d404186360bfc0208462804307f42b1838f00420fc43ea83a51f6242bc8be91010056037c17f85690b9a03a42ea85b700b201cc3ab87a70f01037e2e98fb10ad202243ea838f0a96037c17980e90006175436680590b6209dc57d40df8b9a02242b785d3071e16e410280df0436042e366800281bf08142a593990f361f242c786770389020e22682df040a1162010c45b010607f42b183f9000611b408580208107037c2b1845b000607f4010c0f1243a006c3b8873f0106008206fc56308b6000c1b381fd036e072c0f7872908ea06ac04180f1014e1cfc0fc8827010e4ed45b180de87a700a44bc93b484cb054c0c081c504ca0c941e982a088eb07bc0f181b700061b3407f8475010e25e406a837088eb3fcc014446d89be13642738900889f1214227859b0769116e0fe85630faa17447d891010b561274898844883fb158c1fe81fd06f612b42e9854d230e0fb44c580ed0006066c78143b3876605c2228c0490df111262378a9a863f1a1c00141a589ae0d14200419b834a4f9a05cc0b9108d04be2e2819b025e0c7a125c37f072a092a21bc505069910c650c882487ef488c48b913087db1b4c00143bf87ee0efc1cc82bc869f0b441a7839907d910be28284c68857090c1cc837e88370bbc26643f384ba0e641d4419b833626021f7c70514b90f2655c845b116e067c4d443a7862a1ce20cdc19b159504be0d3812e86e312d439c432b86660cf41cc8330865309841ae839907cd00461d8801102e10c7e4a9819f12e10c5696c8b0c861322642eb85dd13be4c6c06c89930002019401283090e710c164ef843513c50b862448b10859f0e640b842c7819235e2155c38102e1064615581908327170c0c942a38cd63bc2147ca3301162662143c00120dd09fe502808b15b508c62d68201243a003c00f8ab4821741cc08583450dc501ae33985310412178403581a883f312cc53c41cf8b2215441cd855a8217112c4ba827c816b01b405a817080f714fc35a402783b21ce416a899300f64c640e7870b004e08c40b8810b146a12c495b8a270a0612c40e7870b02e22b3c40c843703f2189c01241f982e210dc0fc81ce8217042c85b42318e7201ec047899303b2073c013870b263212d48b18a27024609fc1f98231146909fe047910d1ac218ca118c5030e16264c16a84f3004a1cf425282c10cb61a7c8df91d321ca205c31085890fd6509c1a6908306b216ec2168a3280f709fc4c982d50e72076403d808d100a29d424d846d046109fe16a873903b205c4886807b0206201400090b6847f35841d3423189e6023453a8001146646fc1dd881703ff1fac5d44027887e0b5439c81d90e161cec39f80270cc2023c886863302e2128c2e341f982c6171405d870b011e44346b081030c6605c456790b7102e28d43f593292415009e013843b085e1ad41848ad483bf27a40b18ae883b313c456541cf86160c440478002837b02440b84193861a0012095c3b102e1009601281930e3a022c7c6819f034e267c43b8948804b1c74012812a832b10c48b0412b8e3a022c0ca899f081a08fc09580dc832b1c74045899f032a04ae095871c832b3e3438e808b136a05c406e8431094627fc13a8329032a4a9c26284bd1f8506563f887f7102a21c490384bf2429064e500808b15ad05f61de913102e1059e1828166804b022c012412d8f1e0f441638116816b20041ad80b481bb0ce4819800101ba05f404581931f56275416281710cb63ff442687bb055a08c44a38ab9059e04b20c9cc9f067203740be808b02e2467406c81a7126e250c082c7310b1a207432840dd832618340de93bd039e327c08b81710002163408285d7032a036406e902500da0f44013903d265906560b881050bae00040e78c9f022e051c2558194820b00040e78c9f022e203c32a83d101b202ac0828147828e277a0dec3c915cd064e15683390d5606f491a885b01b2186c0c98474837b1ac446941959f560f420bec339233a05f433084c882fb022c5078c9f04fd037619c816b0d5650441de885b090e1144227870701ba287420d837082e305c40ca808b13e622ec0cf817d0ef905c60b881959176077c4d541719176067c0b8808b0efa2274215933310ee27bc06287ab105105c60b888ba82fb022c0d38c9f127d05c60458b7c82c31cfc00141318142028c4ba85968257022c50781a7033e2524835899e823b198437f85e30bca17ba07dc6a50a91035e1ea839907fd02ae5318163135101b64ee816313f100960cf8a0e804312742e684990bf216740444013a1ee10ec21e8af280031c2c0098587004a09d434f85050786) (ReplayFast.packedGroup 6 0xac39081d1000606d413785208083008401680050072007c62282fd00820e3c074857d00b201d47ae87588083007c01682fd007a000c20b840709720bdc0108c4501d215f402c815100e21d643ca934d07c61a1c24f81610e7a1b3c20d403d804200b428b801f000a010401cc3b904260bea016c02100d210a40df80390b7600b410c87ad1072007c0f1846500b600841dc803301d2095c0f783ff073201d43ab81550a3e48c4305402d803e078c01c802d03de0084008803d01d20fca01ec56502e203a422283a904ba09a47d887d5115a092410f8326805b007c01680390aca078c0108099007a07bc008805d00fe05c4222800302c21f54366826501360214115821d0499026e1f383d90cee0092042c099005a362c042407f804200f400f803903c610ac194821d00fe021615080590109017600f802103de026401e8059005a00e40f1805d02e210ac194821d00fe0a84042c15100e21d5c28f87692462075c06783310ada020e206800680ff01641cc92250f4a1d7c03881510739017601081ef002200e422280030ba61b34853403d807215943a38fb107da051201cc1ef0042007c0f1800500720044001803d00ba0e641ff80e904ba026406b80330652016c150815100e21d5c3ac851f0ea648c405e832b011643440ec85c32276141421f405d803e078c01081ef000a00e40088003007a0ca402d83b906d200b407483a9013207541c8839d02a201c43ab851f27d20a7c175836c807b00f41dc835d06d205c407484431b1617c41d48227067a337c1c8403d82e203a42228443007a076c3f0876100ba37cc134405d87aa02642a7808b03b100f612b83ff08ca4fac2f88227065e337c1e0403983de0084002803d003e004401c8041873205c4222919b202e0eac097403d877208341bf4039848608341ff401f803e15a401c81e304c100e600f81b90bb215a4010829100820b5c02e829d00720b6498186af02a6004415280e90ae2063c7cd879f14fe47ca01cc29d0c2600841c585530aca0d4401c80f304c600f422a83cb017604443ea8777066616941cb405d80820b5c148801f0372026c0d9856900420e2c1a8803923020174034c1ef002101760a982d904aa03cc074818f02e6132c02e87408083007c0dc85690bb20a4401087d105b207bc00880e902ae063c0b984cb043a24da01ec02107160a7404d8039007a1f843b381730179007e00f85ad00d201047ec4069803e008400882bd05a2015c02085d300e60fd48694041857a0b44017c3ed1799007e148800504260bd401780210082004415281e304c20af416880e9031e02642f8833321a2003c00f8069044e0aa405b86ff05de0bac0e580730e7a1b3c281829505860492034c05d004248943d2876d0196033c0bf840d19be14da020c21303de0bd2017c1550251008601780ed004200142e2806903de08bc8f080412302055c6c7814d01710106001802100f2010439f4069805e000c076804d004200142e285c300d210c4459873f00e601fc2ae859d01ba0de4378873880ff001411791e10aa217fc2ad4069805e000c07080ed009a008435280690d9e01fc501801b21a208040dd822f0a5a04fc3438f99010a1ce203fc003009a008406190a3033604c2034c04d086e0d34061850323ce40441ba85230a4a08bc5ff85e8805f008400285c5005e01a41a5870b00fe009439e869f086e01940e886ac80ff0084017806900f20d2c00287350d4a10dc1a689d9099e140c03f85170be200ac23c800f1b7a479a03fd011098620c400782ed074611e420f846e80f30d2c029856b03de479c1a6869f0d461cf40fc886280d3000c01080050b861714218802f0e7e01cc020806901d21114220857d01ba21a443080c9079101a617b800505da17fc2fa8517005615742bb84791f1e003c5ff8538808307bc6dc81aa805f00840028567008200bc17b807f005616cc00180790c3220fc0c3806880f3008401782f7000a01042e185c5086201fc0158479015a01e4222808300e501fe2f885f30a2e14d4343873e805f008400285c30b8a0104218907303de4604142802f0006031c03f822e818f4344056907300f201fe39f8445018d01e631885a10dfe0aca017d073050a46040f781e300a6008400285c30b8a010421881b10bb2143403c814f005e016c0b080711d961d5c88c8a73088a12842ff82e48083159c010804120e6014c0f782850c96479c88c8611000611149a29403045e337c48b81eb0919010635285670042001402080030d9e01fc01585f50be20bb428b83a50107400406e8d8e80ff0bdc0dd84b908f216cc05780ad109201fa034c58103e9010601082f7000a000c36784d50a2e17c40fa91c100570cbc1098302804306142b181190ba20104015802103fa01a4028836b1fde05c424f80250b1a0222034c56302321744010844b00820fb40fe802b030a020c1699143095a000c3668fdf01ee0b7c03490fb0476405c897846085bf11ac11cc16b0e7105a60b481c98f4207220c2c0410ac604648c3854d131617443ea83ed0042112c0fe90730e22146c02981e303de0d241a2864b095a0c1c169818501d2029c490418581e20e840c2849507ae0e9a0c2c8270f221cf438381850e710466020802b004207f42b183f106c60dbc00d85c902e2072c38881ef0c9608e422f811910c6)) (q (ReplayFast.packedGroup 6 0xeec5d487eb1072182c2ee8a628197141406189d8818f002c0778296818714140b1805c80d749ac0358024817b34b46238d3107620b3a058c5030a0a02c407680eb001602f4061910103de00241d88347054605c2061c00b068e15e205ec0b101d6002c07680010da62f12058c08b0002141405889d9018602f469b8d4301d24ccc33e8b9120fa202c6a240bd8a0a276436980bc8187022c058899d0a0a27640008065004a1ce405e86d31a6e0524077823f0a3102f600283471a2902c628180b1017a287a058c08b0002140c28284eb09a6030c9d880c501b2031c4d689f50bba065405840c78116171406389b1122a27f2063c5c52306205c3f583db0161030e04580010a06141427584cf06ee142440b87eb034e2c8c4a285c507b60f740b883bb066902f639c80012306206c41e88170fd61414275819f09ee17141ed83dd0c1e05c41dd858916e60a3a02ec08b00b902ee4bc83d70d2502e60008064816f02dc045843e816f28444f381a7033e252c43080b713f626dc64f8877051a11dc43440b793ce067c43081a7129602dc43b8868816f279c4db819f10c2069c4a580b702e20414a098024816f10d44f389b7033e21840d3894b000222cc048874321921114081828b141502c68358170813b0cdc123409b8466002a04cd22904b5021625a8170810719bc0f2408192c621cc0838a8880ff26440458a26804f0004012873d00ca000c35682d5004e096c14784ef094a0d0432c87de80ef020415b40758002019409140738b1a0092038c065051d01be855873880d33f2438386cf05dd01760cc802680b700f47a2405998ee082c01e4041876205c44be803d0422102201ecca51e6900e601c839b0726318c1088c9c807300dc10885f51c7100de65683951e7500ce1cd8393193a082c63a403188e23d22016c34114a100ae43083171325008649e831712f5007e74c82031c61002e0058021003e07bc015401f8016008400f81e90055007e005801f23c200b401b802f0016007c8f0802d006e16440108005006200cc058805b072a48641e640378ab200f2018c2fb040e0dfa00fc00b004200ac00580ed003e2f1c0028031066617d41414031803e002c0768bc7000a008401880370bea0d5a01bc033000a038407681e90bea0a6419f805b04560172018c00b01c203b4010833d06760c9c02c8bc7064a04f4002401f8016008400f80370666093419e80310aae00b407680e1067606241ca805902e207a42ce807515f60c94276831d004a1d5c16092fa806f002c0108037005606e400580ed01c20a0c0c7840f013a07a40668260806f007c0058021006200dc00880e100720ea41ab837f081e02740f480cd06b900e600580e1004200440f4803904d20924037828080730164020805d072a103c0b88f710071017614c825f105a48aa020c22b044a091201cc9af0116297a01bc0ed0015007e00f8302805f03b42a8402d804200ac005401f80420bec17a801f001500ae0768010803f007c0768288803f00cc17f8395003e038412c401f80b2089404e80370ed61d6c03a400b807203c4016802f0016007c01c804104b20bfc04c8059005601740f4835508c6054410e8e0d0eae147c3b48f9b2462033c2b6808306050176016802f0016007c01c804104b2026402c802105f600ac044839902e24dac222844323361d5c1aa8f7f23761da40a885270f96032a017c02d00820c3c22c802b0b7607dc10b87ad107201a421480030e16183c2c4805d005e174a034c02b0b5a00b4020830f08b20084008802f1fb10106020802b005a008402b8917002e02b4034801103ea000c5b4805d0a9a174c98281e107da1a945e6823d1f563fc403b854680d301040158057015a245c2d68039005a00847ec8b2103d20fb43528641220a358c00186cd284e01a482492a1091e0d140af854680d30684165826d078d01762d6802107ea11140b883bf069e2f3420d873a8083002c00f8039005a175401580410796174c1aa81511c1a1d643ca934d021616c2020c00b003e00e401685d5040a00841bf8c45005607142ab81511f26383429787590ab21e543ec934d035e0d842d8824f04d6094c22985b90902049c30c86f30ca500e6015921d0016007c010802d188a03a4008849d03d201042e6835502a2017410280df00720dfc12588d680bb0bfc14084628073070c10280df06fe092c02d83cf0569002e010803904ae002c0f4805c801700e412b80210016017607480108017007c01682fd08ca016c015803904ae487411a80210772155c6228041065e15cc10f81d70f3e1e540d78181269a09ac12983e305e60b9c9c4933700e61b34005857a808315643ea87710aee1904003403d8faa006c3b84039803e016401083b9005a0bf42ab802b188a427c01e838f088a110c01c8afb00ea174c8dd800307fe1d643b0832f0d9a1f643e4856f07c60d7c314858e807b01642ab817107320ffc2ac81e908ca06040a880710eae1d6428f879524624d340d7832f07c6094c2d38577107e0b9a01cc17100b203140f4859d08ca01d422b8757248a0cba015c01f004200b46228005007200ac00882ed079a0e543f08761007a07a40e98464807b00141e687e10ec20e5410981e91be6118a015c02d000a0bdc00f803d0082084c074857d00b207a4231841702a20f7c3ab851f2462) (q (ReplayFast.packedGroup 6 0x41f41e18735004a16345a7820f1729016e02a80e9001a1a9448b8511004e109c2498491090a2f34177834321561c2439e8f370e71015600680490d4a0064013804f01ca036490e82ed05c60d32027c9170a22234421084230bc612145884049922e038407682ba801b009c00680e101da453c02480a3077a030400d846708024b64080873880930034076914f01c21444013903717f2012448e804b00522ad486e92490d461a7c1c34049801a2fe481b80e101da03ac005804f0032009c114893900921f5483e85a70ac21a7c02d83c302e21cd4039404981da03840758425156a108c23f8493009213949d48236809f00640f7801b12722c847e885ab084500362888019004e00340f981ef0036127417b81c101d22c847e882d3270a235411c400d8186110422180e901de05c4000804f01120bdc2bd858d0a9a461c366802505861ce406d813f001a01447f79334801b482c0068055024e07d414981e1055e0642027c0c301de110c0b880e9088206dc0f1834901960f842a68565018e1f542a0804f270a410c249806e8197002c0d888ed068e16340ec85c502f6082462483991a5d031e0db83e10a9a15943ea8541270a124c1c488d5074d030e2888019082212740db81ed01860e0484183b1008a120c0f890ff0ec601aa061c00b082212742b280b502e21634012800101c61cd405e834900a60ef403a40bd801602d405e820918ed02d61538d3104123a52059c28522fd01d600080a308222f2407185c90d9a1cf401bc1f9160d00d60058035006e0e5471482031d2100de4f6800a806b1ebc005403383de07b400580330b2600dc1ca820b1d21006601a80190025013653e8ac6806b00642148035140601d405990d1016a01342ba8516809b10a4070804c816b10a401a80b3085e00640138087080a03f48aa40b3806a0064013801b01662d3424c40b38032021c03c4075885200d4501801900ea02860f7801a80eb009c21786a506861a1c24f8200809b165424c40358d4a013401a84e109ca028c00c802700ea0304485849880eb0004366801908522f2403a808784fa192c8394075804e06b2026c04d006b021c0058019085201d424c9411077a11ec2448487090a00d42104087803210a407584990a220634320404d804e138426d804d03da2f3400d404d809a021c02b801a810f013427280190852009c04391a101fe2d0c8a78498810f139400c8429179241cc02980ff04ed013626d84e1004e10a405380a101e10066214804d0126002c03a80b30032021c035c01b03de0ec41f483fd0ad6011448e80a3004e088453d85df0d3e11b407c827500d5021e0498429009a02cc00d81ef076200641f4891d01464a845788371010d006602680b30036024c21481ef076241cc0138a03003218c4654834d050a094200cc04d0166006c049842903de0ec4839804503c6028c07083d30032090407d40b3809a024c0058075014610a4013891711560d9c059847b0912121c2428a21089e00d40f485ad14061f4a059c04d0852009c48b88ab06ce1a94049800b00ea028c0b68bcd0642280c1a192a10f421c2c9df802500ca0a3c21a82d480eb14441a28074814706dc0dd801a80eb059c1828311150e10d4545405b8ba22c84931404d804e013422490cd09ca138c26e83810a2210a404990bd01e200941f580750a160eba026c44901b201d485e8024804f133c28280270852112400990cd1fc60e040728075277e0092009c171002610e44fc40278a061414267804d0166016c01380a301de03a40058177016a0d1c20b40b5800207644f089e31352460c40d883d258e175c2ed85dd13d2277c18480dd084e02c646a8738814701340f6800b042a009c059800101461b3c8c082db1966065c0a5910d0b460d1c49e40a383de016c0748027069601340f6800b042a140c28284d32202028c0b880b10e7213dc1618025267a104a058c18b01ba120c24a927e814747748cd8db0804f016c05180ef004d028e369804d016600042818505220212bc7d8857a804f0134005820f0db21b4c02d80b30002141426980a30af631ac71585ad243a2c8471e839902e2110c8cd818b16520dc4346802723763f22051c1ef0aca013436c86d3016600042828fb100d5016e02680b30002141402d86d3026a188c8f880e280b7013405982ed03da140c282804d01660bb4880800b0012085479a805b07620b3c7a2405b809a02cc0f782ec809b140c28284d30162030c02d806d01da028c07593a9009a120c24985c5075e02d479a40a38162030c02d80ed0002140c28286d306f63ce405180b5028207bc4d2405b8a0a030c0008503018e05c488f805b01da3ce40518141037e07bc0f6813318c9028e5e381351e9612ec10891ed1c69016e06180eb0da614140618503018e447c0b880b101da016c0518b251b1d016e005893903de07642e2805a818f030c28280010a0603b407580c70da60dec1d881ef0ab23ec40a040c781d6002c076804d076207bc49c80a306e21ce45929044809b03ac00580ed220201348468938818702c400085030a0a13ac26780c313c227744f191830b8a205c40d87eb107a0f741ed860b077605c42eb913313bd030e06380b10a06141426780cb03b205d42d78353018605c40668ad5219a3f8c22183f70e7212740f7840a819b14140ec800109d6) (ReplayFast.packedGroup 6 0xeec0ff884e8047037406c931b282a0c6433e40158096004c06e803b008a0094000801508920364866931b09ca008c8268589012619f484183192189008e0458030802b012c00980dd008a00940b1808b000200ec00a802300b20d2c3108a8320d6045a02cc001059a182a011c0010b76182a00ac045001a1cfa009c03b008a009432d804b02c6000404581df0e7a212c2ed886f10e2204441e8015004605c400981dd09521f8c33d85bb059a18841a540238096011439e80038126000c006810e802b000401d804b0116077c425886f102201140128163002a41ac4bb8a830c423f745e892b1007d0056000803b0096022c0ef884b10de204402280250cb6058c03d817103ba12a47fe867b025a181431081371516008c38b88df002a42aa022c03b00960004045804503be212c4368faf0116077c0068323016d01561dd8ba8808b012c64f805514ee02dc02580dd0126011202ac04b02c6022c4bb8055150a177406e8add00b210a4222806d0126167402d90db06fa3e2c3f98f7b155a255a02dc3bb09f20d644c288030fda2ea202cc04b01ba024c9df805789263ffa02ad0bd01b9012e00680b70e72023c022c31700150106312803f801a02da01ec4b711b900ee04582b107a2066403f403780a61d8c01f4031a762045a017d10104fa0fc47d4402d876202f40b840278082002a00dc00b04520ec40b88c770406102200cc0590015003600c802d003600ec017803b004e0034075800a804f0064016801b00620114024803b01c206dc01b8171004e03ac2c6803d004a41cc1a4827d010e078c05d8a0315ed003600c802d003600c40228049006e05c40068027041616342f880251d3213d42f540499d2a3d1410582a6808b03b401dc031003600b400c841105ee07b400588ed006e05c4006858d004a00ec011844680771ce46c79181058500de00d802d0032009c01880370822154402280e101d606dc48e83b1000241cc03c84bb03c60d148c086c10262363c86e92d907a500de018801b005a0034076844501de03a417b800b000200ec0d8804b068e1ce40ec8147022e02ac8ce85c50bba054466f8cae8063006c0168019003e03b402f401f83de154200dc02d003e006c0f78037003e11140188345005a006c0f6801903c601ac22283b107d20ff400d80450016172c051800100ea038c36680ff02d21ce4429904307061f44353877a806f05c4018802d003e006c0f6800b01460064024803706020094000858d035203b47a34037805a007c00d8031038e078c024834503da24742e485cb0146009c36186cd00aa016c01b83f101d215fc3b1897900ad016e1a2891d07fa1f1c07f846702f2015e7ed846923a90156016801f003607b46c7802381ba008a024c02d0142007a01bc171003202d405e858d00a6021c01b8024806300b400f801b03da247400c91a120e607bc0188171017a0f949508094806300b400f801b03de45cc2228044803f007c02481ef20e607b401391870a9a15944c58543006223648cd9173008a03a40374031803e012401391870a9a15944c5907303da07bc48e8031005a003400c8171088e02f2024c01f038e007c2b281ef03c6009c48e91870a9a262c01885d10b5607b4016800d0092111c074804b0e724b647bc81c880971c4447540498002007c2b281ef0ba22474013834505a6461c2a6898b00621f540f6800b005a006407186cd01fe00640168001016a003407880a700520354033806307921ce40f88fa900ae329c0b84031809646841a290dc803f00b4006801900621c2c366805501da03ac00591bb003e0184024873d00b60b0a024d10b004a019464f804880c31ce40e8807680b7006402a80ed005a003486380310d9a1b0c2a68027164215642ce868b0d0a05940ae838d09c2437424b858508a2050c030808280ab003401680310e1646ec20e85cd22160094032822300930f242ee828e806300b400c80010af603b40a0402d8092003400c80270d4a00b40768bc706861c2c02a803100ae10640e883c880af17742ed827f22160744038802480ab00b48aa80270d4a2f1c1a6834301da03840758049037624740f191ed009630840d288cf0ec618fc1eb80690e7900b6013802d00aa05148f84055804e1a9401680550016245c02b80ad220a003c2d6921d0092003402d8b111fe21224855807302be475c040866f011600949ef828f131a17745aa820f17390206352802723ae19bc01282bf050e264a039c00b26da059c96082dd161e020202dc513068a13040b382b680ab16b490e81bb011e1ce428a82e10a7900b600c802d01de07b4176402d804e1a941a68917009200640058055005a078c0f7918100b6044c2fb8009042a3bcc6e28c2904ce025c86b84a080b7009c352834d00320124005802d230207bc02a8343122e03a402d848b068a4f9c13990730bcd016e01382ef0306363a016c05505da12e407482ef0afa060c2a2802d02fe0d0411689930b3205dc3cb4055923a0422024c019004e47842d9922f0d4a2c4448e804905da0424077800a809348bc01386a50b662c4448e90d1015e02b47f8800d015210540c3800f0bd6478400c8fb1144205c4889800101de06b40058735004a1634052820f169d00360138511001a06ec352804900aa110422180ef02e2002c02d85b31622247408481cd260a)))) (q (q (ReplayFast.packedGroup 6 0x17740178025004200b40628023026e004400080270056460c0ca8819037a204401a803a808f00cc0129333004100d61628aa3006900b67d58032804b069c0084017801e04dc00b4015804a005404e4025804a02e4012843b0d621cfc27d85c11d9a206c41e860b005a0054033402d8bae1ed420c80d91152025a002c02d0b860c4c0024043801a005405b4003800601a201cc00300c5008e0018022806f000c1f74033800613da017c003089100b600180708057000c9c0402980062142013c00313ed00860018846803f000c026401b8006141a00cc00303b1005600180710325004600189f88017029c01240098a264a6a001c00d016e000c220805d000210a4077800b002a170c04d808b00e602ac40e860a800f00cc01440038006004400c801b000e15640f7800900fe1272003c01b0022000c004801f0156022c219806f000e34d419d8209041e3a640508e30803f004400180190036003405b8011000600240378015061a001c07281e7011e07b419d82a704be0a5c19f829901460a242c582c904e1006e00880030012101400d800d009202dc2e18005061a02ac04584331e8a3d2417684110b1a3e3c20a8053004a01ac04a89b880370044001800903de07cc00682ed016e10cc00a808a802300440f98011001a000c004801b080a0bc42ae806b0002014402980a900ea14d4343810c8037004400680b7001207bc2ac801500da01fc056849c80230ef400680b70006002400d84050806140400f8011002a026c92d843d005a16f42eb8082803f00241de801b0806134c07284210926062c700401b803607b40728595008e000c004808f003e0264178401f812602ba00dc01b0ac601ec00480f101b202c484e401b801203c406980d900060bc400d806b00a2014c00f909d20861ce200fc00908f1006e00480f10a4a15ac40682f6803310f42198a848007002400680b700b2002c00a801b080a18c4654805500c2017c92d80190136007c2eb85bd0006488c048401f801a02dc0be80ad015616f200cc00d016e170c20882f7057209440f780b30abe16fc00c85f9013e02947ab401b801a02dc00a808d00ea0d1400d85a70b5216b40be80ab0b9a07bc48e812b00c20fe413c803702d6010c0178738803701e4025812a8013002400680b7017e030407080eb00160054046813f0056006c00180210121006e039801b0b2a022c055893a80374344036801e8013003405b80bf018202d407080eb00160054039808d027e00ac027801b0012008621e809c8013003405b8015001600240438089019205440458021077a2354210401b8016006c8f08bc70072009a027c00b001a02dc00a808d027e00ac03985c307f60ff405d81cf0b6a013c0458003058d02ee03a856b00d6307439c40b5801a02dc02c800b002a04ac030925b01c2024400180ab0b7a026a057c4ff015102b604e843d02fa000a055c0730bba022a054c1fb05360c2a04ac6450125005e00b8094814f02e4033400380060c12052c003076d028e0018864811b000c44c408b8006277a03ec003139901de001893c80e7000c4d440678006264a025c56300ed012605b8073024100d6042815e806704e403e82f880534edc04680288007000c04580ab009500660f781ed003200c442e8066803307bc0f6806b00660064024403383de07b4019812a8037006c01a812a8143159403f409d9572000c4f1409b862e0c344f140998ac601ea048c3bd0121025e155805b0849025606883148127159c035406380ce4044031409185561082044c2a30255021e626812a810706ec118402b801a00aa010c00d00410206277842c80ff003422e407b801a1dc203cc00d1fb101de00685ce80eb003404d4073801a08ca038c00d0ba501be006936080db0034661406b871e0de2034c38f06e9019e1da817080cb0eb40b84063875e05c2030c36302e1017e1b3817080bb11140b8405b888605c202cc09302e101561b2817080870e140b84031896605c2011c51d15490056186800a8007022c0188023002a28dc00181a326a2254200ac00d011600c401180151446201451b849b0002000c05b8fad04b61ce404e9342802b008c39c8003195600c40118055100a096c021847f096e00940458023006228dc00a828f00020174220909d0bae003405b869b229224d2021c055000604ec011808b006222f451b8015051e01748978fa1202e3f6c1de844100860454014821b15b2119c07a8a8118de41fa02ad01f000500c60018031008b04ec020c00100ca00ee79b802480631ce4011cfab0005005600a816300ba00540b1808b033222f421a84f30002000c39c813b001a02dc0118171240e205c7bd92b7221a3cdc258810314de21ec8bb40238276024425a90c92112056453780250206426a00ac015004a000c05c8fab05a900560018fab000650ec39c401383be0262001c03b0096058c022802500260374001802320d60052011c08b0c4201047ee8adc802b058c0458977004a03740008a83109e3dec4ab8add18fe3f749c482ac80070054025801301ba01140188023282a0c64001402390721fac045806d09fa058c0114031802a20e43f5808b009601b427e801301ba058c2c18023950a112402a4015809600542eb8013008a003439f87b4802b012c00980450046112400a808b009601b40b18a8509fa) (ReplayFast.packedGroup 3 0xfa003c0030032015c0094005803a02da001c0030926019c020873880070044033801900260234000809d0876002c39c8003016e29dc92d8073230620543f892cf007a022a001c011013a13bc000807d0d6201cc19680171ff220543f892cf0116000c002830a8007004400c80130d56144c046811f000e496c00d800f02de034c1e28f7506b6000c274811d182d005e008809d037a055c03a811f0236496c00b849b00b602ac00e4019801a01cc05b809d0022176c479801d106e11cc7e0839e8023004400c4017810a00e2008c033005200940108137002e011c06a8011096209ec0ad40118066011c01b80d9003e)) (q (ReplayFast.packedGroup 2 0x205c3f5808106b2206c41e80190026000400a8031001201941d980e710b5002600885890156181a002c0110002002c00c8013001e001c0018005026e12dc0048339231d001600880190026005c2eb8003013a01dc253801b206a001200dc0190672004a00bc00f0006006432a8012801f0364001400b802a) (q (ReplayFast.packedGroup 1 0x4c2898001013a10ec0038005001a02dc00a8661001600248c1895d24b601dc09b8a2880170044002800101160274055892a801300442e0808b013a) (ReplayFast.packedGroup 0 0x430006019c04e8001033a011403b40039f56000600880030032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32428 : (runProg 6 (evenMask 217) (s32428,get4 s32428 0) p32428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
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
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h56 h78 h84 h87 h88 h92 h93 h96 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u88 Z1201 88)
  have u72 := (R (R (R u88 (R (R Z1251 u86 86) u87 87) 88) u96 96) u120 120)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u8 := (R u72 Z353 72)
  have good : Claims4 f s32428 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z5175 u78 78),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1990,Z6580,Z1990,Z1990⟩,⟨(R u56 Z2854 56),(R Z7444 u92 92),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R u72 Z174 72),Z4092,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1340,(R Z5593 u112 112),Z1340,Z1340⟩,⟨(R u107 Z2229 107),Z6835,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3077,Z7599,Z3077,Z3077⟩⟩,⟨⟨Z455,(R (R Z4572 u96 96) u112 112),Z455,Z455⟩,⟨(R u93 Z1518 93),(R Z5844 u112 112),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2360 109),(R Z6982 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3258,(R Z7767 u92 92),Z3258,Z3258⟩⟩,⟨⟨Z750,(R Z5031 u112 112),Z750,Z750⟩,⟨(R u107 Z1815 107),Z6308,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2614 113),Z7191,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3764,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1162,(R Z5234 u87 87),Z1162,Z1162⟩,⟨Z2044,Z6638,Z2044,Z2044⟩,⟨Z2946,Z7464,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z225 65),(R Z4158 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1365,(R Z5646 u112 112),Z1365,Z1365⟩,⟨(R u43 Z2246 43),Z6868,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3137 109),Z7627,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z505,(R Z4676 u112 112),Z505,Z505⟩,⟨Z1577,Z6005,Z1577,Z1577⟩,⟨(R u49 Z2505 49),Z7004,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u56 Z3275 56),Z7787,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨(R u16 Z789 16),(R Z5071 u78 78),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1864,Z6342,Z1864,Z1864⟩,⟨Z2681,Z7244,Z2681,Z2681⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3831,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1286 93),(R Z5280 u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u72 Z2079 72),(R Z6721 u92 92),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2986,Z7484,Z2986,Z2986⟩⟩,⟨⟨(R u72 Z286 72),Z4218,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1417,(R Z5755 u96 96),Z1417,Z1417⟩,⟨(R u45 Z2306 45),Z6902,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3185,Z7704,Z3185,Z3185⟩⟩,⟨⟨(R u107 Z556 107),(R Z4913 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u16 Z1628 16),Z6058,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2521 113),Z7032,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3317,Z7831,Z3317,Z3317⟩⟩,⟨⟨(R u22 Z900 22),(R Z5119 u78 78),(R u22 Z900 22),(R u22 Z900 22)⟩,⟨(R u109 Z1925 109),Z6428,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2748 56),Z7271,(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1316,(R (R Z5545 u87 87) u96 96),Z1316,Z1316⟩,⟨Z2199,Z6784,Z2199,Z2199⟩,⟨(R u107 Z3031 107),Z7537,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z4476 u96 96),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u93 Z1496 93),(R Z5777 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2324 109),Z6943,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3205,(R Z7738 u92 92),Z3205,Z3205⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4979,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1756,Z6112,Z1756,Z1756⟩,⟨(R u113 Z2553 113),(R Z7129 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3359⟩,⟨⟨(R Z988 u87 87),(R (R Z5151 u78 78) u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1969,Z6530,Z1969,Z1969⟩,⟨Z2813,Z7414,Z2813,Z2813⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u22 Z1103 22),(R Z5180 u78 78),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1994,Z6588,Z1994,Z1994⟩,⟨(R u56 (R Z2863 u24 24) 56),(R Z7448 u92 92),(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨(R u72 Z178 72),Z4120,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1350,(R Z5611 u96 96),Z1350,Z1350⟩,⟨(R u107 Z2234 107),Z6848,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3090,Z7603,Z3090,Z3090⟩⟩,⟨⟨Z475,(R Z4584 u96 96),Z475,Z475⟩,⟨Z1532,(R Z5866 u112 112),Z1532,Z1532⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6990,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3263,Z7772,Z3263,Z3263⟩⟩,⟨⟨Z767,(R Z5049 u112 112),Z767,Z767⟩,⟨(R u107 Z1828 107),Z6316,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2628,Z7198,Z2628,Z2628⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1166,(R Z5253 u112 112),Z1166,Z1166⟩,⟨Z2049,Z6660,Z2049,Z2049⟩,⟨Z2962,Z7469,Z2962,Z2962⟩⟩,⟨⟨(R u65 Z232 65),(R Z4168 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1385,(R Z5666 u96 96),Z1385,Z1385⟩,⟨(R u43 Z2250 43),Z6872,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3145 109),Z7632,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4704 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1581,Z6010,Z1581,Z1581⟩,⟨(R u113 Z2509 113),Z7008,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u56 Z3279 56),Z7791,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R (R Z5105 u78 78) u87 87) u96 96),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1877,Z6350,Z1877,Z1877⟩,⟨(R u113 Z2712 113),(R Z7249 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3848,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1293 93),(R Z5298 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6727,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2990,Z7488,Z2990,Z2990⟩⟩,⟨⟨Z320,(R Z4376 u87 87),Z320,Z320⟩,⟨Z1425,(R Z5762 u96 96),Z1425,Z1425⟩,⟨(R u45 Z2312 45),Z6911,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3191,Z7723,Z3191,Z3191⟩⟩,⟨⟨Z565,(R Z4918 u78 78),Z565,Z565⟩,⟨Z1638,Z6068,Z1638,Z1638⟩,⟨(R u49 Z2525 49),Z7069,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3322,Z7837,Z3322,Z3322⟩⟩,⟨⟨(R u84 Z924 84),(R Z5124 u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1939,Z6438,Z1939,Z1939⟩,⟨Z2768,Z7282,Z2768,Z2768⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1320,(R (R Z5550 u87 87) u96 96),Z1320,Z1320⟩,⟨Z2203,Z6789,Z2203,Z2203⟩,⟨(R u107 Z3041 107),Z7579,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4508,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u93 Z1501 93),(R (R Z5782 u96 96) u112 112),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2328 109),Z6950,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3209,(R Z7747 u92 92),Z3209,Z3209⟩⟩,⟨⟨(R u109 Z659 109),(R Z4992 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1771,Z6168,Z1771,Z1771⟩,⟨(R u113 Z2557 113),Z7138,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3382⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R Z5156 u78 78) u96 96),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1975,(R Z6540 u92 92),Z1975,Z1975⟩,⟨(R (R Z2836 u87 87) u120 120),Z7419,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1113 22),(R (R Z5185 u78 78) u112 112),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2017,Z6596,Z2017,Z2017⟩,⟨(R u49 Z2898 49),Z7453,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u72 Z185 72),(R (R Z4136 u78 78) u87 87),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1354 u92 92),Z5618,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2238 107),Z6852,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3101 u92 92),Z7613,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z484,Z4616,Z484,Z484⟩,⟨(R u22 Z1536 22),Z5954,(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6994 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3267,Z7778,Z3267,Z3267⟩⟩,⟨⟨(R Z775 u80 80),(R Z5061 u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1840,Z6326,Z1840,Z1840⟩,⟨Z2662,Z7216,Z2662,Z2662⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1254,(R Z5269 u96 96),Z1254,Z1254⟩,⟨Z2054,Z6694,Z2054,Z2054⟩,⟨Z2972,Z7476,Z2972,Z2972⟩⟩,⟨⟨Z244,(R Z4180 u78 78),Z244,Z244⟩,⟨Z1403,(R Z5682 u112 112),Z1403,Z1403⟩,⟨(R u107 Z2272 107),Z6879,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3158,(R Z7693 u92 92),Z3158,Z3158⟩⟩,⟨⟨(R u43 Z531 43),Z4728,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1591,Z6028,Z1591,Z1591⟩,⟨(R u113 Z2513 113),Z7022,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3283,Z7796,Z3283,Z3283⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5109 u78 78) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1886,Z6406,Z1886,Z1886⟩,⟨(R u113 Z2719 113),(R Z7254 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1308,(R Z5509 u87 87),Z1308,Z1308⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6755,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2995,(R Z7522 u92 92),Z2995,Z2995⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4404 u87 87) u112 112),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1434 u20 20),(R Z5767 u96 96),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2316 109),Z6935,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3197,Z7729,Z3197,Z3197⟩⟩,⟨⟨(R u16 Z582 16),(R Z4927 u96 96),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6086,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2529 49),Z7078,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3328,Z7844,Z3328,Z3328⟩⟩,⟨⟨Z954,(R Z5130 u78 78),Z954,Z954⟩,⟨Z1959,(R Z6494 u92 92),Z1959,Z1959⟩,⟨(R (R Z2783 u86 86) u120 120),Z7289,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩,Z3617⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3884,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1324,(R (R Z5567 u87 87) u112 112),Z1324,Z1324⟩,⟨(R u43 Z2212 43),(R Z6808 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3052,(R Z7588 u92 92),Z3052,Z3052⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z4560 u96 96),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u93 Z1507 93),Z5789,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2332 45),Z6962,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3234,(R Z7754 u92 92),Z3234,Z3234⟩⟩,⟨⟨(R u16 Z674 16),(R Z5013 u96 96),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1776,(R Z6194 u92 92),Z1776,Z1776⟩,⟨(R u49 Z2579 49),Z7142,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3413⟩,⟨⟨(R u84 Z1031 84),(R (R Z5160 u78 78) u112 112),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1981,(R Z6562 u92 92),Z1981,Z1981⟩,⟨(R u56 Z2841 56),(R Z7434 u92 92),(R u56 Z2841 56),(R u56 Z2841 56)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u22 Z1121 22) u24 24),(R Z5192 u78 78),(R (R u22 Z1121 22) u24 24),(R (R u22 Z1121 22) u24 24)⟩,⟨Z2022,Z6616,Z2022,Z2022⟩,⟨(R u113 Z2928 113),Z7457,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4150 u78 78) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1358,(R Z5633 u112 112),Z1358,Z1358⟩,⟨Z2242,Z6857,Z2242,Z2242⟩,⟨Z3105,Z7620,Z3105,Z3105⟩⟩,⟨⟨Z495,Z4648,Z495,Z495⟩,⟨(R Z1542 u29 29),Z5994,(R Z1542 u29 29),(R Z1542 u29 29)⟩,⟨Z2456,(R Z7000 u92 92),Z2456,Z2456⟩,⟨Z3271,Z7783,Z3271,Z3271⟩⟩,⟨⟨(R u16 Z781 16),(R Z5066 u78 78),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1853,Z6334,Z1853,Z1853⟩,⟨(R u84 Z2669 84),Z7226,(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1276 u29 29),(R Z5274 u96 96),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u56 Z2061 56),Z6706,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2979,Z7480,Z2979,Z2979⟩⟩,⟨⟨(R u22 Z264 22),(R Z4188 u78 78),(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R Z1410 u92 92),(R Z5700 u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R Z2294 u112 112),Z6886,(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3180,Z7699,Z3180,Z3180⟩⟩,⟨⟨(R u107 Z547 107),(R Z4908 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1614 93),Z6044,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2517 113),Z7027,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3313 u96 96) u112 112),Z7822,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5114 u78 78) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1890,Z6416,Z1890,Z1890⟩,⟨Z2731,Z7260,Z2731,Z2731⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3864,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1312,(R (R Z5527 u87 87) u112 112),Z1312,Z1312⟩,⟨Z2177,Z6763,Z2177,Z2177⟩,⟨(R u43 Z3005 43),Z7533,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u72 Z335 72),(R Z4430 u96 96),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R Z1439 u20 20),(R Z5772 u96 96),(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨(R u109 Z2320 109),Z6939,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3201,(R Z7734 u92 92),Z3201,Z3201⟩⟩,⟨⟨(R Z613 u80 80),Z4935,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1731,Z6094,Z1731,Z1731⟩,⟨(R u113 Z2549 113),Z7098,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3352,Z7850,Z3352,Z3352⟩⟩,⟨⟨(R Z960 u20 20),(R Z5136 u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1965,Z6518,Z1965,Z1965⟩,⟨(R u56 Z2795 56),Z7409,(R u56 Z2795 56),(R u56 Z2795 56)⟩,Z3633⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R Z4068 u87 87),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1330,(R (R Z5579 u87 87) u112 112),Z1330,Z1330⟩,⟨(R u43 Z2225 43),Z6813,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3070,(R Z7595 u92 92),Z3070,Z3070⟩⟩,⟨⟨(R u65 Z440 65),(R Z4568 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1514 93),(R Z5823 u112 112),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2336 45),Z6967,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3241,(R Z7759 u92 92),Z3241,Z3241⟩⟩,⟨⟨Z688,(R Z5018 u96 96),Z688,Z688⟩,⟨Z1781,Z6232,Z1781,Z1781⟩,⟨(R u113 Z2603 113),Z7159,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3451⟩,⟨⟨(R u22 Z1045 22),(R (R Z5167 u78 78) u112 112),(R u22 Z1045 22),(R u22 Z1045 22)⟩,⟨Z1986,Z6572,Z1986,Z1986⟩,⟨(R u56 Z2846 56),Z7438,(R u56 Z2846 56),(R u56 Z2846 56)⟩,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3712,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u22 Z1100 22),(R Z5176 u78 78),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1991,Z6582,Z1991,Z1991⟩,⟨(R u56 Z2857 56),(R Z7445 u92 92),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4102 u112 112),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1341,Z5595,Z1341,Z1341⟩,⟨(R u107 Z2230 107),(R Z6839 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3078,Z7600,Z3078,Z3078⟩⟩,⟨⟨Z459,(R Z4578 u96 96),Z459,Z459⟩,⟨Z1519,(R Z5846 u112 112),Z1519,Z1519⟩,⟨(R u109 Z2361 109),Z6983,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3260,(R Z7768 u92 92),Z3260,Z3260⟩⟩,⟨⟨Z761,(R Z5037 u112 112),Z761,Z761⟩,⟨(R u107 Z1818 107),(R Z6310 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2616 113),(R Z7192 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3765,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1163,(R Z5237 u96 96),Z1163,Z1163⟩,⟨Z2046,Z6650,Z2046,Z2046⟩,⟨Z2950,Z7466,Z2950,Z2950⟩⟩,⟨⟨(R u65 Z226 65),(R Z4160 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1368,(R Z5663 u96 96),Z1368,Z1368⟩,⟨(R u43 Z2247 43),Z6869,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3139 109),Z7628,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4698 u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1578,Z6006,Z1578,Z1578⟩,⟨(R u113 Z2506 113),Z7005,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3276,Z7788,Z3276,Z3276⟩⟩,⟨⟨(R u16 Z790 16),(R Z5072 u78 78),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1866,Z6344,Z1866,Z1866⟩,⟨(R u49 Z2688 49),Z7246,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3842,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1287 93),(R Z5287 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u72 Z2082 72),Z6722,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2987,Z7485,Z2987,Z2987⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4233 u112 112),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1419,(R (R Z5756 u96 96) u112 112),Z1419,Z1419⟩,⟨(R u45 Z2307 45),Z6906,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3186,Z7714,Z3186,Z3186⟩⟩,⟨⟨(R u107 Z557 107),(R Z4914 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u16 Z1631 16),(R Z6062 u92 92),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2522,Z7033,Z2522,Z2522⟩,⟨Z3318,Z7832,Z3318,Z3318⟩⟩,⟨⟨(R u22 Z901 22),(R Z5120 u78 78),(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R u109 Z1930 109),Z6430,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 (R u22 Z2749 22) 56),Z7275,(R u56 (R u22 Z2749 22) 56),(R u56 (R u22 Z2749 22) 56)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1317,(R (R (R Z5546 u87 87) u96 96) u112 112),Z1317,Z1317⟩,⟨Z2200,Z6786,Z2200,Z2200⟩,⟨(R u107 Z3033 107),Z7538,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u72 Z383 72),Z4484,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1497 93),(R Z5778 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2325 109),Z6944,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3206,(R Z7739 u92 92),Z3206,Z3206⟩⟩,⟨⟨Z618,(R Z4981 u96 96),Z618,Z618⟩,⟨Z1768,Z6118,Z1768,Z1768⟩,⟨(R u113 Z2554 113),(R Z7134 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3373⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R (R Z5152 u78 78) u96 96) u112 112),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1970,Z6532,Z1970,Z1970⟩,⟨Z2827,Z7415,Z2827,Z2827⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1104 22),(R Z5181 u78 78),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1995,Z6590,Z1995,Z1995⟩,⟨(R u56 (R Z2864 u24 24) 56),(R Z7449 u92 92),(R u56 (R Z2864 u24 24) 56),(R u56 (R Z2864 u24 24) 56)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),(R Z4122 u78 78),(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1351,(R (R Z5612 u96 96) u112 112),Z1351,Z1351⟩,⟨(R u107 Z2235 107),Z6849,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3095,Z7604,Z3095,Z3095⟩⟩,⟨⟨Z478,(R Z4588 u96 96),Z478,Z478⟩,⟨(R u22 Z1533 22),(R Z5867 u112 112),(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6991,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3264,Z7775,Z3264,Z3264⟩⟩,⟨⟨(R Z772 u80 80),(R Z5050 u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u107 Z1830 107),Z6318,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u56 Z2640 56),Z7200,(R u56 Z2640 56),(R u56 Z2640 56)⟩,Z3464⟩⟩,⟨⟨⟨Z35,Z3794,Z35,Z35⟩,⟨Z1167,Z5255,Z1167,Z1167⟩,⟨Z2050,Z6662,Z2050,Z2050⟩,⟨Z2965,Z7473,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4170 u78 78) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1397,(R (R Z5667 u96 96) u112 112),Z1397,Z1397⟩,⟨(R u43 Z2252 43),Z6873,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7688 u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4705 u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1582,Z6014,Z1582,Z1582⟩,⟨(R u113 Z2510 113),Z7012,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3280,Z7792,Z3280,Z3280⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R (R Z5106 u78 78) u87 87),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1879,Z6366,Z1879,Z1879⟩,⟨(R u113 Z2713 113),(R Z7250 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1299 93),(R Z5304 u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6739,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2991,(R Z7491 u92 92),Z2991,Z2991⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4384 u87 87) u96 96),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1426,(R (R Z5763 u96 96) u112 112),Z1426,Z1426⟩,⟨(R u109 Z2313 109),Z6915,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3193,Z7725,Z3193,Z3193⟩⟩,⟨⟨(R u16 Z576 16),(R Z4919 u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u16 Z1641 16),Z6074,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2526 49),Z7071,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3324,Z7839,Z3324,Z3324⟩⟩,⟨⟨(R Z934 u86 86),(R Z5126 u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1943,Z6442,Z1943,Z1943⟩,⟨Z2777,Z7283,Z2777,Z2777⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1321,(R (R Z5554 u87 87) u112 112),Z1321,Z1321⟩,⟨Z2204,Z6792,Z2204,Z2204⟩,⟨(R u107 Z3042 107),Z7584,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z4554 u96 96),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u93 Z1503 93),(R Z5786 u96 96),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨Z2329,Z6953,Z2329,Z2329⟩,⟨Z3210,(R Z7748 u92 92),Z3210,Z3210⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4997 u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1772,Z6174,Z1772,Z1772⟩,⟨(R u113 Z2558 113),Z7139,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3385⟩,⟨⟨(R u84 Z1025 84),(R Z5157 u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1976,(R Z6546 u92 92),Z1976,Z1976⟩,⟨(R (R Z2837 u87 87) u120 120),Z7420,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1114 22),(R (R Z5186 u78 78) u112 112),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2018,Z6598,Z2018,Z2018⟩,⟨(R u49 Z2902 49),Z7454,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),(R Z4138 u78 78),(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨(R Z1355 u92 92),(R Z5620 u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2239 107),Z6853,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3102 u92 92),Z7614,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z485,(R Z4630 u112 112),Z485,Z485⟩,⟨(R u22 Z1537 22),Z5970,(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6996 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3268,Z7779,Z3268,Z3268⟩⟩,⟨⟨Z776,(R (R Z5063 u78 78) u96 96),Z776,Z776⟩,⟨Z1849,Z6328,Z1849,Z1849⟩,⟨(R u84 Z2663 84),(R Z7217 u92 92),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3818,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1257,(R Z5270 u96 96),Z1257,Z1257⟩,⟨(R u56 Z2055 56),Z6696,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2973,Z7477,Z2973,Z2973⟩⟩,⟨⟨Z247,(R Z4182 u78 78),Z247,Z247⟩,⟨(R Z1407 u92 92),Z5690,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2276 107),Z6880,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3171,(R Z7695 u92 92),Z3171,Z3171⟩⟩,⟨⟨(R u43 Z532 43),Z4732,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1592,Z6034,Z1592,Z1592⟩,⟨(R u113 Z2514 113),Z7023,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u56 Z3284 56),Z7817,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5110 u78 78) u87 87) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1887,(R Z6410 u92 92),Z1887,Z1887⟩,⟨(R u113 Z2720 113),(R Z7255 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1309,(R (R Z5511 u87 87) u96 96),Z1309,Z1309⟩,⟨Z2155,Z6758,Z2155,Z2155⟩,⟨Z2996,(R Z7527 u92 92),Z2996,Z2996⟩⟩,⟨⟨(R u72 Z330 72),(R Z4414 u87 87),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R Z1435 u20 20),(R Z5768 u96 96),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u109 Z2317 109),(R Z6936 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3198,Z7730,Z3198,Z3198⟩⟩,⟨⟨Z593,Z4929,Z593,Z593⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6088,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2530 49),Z7079,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3333,Z7845,Z3333,Z3333⟩⟩,⟨⟨(R Z957 u20 20),(R Z5132 u78 78),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1961,(R Z6496 u92 92),Z1961,Z1961⟩,⟨(R (R Z2784 u86 86) u120 120),Z7292,(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩,Z3619⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3885,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1325,(R (R Z5572 u87 87) u112 112),Z1325,Z1325⟩,⟨(R u43 Z2213 43),Z6809,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3063,(R Z7590 u92 92),Z3063,Z3063⟩⟩,⟨⟨(R u1 Z414 1),(R Z4562 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1509 93),(R Z5791 u112 112),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2333 45),Z6963,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3235,(R Z7755 u92 92),Z3235,Z3235⟩⟩,⟨⟨(R u16 Z682 16),(R Z5014 u96 96),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1778,Z6198,Z1778,Z1778⟩,⟨(R u49 Z2588 49),Z7144,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3417⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R Z5164 u78 78),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1982,(R Z6564 u92 92),Z1982,Z1982⟩,⟨(R u56 Z2842 56),Z7435,(R u56 Z2842 56),(R u56 Z2842 56)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1159,(R Z5223 u87 87),Z1159,Z1159⟩,⟨Z2032,Z6628,Z2032,Z2032⟩,⟨(R u113 Z2934 113),Z7458,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4152 u78 78) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1359 u92 92),(R Z5638 u112 112),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2243 43),Z6863,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3108 45),Z7622,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z499,(R Z4654 u112 112),Z499,Z499⟩,⟨(R u93 Z1552 93),Z5996,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u49 Z2490 49),Z7001,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u56 Z3272 56),Z7784,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨(R u16 Z783 16),(R Z5067 u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1856,Z6336,Z1856,Z1856⟩,⟨(R u84 Z2670 84),(R Z7238 u92 92),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3828,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1278,(R Z5275 u96 96),Z1278,Z1278⟩,⟨(R u56 Z2063 56),Z6708,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2983,Z7481,Z2983,Z2983⟩⟩,⟨⟨(R u22 Z267 22),Z4202,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z1411 u92 92),(R Z5701 u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2298 45),Z6888,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3181,Z7700,Z3181,Z3181⟩⟩,⟨⟨(R u107 Z548 107),(R Z4909 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1617,Z6046,Z1617,Z1617⟩,⟨(R u113 Z2518 113),Z7029,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7823,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5115 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z1892 45),Z6418,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2734,Z7261,Z2734,Z2734⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1313,(R (R Z5542 u87 87) u96 96),Z1313,Z1313⟩,⟨Z2178,Z6780,Z2178,Z2178⟩,⟨(R u43 Z3009 43),Z7534,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z341,(R Z4432 u96 96),Z341,Z341⟩,⟨(R u93 Z1493 93),(R Z5773 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),Z6940,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3202,(R Z7735 u92 92),Z3202,Z3202⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4967 u87 87),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1742,Z6098,Z1742,Z1742⟩,⟨(R u113 Z2550 113),Z7103,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3353,Z7851,Z3353,Z3353⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z5148 u78 78) u96 96),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1966,Z6520,Z1966,Z1966⟩,⟨(R u56 Z2796 56),Z7410,(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z3635⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z4076,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1333,(R (R Z5580 u87 87) u112 112),Z1333,Z1333⟩,⟨(R u107 Z2226 107),Z6814,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3073,(R Z7596 u92 92),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4569 u96 96) u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u93 Z1515 93),(R Z5830 u112 112),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2337 45),Z6968,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3242,(R Z7761 u92 92),Z3242,Z3242⟩⟩,⟨⟨Z696,(R Z5019 u96 96),Z696,Z696⟩,⟨Z1782,Z6298,Z1782,Z1782⟩,⟨(R u113 Z2604 113),Z7160,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3452⟩,⟨⟨(R u22 Z1046 22),(R Z5170 u78 78),(R u22 Z1046 22),(R u22 Z1046 22)⟩,⟨Z1987,Z6574,Z1987,Z1987⟩,⟨(R u56 Z2848 56),Z7440,(R u56 Z2848 56),(R u56 Z2848 56)⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u22 Z1101 22),(R Z5177 u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1992,Z6584,Z1992,Z1992⟩,⟨(R u56 Z2861 56),(R Z7446 u92 92),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z176,(R Z4104 u112 112),Z176,Z176⟩,⟨Z1342,(R Z5608 u96 96),Z1342,Z1342⟩,⟨(R u107 Z2232 107),(R Z6842 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3083,Z7601,Z3083,Z3083⟩⟩,⟨⟨Z471,(R Z4580 u96 96),Z471,Z471⟩,⟨(R u22 Z1530 22),(R Z5854 u112 112),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u109 Z2363 109),Z6986,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3261,Z7769,Z3261,Z3261⟩⟩,⟨⟨Z762,(R Z5042 u112 112),Z762,Z762⟩,⟨(R u107 Z1819 107),(R Z6312 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2617 113),Z7193,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3773,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1164,(R Z5242 u112 112),Z1164,Z1164⟩,⟨Z2047,Z6654,Z2047,Z2047⟩,⟨Z2958,Z7467,Z2958,Z2958⟩⟩,⟨⟨(R u65 Z227 65),(R Z4164 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1369,(R Z5664 u96 96),Z1369,Z1369⟩,⟨(R u43 Z2248 43),Z6870,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7629,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4700 u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1579,Z6007,Z1579,Z1579⟩,⟨(R u113 Z2507 113),Z7006,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3277,Z7789,Z3277,Z3277⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z5102 u78 78) u87 87),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1875,Z6346,Z1875,Z1875⟩,⟨(R u49 Z2694 49),Z7247,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3843,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1290,Z5290,Z1290,Z1290⟩,⟨(R u72 Z2088 72),Z6724,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2988,Z7486,Z2988,Z2988⟩⟩,⟨⟨Z300,(R Z4234 u112 112),Z300,Z300⟩,⟨Z1420,(R Z5758 u96 96),Z1420,Z1420⟩,⟨(R u45 Z2309 45),(R Z6907 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3188,Z7719,Z3188,Z3188⟩⟩,⟨⟨(R u107 Z558 107),(R Z4915 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u16 Z1635 16),(R Z6064 u92 92),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u49 Z2523 49),Z7035,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3319,Z7833,Z3319,Z3319⟩⟩,⟨⟨(R Z907 u20 20),(R Z5121 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u109 Z1931 109),Z6434,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 (R u22 Z2750 22) 56),Z7279,(R u56 (R u22 Z2750 22) 56),(R u56 (R u22 Z2750 22) 56)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1318,(R (R Z5548 u87 87) u96 96),Z1318,Z1318⟩,⟨Z2201,Z6787,Z2201,Z2201⟩,⟨(R u107 Z3035 107),Z7553,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z4494 u112 112),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u93 Z1498 93),(R (R Z5780 u96 96) u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2326 109),Z6945,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3207,(R Z7740 u92 92),Z3207,Z3207⟩⟩,⟨⟨(R u45 Z622 45),(R Z4986 u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1769,Z6134,Z1769,Z1769⟩,⟨(R u113 Z2555 113),(R Z7135 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3375⟩,⟨⟨(R u84 Z1019 84),(R (R Z5154 u78 78) u96 96),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1972,(R Z6534 u92 92),Z1972,Z1972⟩,⟨Z2830,Z7417,Z2830,Z2830⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1105 22),(R Z5182 u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1996,Z6592,Z1996,Z1996⟩,⟨(R u56 (R Z2865 u24 24) 56),(R Z7451 u92 92),(R u56 (R Z2865 u24 24) 56),(R u56 (R Z2865 u24 24) 56)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4124 u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1352,(R Z5614 u96 96),Z1352,Z1352⟩,⟨(R u107 Z2236 107),Z6850,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3099,Z7608,Z3099,Z3099⟩⟩,⟨⟨Z480,Z4600,Z480,Z480⟩,⟨(R u22 Z1534 22),(R Z5868 u112 112),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6992 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3265,Z7776,Z3265,Z3265⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5059 u78 78) u87 87),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1833,Z6320,Z1833,Z1833⟩,⟨(R u56 Z2645 56),Z7201,(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3797,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1168,Z5257,Z1168,Z1168⟩,⟨Z2051,Z6670,Z2051,Z2051⟩,⟨Z2968,Z7474,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4172 u78 78) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1398,(R Z5669 u96 96),Z1398,Z1398⟩,⟨(R u107 Z2270 107),Z6874,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7690 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z512,(R Z4706 u112 112),Z512,Z512⟩,⟨Z1589,Z6016,Z1589,Z1589⟩,⟨(R u113 Z2511 113),Z7016,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u56 Z3281 56),Z7793,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R (R Z5107 u78 78) u87 87),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1884,Z6378,Z1884,Z1884⟩,⟨(R u113 Z2714 113),(R Z7251 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1304,(R Z5305 u112 112),Z1304,Z1304⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6742,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2993,Z7492,Z2993,Z2993⟩⟩,⟨⟨(R Z322 u8 8),(R Z4392 u87 87),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1429,(R Z5765 u96 96),Z1429,Z1429⟩,⟨(R u109 Z2314 109),Z6916,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3195,Z7726,Z3195,Z3195⟩⟩,⟨⟨(R u16 Z577 16),(R Z4920 u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u16 Z1644 16),Z6078,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2527 49),(R Z7072 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3325,Z7841,Z3325,Z3325⟩⟩,⟨⟨Z936,(R (R Z5128 u78 78) u96 96),Z936,Z936⟩,⟨Z1955,Z6446,Z1955,Z1955⟩,⟨(R Z2781 u120 120),Z7284,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3615⟩⟩,⟨⟨⟨Z139,Z3882,Z139,Z139⟩,⟨Z1322,(R (R Z5561 u87 87) u112 112),Z1322,Z1322⟩,⟨Z2205,Z6797,Z2205,Z2205⟩,⟨(R u107 Z3044 107),Z7586,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z4556 u96 96),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u93 Z1504 93),(R Z5787 u96 96),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 Z2330 45),Z6960,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3211,(R Z7750 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4999,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1774,Z6178,Z1774,Z1774⟩,⟨Z2575,Z7140,Z2575,Z2575⟩,Z3388⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R Z5158 u78 78),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1979,(R Z6554 u92 92),Z1979,Z1979⟩,⟨(R (R Z2838 u87 87) u120 120),Z7421,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1115 22),(R Z5190 u78 78),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2020,Z6600,Z2020,Z2020⟩,⟨(R u113 Z2921 113),Z7455,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4142 u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1356 u92 92),Z5622,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2240 107),Z6854,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3103 u92 92),Z7618,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z488,(R Z4632 u112 112),Z488,Z488⟩,⟨Z1538,Z5972,Z1538,Z1538⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6997 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u56 Z3269 56),Z7781,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨(R u16 Z778 16),(R Z5064 u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1850,Z6330,Z1850,Z1850⟩,⟨(R u84 Z2664 84),Z7218,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1258,(R Z5271 u96 96),Z1258,Z1258⟩,⟨(R u56 Z2057 56),Z6698,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2976,Z7478,Z2976,Z2976⟩⟩,⟨⟨(R u22 Z255 22),(R Z4184 u78 78),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R Z1408 u92 92),(R Z5693 u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2277 107),Z6882,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3176,(R Z7696 u92 92),Z3176,Z3176⟩⟩,⟨⟨(R u107 Z542 107),(R Z4904 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1610 93),Z6036,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2515 113),Z7024,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3291,Z7819,Z3291,Z3291⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5112 u78 78) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1888,(R Z6412 u92 92),Z1888,Z1888⟩,⟨(R u113 Z2725 113),(R Z7256 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3564⟩⟩,⟨⟨⟨Z87,Z3862,Z87,Z87⟩,⟨Z1310,(R (R Z5516 u87 87) u112 112),Z1310,Z1310⟩,⟨Z2175,Z6760,Z2175,Z2175⟩,⟨Z2997,Z7531,Z2997,Z2997⟩⟩,⟨⟨(R u72 Z331 72),(R Z4416 u87 87),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1437 u20 20),(R (R Z5769 u96 96) u112 112),(R Z1437 u20 20),(R Z1437 u20 20)⟩,⟨(R u109 Z2318 109),Z6937,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3199,Z7732,Z3199,Z3199⟩⟩,⟨⟨Z606,Z4930,Z606,Z606⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6090,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2531 49),Z7081,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3337,Z7847,Z3337,Z3337⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z5133 u78 78) u112 112),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1962,Z6500,Z1962,Z1962⟩,⟨(R (R Z2786 u86 86) u120 120),(R Z7401 u92 92),(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3886,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1326,(R Z5576 u87 87),Z1326,Z1326⟩,⟨(R u43 Z2214 43),Z6811,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3065,(R Z7592 u92 92),Z3065,Z3065⟩⟩,⟨⟨(R u65 Z434 65),(R Z4564 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1510 93),(R Z5797 u112 112),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2334 45),Z6965,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3236,(R Z7757 u92 92),Z3236,Z3236⟩⟩,⟨⟨(R u16 Z683 16),(R Z5015 u96 96),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1779,Z6218,Z1779,Z1779⟩,⟨(R u49 Z2591 49),Z7152,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3418⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R Z5165 u78 78),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1983,(R Z6566 u92 92),Z1983,Z1983⟩,⟨(R u56 Z2843 56),Z7436,(R u56 Z2843 56),(R u56 Z2843 56)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1160,(R (R Z5225 u87 87) u96 96),Z1160,Z1160⟩,⟨Z2038,Z6630,Z2038,Z2038⟩,⟨(R u113 Z2937 113),Z7459,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4154 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1360,(R Z5644 u112 112),Z1360,Z1360⟩,⟨(R u43 Z2244 43),Z6865,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3119 45),Z7623,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z500,(R Z4656 u112 112),Z500,Z500⟩,⟨(R (R (R Z1571 u78 78) u86 86) u96 96),Z5998,(R (R (R Z1571 u78 78) u86 86) u96 96),(R (R (R Z1571 u78 78) u86 86) u96 96)⟩,⟨(R u49 Z2496 49),Z7002,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u56 Z3273 56),Z7785,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z5068 u78 78) u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1858,Z6338,Z1858,Z1858⟩,⟨(R u84 Z2674 84),Z7239,(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1281 93),(R Z5276 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2066 56),Z6710,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2984,Z7482,Z2984,Z2984⟩⟩,⟨⟨(R Z269 u8 8),(R Z4214 u96 96),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1414,(R Z5753 u96 96),Z1414,Z1414⟩,⟨(R u45 Z2299 45),Z6892,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3182,Z7701,Z3182,Z3182⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4911 u78 78) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1623 u87 87) u96 96),Z6050,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u113 Z2519 113),Z7030,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),Z7828,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5117 u78 78) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1918 109),Z6422,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2736 56),Z7263,(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1314,(R (R Z5543 u87 87) u96 96),Z1314,Z1314⟩,⟨Z2180,Z6782,Z2180,Z2180⟩,⟨(R u43 Z3018 43),Z7535,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z344,(R Z4450 u112 112),Z344,Z344⟩,⟨(R u93 Z1494 93),(R (R Z5774 u96 96) u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2322 109),Z6941,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3203,(R Z7736 u92 92),Z3203,Z3203⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4969 u87 87) u96 96),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1754,Z6100,Z1754,Z1754⟩,⟨(R u113 Z2551 113),Z7104,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3355,Z7852,Z3355,Z3355⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z5149 u78 78) u96 96),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1967,Z6526,Z1967,Z1967⟩,⟨(R u56 Z2797 56),Z7412,(R u56 Z2797 56),(R u56 Z2797 56)⟩,Z3637⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4082 u96 96),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1338,(R Z5588 u96 96),Z1338,Z1338⟩,⟨(R u107 Z2227 107),Z6830,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3074,Z7597,Z3074,Z3074⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4570 u96 96) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1516 93),(R Z5838 u112 112),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2338 45),Z6969,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3244,(R Z7764 u92 92),Z3244,Z3244⟩⟩,⟨⟨Z724,(R Z5020 u96 96),Z724,Z724⟩,⟨Z1784,Z6300,Z1784,Z1784⟩,⟨(R u113 Z2612 113),Z7171,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3454⟩,⟨⟨(R Z1068 u29 29),(R Z5172 u78 78),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1988,Z6576,Z1988,Z1988⟩,⟨(R u56 Z2851 56),Z7442,(R u56 Z2851 56),(R u56 Z2851 56)⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3715,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 Z1102 22),(R (R Z5178 u78 78) u112 112),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1993,Z6586,Z1993,Z1993⟩,⟨(R u56 (R Z2862 u24 24) 56),(R Z7447 u92 92),(R u56 (R Z2862 u24 24) 56),(R u56 (R Z2862 u24 24) 56)⟩⟩,⟨⟨(R u84 Z177 84),Z4116,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1343,(R Z5610 u96 96),Z1343,Z1343⟩,⟨(R u107 Z2233 107),(R Z6844 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3089,Z7602,Z3089,Z3089⟩⟩,⟨⟨Z472,(R Z4582 u96 96),Z472,Z472⟩,⟨Z1531,(R Z5856 u112 112),Z1531,Z1531⟩,⟨(R (R Z2381 u78 78) u112 112),Z6988,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3262,Z7771,Z3262,Z3262⟩⟩,⟨⟨Z764,(R Z5048 u112 112),Z764,Z764⟩,⟨(R u107 Z1827 107),Z6314,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2626,Z7196,Z2626,Z2626⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3774,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1165,(R Z5248 u96 96),Z1165,Z1165⟩,⟨Z2048,Z6658,Z2048,Z2048⟩,⟨Z2959,Z7468,Z2959,Z2959⟩⟩,⟨⟨(R u65 Z231 65),(R Z4166 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1383,(R Z5665 u96 96),Z1383,Z1383⟩,⟨(R u43 Z2249 43),Z6871,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3143 109),Z7631,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4702 u112 112),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1580,Z6008,Z1580,Z1580⟩,⟨(R u113 Z2508 113),Z7007,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u56 Z3278 56),Z7790,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z5103 u78 78) u87 87),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1876,Z6348,Z1876,Z1876⟩,⟨(R u113 Z2708 113),(R Z7248 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3847,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1292 93),(R Z5293 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2096 u112 112) u120 120),Z6725,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2989,Z7487,Z2989,Z2989⟩⟩,⟨⟨Z316,(R Z4236 u112 112),Z316,Z316⟩,⟨Z1423,(R Z5761 u96 96),Z1423,Z1423⟩,⟨(R u45 Z2311 45),Z6908,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3189,Z7721,Z3189,Z3189⟩⟩,⟨⟨Z559,(R (R Z4916 u78 78) u112 112),Z559,Z559⟩,⟨(R u16 Z1637 16),Z6066,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2524 49),Z7036,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,Z7836,Z3320,Z3320⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z5122 u78 78) u112 112),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u109 Z1936 109),Z6436,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u22 Z2754 22),Z7281,(R u22 Z2754 22),(R u22 Z2754 22)⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1319,(R (R Z5549 u87 87) u96 96),Z1319,Z1319⟩,⟨Z2202,Z6788,Z2202,Z2202⟩,⟨(R u107 Z3037 107),(R Z7578 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4496 u112 112),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1500 93),(R (R Z5781 u96 96) u112 112),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2327 109),(R Z6949 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3208,(R Z7746 u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u109 Z657 109),Z4988,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1770,Z6156,Z1770,Z1770⟩,⟨(R u113 Z2556 113),(R Z7136 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3380⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R Z5155 u78 78) u96 96),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1973,(R Z6536 u92 92),Z1973,Z1973⟩,⟨(R (R Z2835 u87 87) u120 120),Z7418,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1112 22),(R (R Z5184 u78 78) u112 112),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2006,Z6594,Z2006,Z2006⟩,⟨(R u56 (R Z2866 u24 24) 56),(R Z7452 u92 92),(R u56 (R Z2866 u24 24) 56),(R u56 (R Z2866 u24 24) 56)⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),(R (R Z4134 u78 78) u87 87),(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨Z1353,(R Z5615 u96 96),Z1353,Z1353⟩,⟨(R u107 Z2237 107),Z6851,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3100 u92 92),Z7612,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z483,(R Z4604 u112 112),Z483,Z483⟩,⟨Z1535,Z5872,Z1535,Z1535⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6993 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u56 Z3266 56),Z7777,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R Z774 u80 80),(R Z5060 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1837,Z6322,Z1837,Z1837⟩,⟨(R Z2652 u20 20),Z7206,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1173 u24 24),(R Z5268 u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u56 Z2052 56),Z6676,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2970,Z7475,Z2970,Z2970⟩⟩,⟨⟨(R u65 Z239 65),(R Z4178 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1400,(R Z5670 u96 96),Z1400,Z1400⟩,⟨(R u107 Z2271 107),Z6878,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7692 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4708 u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1590,Z6026,Z1590,Z1590⟩,⟨(R u113 Z2512 113),Z7018,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u56 Z3282 56),Z7795,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5108 u78 78) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1885,Z6382,Z1885,Z1885⟩,⟨(R u113 Z2718 113),(R Z7253 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1307,(R Z5306 u112 112),Z1307,Z1307⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6751,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2994,Z7497,Z2994,Z2994⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4402 u87 87) u112 112),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1432,(R Z5766 u96 96),Z1432,Z1432⟩,⟨(R u109 Z2315 109),Z6933,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3196,Z7728,Z3196,Z3196⟩⟩,⟨⟨Z579,Z4924,Z579,Z579⟩,⟨(R Z1647 u24 24),Z6082,(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R u49 Z2528 49),Z7073,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3326,Z7842,Z3326,Z3326⟩⟩,⟨⟨Z953,(R Z5129 u78 78),Z953,Z953⟩,⟨Z1956,Z6448,Z1956,Z1956⟩,⟨(R (R Z2782 u86 86) u120 120),Z7288,(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩,Z3616⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨Z1323,(R Z5566 u87 87),Z1323,Z1323⟩,⟨Z2206,Z6800,Z2206,Z2206⟩,⟨Z3047,Z7587,Z3047,Z3047⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R Z4558 u96 96),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u93 Z1506 93),(R Z5788 u96 96),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2331 45),(R Z6961 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3232,(R Z7752 u92 92),Z3232,Z3232⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5012 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1775,Z6182,Z1775,Z1775⟩,⟨(R u49 Z2576 49),Z7141,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3412⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R Z5159 u78 78),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1980,(R Z6556 u92 92),Z1980,Z1980⟩,⟨(R Z2839 u87 87),Z7422,(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u22 Z1117 22) u24 24),(R Z5191 u78 78),(R (R u22 Z1117 22) u24 24),(R (R u22 Z1117 22) u24 24)⟩,⟨Z2021,Z6602,Z2021,Z2021⟩,⟨(R u113 Z2924 113),Z7456,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z194,(R Z4144 u78 78),Z194,Z194⟩,⟨(R Z1357 u92 92),Z5629,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2241 107),Z6855,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3104 u92 92),Z7619,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z489,Z4644,Z489,Z489⟩,⟨(R u22 Z1539 22),Z5978,(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u16 Z2455 16),(R Z6999 u92 92),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3270,Z7782,Z3270,Z3270⟩⟩,⟨⟨(R u16 Z780 16),(R Z5065 u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1851,Z6332,Z1851,Z1851⟩,⟨Z2668,Z7221,Z2668,Z2668⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1275 u29 29),(R (R Z5272 u96 96) u112 112),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2060,Z6700,Z2060,Z2060⟩,⟨Z2978,Z7479,Z2978,Z2978⟩⟩,⟨⟨(R u22 Z257 22),(R Z4186 u78 78),(R u22 Z257 22),(R u22 Z257 22)⟩,⟨(R Z1409 u92 92),(R Z5699 u112 112),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2278 107),Z6883,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3179,Z7698,Z3179,Z3179⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4907 u78 78) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1611 93),Z6042,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2516 113),Z7026,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3312 u96 96) u120 120),Z7820,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5113 u78 78) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1889,Z6414,Z1889,Z1889⟩,⟨(R u113 Z2726 113),Z7258,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3569⟩⟩,⟨⟨⟨Z88,Z3863,Z88,Z88⟩,⟨Z1311,(R (R Z5522 u87 87) u96 96),Z1311,Z1311⟩,⟨Z2176,Z6761,Z2176,Z2176⟩,⟨Z2998,Z7532,Z2998,Z2998⟩⟩,⟨⟨(R u72 Z333 72),Z4422,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R Z1438 u20 20),(R Z5771 u96 96),(R Z1438 u20 20),(R Z1438 u20 20)⟩,⟨(R u109 Z2319 109),Z6938,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3200,(R Z7733 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4932 u112 112),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6092,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2532 49),Z7086,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3351,Z7849,Z3351,Z3351⟩⟩,⟨⟨(R Z959 u20 20),(R Z5135 u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1964,Z6510,Z1964,Z1964⟩,⟨Z2787,Z7402,Z2787,Z2787⟩,Z3632⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4052 u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1327,(R (R Z5578 u87 87) u112 112),Z1327,Z1327⟩,⟨(R u43 Z2222 43),Z6812,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3067,(R Z7593 u92 92),Z3067,Z3067⟩⟩,⟨⟨(R u65 Z437 65),(R Z4566 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1513 93),(R Z5818 u112 112),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2335 45),Z6966,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3237,(R Z7758 u92 92),Z3237,Z3237⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z5016 u96 96) u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1780,Z6230,Z1780,Z1780⟩,⟨(R u113 Z2602 113),Z7158,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3420⟩,⟨⟨Z1042,(R Z5166 u78 78),Z1042,Z1042⟩,⟨Z1985,(R Z6568 u92 92),Z1985,Z1985⟩,⟨(R u56 Z2845 56),Z7437,(R u56 Z2845 56),(R u56 Z2845 56)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1161,(R (R Z5230 u87 87) u112 112),Z1161,Z1161⟩,⟨Z2043,Z6634,Z2043,Z2043⟩,⟨Z2942,Z7460,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z221 65),(R Z4156 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1362,(R Z5645 u112 112),Z1362,Z1362⟩,⟨(R u43 Z2245 43),Z6866,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 Z3134 109),Z7626,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z501,(R Z4674 u112 112),Z501,Z501⟩,⟨Z1572,Z6002,Z1572,Z1572⟩,⟨(R u49 Z2502 49),Z7003,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3274,Z7786,Z3274,Z3274⟩⟩,⟨⟨(R u16 Z787 16),(R Z5070 u78 78),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1862,Z6340,Z1862,Z1862⟩,⟨(R Z2675 u120 120),Z7242,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1284,Z5278,Z1284,Z1284⟩,⟨Z2076,Z6712,Z2076,Z2076⟩,⟨Z2985,Z7483,Z2985,Z2985⟩⟩,⟨⟨(R u72 Z277 72),(R Z4216 u96 96),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1416,(R Z5754 u96 96),Z1416,Z1416⟩,⟨(R u45 Z2300 45),Z6897,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3184,Z7703,Z3184,Z3184⟩⟩,⟨⟨(R u107 Z554 107),(R Z4912 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1626,Z6052,Z1626,Z1626⟩,⟨(R u113 Z2520 113),Z7031,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),Z7829,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z883,(R Z5118 u78 78),Z883,Z883⟩,⟨(R u109 Z1924 109),Z6426,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2745 56),Z7264,(R u56 Z2745 56),(R u56 Z2745 56)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1315,(R (R Z5544 u87 87) u96 96),Z1315,Z1315⟩,⟨Z2196,(R Z6783 u92 92),Z2196,Z2196⟩,⟨(R u107 Z3028 107),Z7536,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4474 u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u93 Z1495 93),(R Z5776 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2323 109),Z6942,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3204,(R Z7737 u92 92),Z3204,Z3204⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z4974 u87 87) u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1755,Z6110,Z1755,Z1755⟩,⟨(R u113 Z2552 113),(R Z7128 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3357⟩,⟨⟨(R u84 Z972 84),(R (R Z5150 u78 78) u96 96),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1968,Z6528,Z1968,Z1968⟩,⟨Z2807,(R Z7413 u92 92),Z2807,Z2807⟩,Z3639⟩⟩,⟨⟨⟨(R u84 (R u72 Z173 72) 84),(R Z4084 u96 96),(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1339,Z5590,Z1339,Z1339⟩,⟨(R u107 Z2228 107),Z6833,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3075,Z7598,Z3075,Z3075⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4571 u96 96) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u93 Z1517 93),Z5842,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2339 45),Z6970,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3246,(R Z7765 u92 92),Z3246,Z3246⟩⟩,⟨⟨(R u16 Z732 16),(R Z5024 u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u43 Z1789 43),Z6306,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2613 113),Z7189,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3455⟩,⟨⟨(R u93 Z1088 93),(R (R Z5173 u78 78) u112 112),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1989,Z6578,Z1989,Z1989⟩,⟨(R u56 Z2852 56),Z7443,(R u56 Z2852 56),(R u56 Z2852 56)⟩,Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32428 ok32428)
