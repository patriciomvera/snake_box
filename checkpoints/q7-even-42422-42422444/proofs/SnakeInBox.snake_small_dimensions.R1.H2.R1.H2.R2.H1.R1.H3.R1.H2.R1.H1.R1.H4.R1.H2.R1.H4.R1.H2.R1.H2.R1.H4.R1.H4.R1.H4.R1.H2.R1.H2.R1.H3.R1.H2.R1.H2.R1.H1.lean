import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s41519 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3359103) (lf 891803993603883046) (lf 1106053)) (node (lf 57727649128485) (lf 8043735281518988918842) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111478853765) (lf 1157536166317735978) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587355) (lf 8707601871202370748430) (lf 17114587355) (lf 17114587355))) (node (node (lf 24191134990349) (lf 8855419025868775440412) (lf 1071964471641882692) (lf 24191134990349)) (node (lf 130304812884133) (lf 9150666037728258162766) (lf 130304812884133) (lf 130304812884133)) (node (lf 981897982156300426) (lf 639585915219591176) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826572574767) (lf 882795691481792532) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7674638256168252850316) (lf 9371873823335123632168) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550856885) (lf 1157518572118163468) (lf 12550856885) (lf 12550856885)) (node (lf 131406606491851) (lf 8707745983091911983112) (lf 131406606491851) (lf 131406606491851)) (node (lf 1153058409375531192) (lf 127551536955412) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 103914386186381) (lf 9298077843139431333934) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107771) (lf 747686059164614682) (lf 8389107771) (lf 8389107771)) (node (lf 8120901719) (lf 7305658327697637818380) (lf 8120901719) (lf 8120901719)) (node (lf 3522841) (lf 1062934182642941978) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208351879) (lf 9297996761853464100880) (lf 7453376411968333201450) (lf 11208351879)) (node (lf 101716168319113) (lf 8855355999663247949896) (lf 101716168319113) (lf 101716168319113)) (node (lf 117661570236615) (lf 141300398456900) (lf 117661570236615) (lf 117661570236615)) (node (lf 1827025) (lf 882783597793673230) (lf 1827025) (lf 1827025))) (node (node (lf 112710479093893) (lf 9297996769550045495326) (lf 1062958371630317638) (lf 112710479093893)) (node (lf 61026049810471) (lf 9372026971011221946454) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344237589254090412032012) (lf 765686706262409224) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1974385) (lf 1062940778772611092) (lf 1974385) (lf 1974385))) (node (node (lf 12282224793) (lf 8855220876281263800364) (lf 12282224793) (lf 12282224793)) (node (lf 1499191) (lf 88520215658510) (lf 1499191) (lf 1499191)) (node (lf 5436465169) (lf 74774978641928) (lf 5436465169) (lf 5436465169)) (node (lf 68727329366077) (lf 738675006787321882) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10671579279) (lf 9371927869829187059758) (lf 10671579279) (lf 10671579279)) (node (lf 4228341815) (lf 1157554856941944858) (lf 4228341815) (lf 4228341815)) (node (lf 14564270233) (lf 882782500966400012) (lf 14564270233) (lf 14564270233)) (node (lf 3391797) (lf 765702102109732900) (lf 3391797) (lf 3391797)))) (node (node (node (lf 84122371432581) (lf 6641602569237720039448) (lf 93466676314154) (lf 84122371432581)) (node (lf 102816082665643) (lf 9150566955237920948296) (lf 102816082665643) (lf 102816082665643)) (node (lf 57730333745161) (lf 141300801126474) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129453998121) (lf 8560199055398266290190) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 96216999387275) (lf 8855211866882985787432) (lf 127551268520018) (lf 96216999387275)) (node (lf 131404458746027) (lf 88521021857818) (lf 131404458746027) (lf 131404458746027)) (node (lf 130305886822541) (lf 7453178234893030866952) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057856689) (lf 909834881834975252) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14563877001) (lf 9298077842039919706156) (lf 14563877001) (lf 14563877001)) (node (lf 3825639449) (lf 1157552657113350158) (lf 3825639449) (lf 3825639449)) (node (lf 16174948497) (lf 639588120819515404) (lf 16174948497) (lf 16174948497)) (node (lf 115457138711701987074490430) (lf 7305676349792728727578) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1319057) (lf 9372026952319524274228) (lf 1319057) (lf 1319057)) (node (lf 17114325175) (lf 909817289648668705) (lf 17114325175) (lf 17114325175)) (node (lf 999920078253801626) (lf 76974001897484) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3391821) (lf 891802893958037540) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9597722763) (lf 8043492070646436053020) (lf 909834882371895364) (lf 9597722763)) (node (lf 59926403964941) (lf 9371927886321861476428) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668906121) (lf 141303082860652) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792233005) (lf 78073513820174) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7600842271574514024582) (lf 8855274917277769089064) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3288703017) (lf 1157518571849728008) (lf 3288703017) (lf 3288703017)) (node (lf 52232104534031) (lf 7231871349203642138632) (lf 52232104534031) (lf 52232104534031)) (node (lf 66528440148023) (lf 111056177938452) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 102815008776331) (lf 9371756733043346669614) (lf 102815008776331) (lf 102815008776331)) (node (lf 67624059232299) (lf 141300398063636) (lf 67624059232299) (lf 67624059232299)) (node (lf 120960776315076) (lf 6051225687487578062860) (lf 120960776315076) (lf 120960776315076)) (node (lf 3449251) (lf 891797396399898650) (lf 3449251) (lf 3449251))) (node (node (lf 29689901285415) (lf 9372026953419035902006) (lf 29689901285415) (lf 29689901285415)) (node (lf 2105533) (lf 891803990382395425) (lf 2105533) (lf 2105533)) (node (lf 16980353237) (lf 78073110364174) (lf 16980353237) (lf 16980353237)) (node (lf 3457393) (lf 1044925281691566116) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 9463472261) (lf 9371648630159615164432) (lf 1062940778772971558) (lf 9463472261)) (node (lf 89464347826477860678565896) (lf 9298122885732774887482) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 112163609419908) (lf 1157552658992398378) (lf 112163609419908) (lf 112163609419908)) (node (lf 14967038111) (lf 747675608972312590) (lf 14967038111) (lf 14967038111))) (node (node (lf 95117487743115) (lf 9298239962830412316700) (lf 909835981883523142) (lf 95117487743115)) (node (lf 8707709976289488486564) (lf 9372081009808703979598) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 7231763262812585050120) (lf 1679437) (lf 1679437)) (node (lf 69276749652014) (lf 1044925280483049492) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 679957) (lf 9150548923247225389096) (lf 679957) (lf 679957)) (node (lf 12483739828) (lf 1157532865769537548) (lf 12483739828) (lf 12483739828)) (node (lf 122609439662223) (lf 891787498513547272) (lf 122609439662223) (lf 122609439662223)) (node (lf 69827243499579) (lf 129750560243732) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 990895282853224602) (lf 8855364992568851546158) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8389107757) (lf 1157532866709061658) (lf 8389107757) (lf 8389107757)) (node (lf 8120901705) (lf 7305676342096147333132) (lf 8120901705) (lf 8120901705)) (node (lf 3490077) (lf 84670583570458) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 9371864802941729341456) (lf 891806192492920874) (lf 13356032135)) (node (lf 6789194545579406164104) (lf 8855365006862502707272) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 117661570228358) (lf 141300532396102) (lf 117661570228358) (lf 117661570228358)) (node (lf 1810641) (lf 882783600075374606) (lf 1810641) (lf 1810641))) (node (node (lf 7526974222789667537028) (lf 9298077834343338311710) (lf 1071965571153510470) (lf 7526974222789667537028)) (node (lf 61026049777679) (lf 9150666044325327929434) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323595) (lf 74772293779464) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856913489) (lf 91267652698132) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14429905055) (lf 9297978762848117375020) (lf 14429905055) (lf 14429905055)) (node (lf 12416639143) (lf 1157516373229092878) (lf 12416639143) (lf 12416639143)) (node (lf 7583965257) (lf 1062924286769856520) (lf 7583965257) (lf 7583965257)) (node (lf 139104127525053) (lf 738675009471676442) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 122606218076303) (lf 9298276001523035996206) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228309039) (lf 141297579884570) (lf 4228309039) (lf 4228309039)) (node (lf 67626206978075) (lf 8781541968785162420236) (lf 67626206978075) (lf 67626206978075)) (node (lf 3391803) (lf 7305793448880598712356) (lf 3391803) (lf 3391803)))) (node (node (node (lf 110511187370117) (lf 8043618169236979400728) (lf 1062942978735964202) (lf 110511187370117)) (node (lf 837765199746654346) (lf 9298239987019668127816) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 119310502125765) (lf 141303216980050) (lf 119310502125765) (lf 119310502125765)) (node (lf 61579698176040) (lf 1044913185855520782) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 96217938927759) (lf 8043564134837543878696) (lf 129750291808338) (lf 96217938927759)) (node (lf 131403384938639) (lf 141302814277665) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707800064226900869260) (lf 8781343808202534502408) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9445818464106941382832) (lf 1071964470836232212) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 2080612379) (lf 9298086849239174463532) (lf 2080612379) (lf 2080612379)) (node (lf 8120639513) (lf 141296774594574) (lf 8120639513) (lf 8120639513)) (node (lf 49483795300435) (lf 747674506507747340) (lf 49483795300435) (lf 49483795300435)) (node (lf 140754602934462) (lf 765696606833295386) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 2953117733) (lf 8855337975369133785142) (lf 2953117733) (lf 2953117733)) (node (lf 516153) (lf 90168611192868) (lf 516153) (lf 516153)) (node (lf 6241869853) (lf 1071933685316304908) (lf 6241869853) (lf 6241869853)) (node (lf 3539279) (lf 8560199067492894195748) (lf 3539279) (lf 3539279)))) (node (node (node (lf 10403045515) (lf 9371720694350722990108) (lf 909834885056249924) (lf 10403045515)) (node (lf 97318390292645) (lf 9298276018015710412876) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262142083443753096) (lf 17247944820) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68177036410924) (lf 882790193923571732) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 44531361898509) (lf 7527172394363048755240) (lf 44531361898509) (lf 44531361898509)) (node (lf 7583703081) (lf 74772293885960) (lf 7583703081) (lf 7583703081)) (node (lf 61028197523471) (lf 747672312853348360) (lf 61028197523471) (lf 61028197523471)) (node (lf 65978684325942) (lf 111058459639828) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 837756402579759242) (lf 7379535394676855488558) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 67623924883483) (lf 10805198868) (lf 67623924883483) (lf 67623924883483)) (node (lf 120960776315076) (lf 7305604284502109274124) (lf 120960776315076) (lf 120960776315076)) (node (lf 3383707) (lf 1044919782925287450) (lf 3383707) (lf 3383707))) (node (node (lf 100617059377319) (lf 8855337977568157040698) (lf 100617059377319) (lf 100617059377319)) (node (lf 1450145) (lf 91270270304294) (lf 1450145) (lf 1450145)) (node (lf 16980353181) (lf 7231817309306648477710) (lf 16980353181) (lf 16980353181)) (node (lf 3408249) (lf 90168141709348) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 13221601413) (lf 7527046280379342618640) (lf 91267653058598) (lf 13221601413)) (node (lf 128104447402149) (lf 9298140900131284402234) (lf 128104447402149) (lf 128104447402149)) (node (lf 47834058006599) (lf 141298653642794) (lf 47834058006599) (lf 47834058006599)) (node (lf 778333) (lf 765690007481827342) (lf 778333) (lf 778333))) (node (node (lf 112711552835723) (lf 6862963501421172195358) (lf 1062958370959016006) (lf 112711552835723)) (node (lf 8707709976289488437388) (lf 9298239993616737894484) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551710789) (lf 8559928836122088685576) (lf 59928551710789) (lf 59928551710789)) (node (lf 140203907735727) (lf 90167872618516) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5704458261) (lf 9371927866530652176424) (lf 5704458261) (lf 5704458261)) (node (lf 64325524299813) (lf 141296640081932) (lf 64325524299813) (lf 64325524299813)) (node (lf 8191291231262545068174) (lf 909801897023062024) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69277487677498) (lf 7919796244) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 34636696870927) (lf 9150539919346505515054) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685107357) (lf 1157536165243994138) (lf 12685107357) (lf 12685107357)) (node (lf 14564384981) (lf 7305793435686459179020) (lf 14564384981) (lf 14564384981)) (node (lf 3522847) (lf 7305658340891777351716) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40134926016521) (lf 9371927853336512643088) (lf 8560199070791429079082) (lf 40134926016521)) (node (lf 8560118009301034123400) (lf 9150539933640156676168) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259987013) (lf 141300532674630) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105561) (lf 891790797048430606) (lf 2105561) (lf 2105561))) (node (node (lf 7527046286980976582788) (lf 8043744273325080887326) (lf 1071967769371230282) (lf 7527046286980976582788)) (node (lf 131403519221931) (lf 9372063002007264231514) (lf 131403519221931) (lf 131403519221931)) (node (lf 112713566560397) (lf 74774575480840) (lf 112713566560397) (lf 112713566560397)) (node (lf 111225898279995991730552880) (lf 93463991631892) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 117659959230598) (lf 9297996777246626889772) (lf 117659959230598) (lf 117659959230598)) (node (lf 1564855) (lf 882783600947789838) (lf 1564855) (lf 1564855)) (node (lf 14027448521) (lf 6051171644292049518604) (lf 14027448521) (lf 14027448521)) (node (lf 2089087) (lf 7453232287984164061210) (lf 2089087) (lf 2089087))) (node (node (lf 1318945) (lf 7527172400960118521908) (lf 1318945) (lf 1318945)) (node (lf 8523341871) (lf 141297579900954) (lf 8523341871) (lf 8523341871)) (node (lf 50033349713947) (lf 8707773006888699510796) (lf 50033349713947) (lf 50033349713947)) (node (lf 3473729) (lf 8707745998485074772004) (lf 3473729) (lf 3473729)))) (node (node (node (lf 110512261177481) (lf 9371873814539030609944) (lf 7453376426261984362564) (lf 110512261177481)) (node (lf 102266259726474) (lf 9372081006510169096264) (lf 102266259726474) (lf 102266259726474)) (node (lf 128107668906183) (lf 1157554862176436328) (lf 128107668906183) (lf 128107668906183)) (node (lf 136355549880488) (lf 78073245089806) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 113811198697611) (lf 9371729708147047514152) (lf 130850071887954) (lf 113811198697611)) (node (lf 8781442908838841073806) (lf 17247944737) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1695823) (lf 6125057697579801018376) (lf 1695823) (lf 1695823)) (node (lf 66528305913909) (lf 909835981346619412) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 6107144219) (lf 8855419034664868462636) (lf 6107144219) (lf 6107144219)) (node (lf 16711622839) (lf 84671052595220) (lf 16711622839) (lf 16711622839)) (node (lf 64327135158341) (lf 909804095509004300) (lf 64327135158341) (lf 64327135158341)) (node (lf 1056893) (lf 7453367395972985421850) (lf 1056893) (lf 1056893))) (node (node (lf 95119098552453) (lf 9371864823832450269238) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564861) (lf 1157555957124677668) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 765690004797292558) (lf 8389369933) (lf 8389369933)) (node (lf 3408225) (lf 909817292870205476) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13624369291) (lf 7527109337371195686940) (lf 107759924822084) (lf 13624369291)) (node (lf 95119232770189) (lf 8855401038958056620110) (lf 95119232770189) (lf 95119232770189)) (node (lf 5235114059) (lf 5682227753418909384712) (lf 5235114059) (lf 5235114059)) (node (lf 139104127393965) (lf 1044919782924828692) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 82209907429036952849072140) (lf 8855337967672552390696) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11879702673) (lf 141296371925000) (lf 11879702673) (lf 11879702673)) (node (lf 114912858300615) (lf 8560054936911655288840) (lf 114912858300615) (lf 114912858300615)) (node (lf 66528306077785) (lf 129749620506644) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 981886983952621706) (lf 9297996778346138517550) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 103916399583387) (lf 141303082745876) (lf 103916399583387) (lf 103916399583387)) (node (lf 65426781003847) (lf 693631316348059660) (lf 65426781003847) (lf 65426781003847)) (node (lf 3457297) (lf 84670314856474) (lf 3457297) (lf 3457297))) (node (node (lf 95668787273862) (lf 8043699252721969889338) (lf 95668787273862) (lf 95668787273862)) (node (lf 1613893) (lf 1071947978161569825) (lf 1613893) (lf 1613893)) (node (lf 6376054863) (lf 8707556835206096961550) (lf 6376054863) (lf 6376054863)) (node (lf 3506553) (lf 765703201621360678) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1122439) (lf 7822203192758487072784) (lf 8560172049193664806954) (lf 1122439)) (node (lf 128105521160359) (lf 9372026955618059157562) (lf 128105521160359) (lf 128105521160359)) (node (lf 5772001351) (lf 141300398178372) (lf 5772001351) (lf 5772001351)) (node (lf 729169) (lf 765690009897746446) (lf 729169) (lf 729169))) (node (node (lf 95118293082253) (lf 8043591150937750011934) (lf 108859839103046) (lf 95118293082253)) (node (lf 61026184060971) (lf 9298140915524447191126) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928551710733) (lf 639585922064695304) (lf 59928551710733) (lf 59928551710733)) (node (lf 139654084812974) (lf 891803990382395412) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 29139004497941) (lf 9372062974519473537064) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593222676) (lf 141296640360460) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8781650092016033906830) (lf 1062924286098554888) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727732084797) (lf 6272631660065350516762) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10551960966121102983182) (lf 9371909855430677545006) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 16980091061) (lf 141297579606042) (lf 16980091061) (lf 16980091061)) (node (lf 14564368585) (lf 8707745985290935238668) (lf 14564368585) (lf 14564368585)) (node (lf 3391789) (lf 747687706016137252) (lf 3391789) (lf 3391789)))) (node (node (node (lf 92918464454791) (lf 6346382606463792283672) (lf 1062942977796227114) (lf 92918464454791)) (node (lf 31888924573739) (lf 9150548940839411433544) (lf 31888924573739) (lf 31888924573739)) (node (lf 48933166964745) (lf 1157552661139882058) (lf 48933166964745) (lf 48933166964745)) (node (lf 9445732885817342951584) (lf 891790799330131982) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 43433863553039) (lf 9371927861033094037534) (lf 8781713139655863271498) (lf 43433863553039)) (node (lf 105015105904807) (lf 9372081028500401651824) (lf 105015105904807) (lf 105015105904807)) (node (lf 130306155323589) (lf 6125012661583527231496) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192107185) (lf 93466273333268) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10330573028833030774804) (lf 7600977387255553949740) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 3825655849) (lf 78070828769294) (lf 3825655849) (lf 3825655849)) (node (lf 16174948557) (lf 7453124193896525578252) (lf 16174948557) (lf 16174948557)) (node (lf 69827243663455) (lf 8781397861293667696666) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 270353) (lf 9298113875234985246772) (lf 270353) (lf 270353)) (node (lf 12819325087) (lf 141297579933722) (lf 12819325087) (lf 12819325087)) (node (lf 122610245001371) (lf 1062926485121810444) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424585) (lf 7453376408669798318116) (lf 3424585) (lf 3424585)))) (node (node (node (lf 7379454313395251101828) (lf 9372026936926361485336) (lf 8781541999571487998020) (lf 7379454313395251101828)) (node (lf 33538124898341) (lf 9371900864724097204300) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912455598217) (lf 141302814425192) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 8781713106670514438158) (lf 1941613) (lf 1941613))) (node (node (lf 7600770206283894702214) (lf 9150404808059149271080) (lf 1062977063327989864) (lf 7600770206283894702214)) (node (lf 3288719405) (lf 141296371138568) (lf 3288719405) (lf 3288719405)) (node (lf 52232104534087) (lf 7453223270889304653832) (lf 52232104534087) (lf 52232104534087)) (node (lf 65978550091828) (lf 1071965570347876372) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 50031738740763) (lf 9298276000423524368428) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416524441) (lf 93461307203604) (lf 12416524441) (lf 12416524441)) (node (lf 64327135043605) (lf 1071933684510261260) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105597) (lf 7453376403172240179226) (lf 2105597) (lf 2105597))) (node (node (lf 98967322140804) (lf 9371900852629469298742) (lf 98967322140804) (lf 98967322140804)) (node (lf 2105535) (lf 141298251022372) (lf 2105535) (lf 2105535)) (node (lf 14832853197) (lf 78070828662798) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 90167738777636) (lf 3514795) (lf 3514795)))) (node (node (node (lf 24740957921293) (lf 9150485866255372320796) (lf 1044942873877610564) (lf 24740957921293)) (node (lf 97318390243469) (lf 8855419053356566134862) (lf 97318390243469) (lf 97318390243469)) (node (lf 113813212455051) (lf 630578720125583368) (lf 113813212455051) (lf 113813212455051)) (node (lf 138554371571884) (lf 84670314397716) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 97316511015053) (lf 9371864816135868874792) (lf 97316511015053) (lf 97316511015053)) (node (lf 16174686381) (lf 1157509776025010188) (lf 16174686381) (lf 16174686381)) (node (lf 114912858267791) (lf 765686711631298568) (lf 114912858267791) (lf 114912858267791)) (node (lf 113643749955257345633878072) (lf 8187953172) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 51129237069837) (lf 9150485876150976970798) (lf 51129237069837) (lf 51129237069837)) (node (lf 12550758555) (lf 17247944724) (lf 12550758555) (lf 12550758555)) (node (lf 14967038151) (lf 738667310205927436) (lf 14967038151) (lf 14967038151)) (node (lf 3408153) (lf 1044919783864991770) (lf 3408153) (lf 3408153))) (node (node (lf 22542605918217) (lf 7896134307331279798330) (lf 22542605918217) (lf 22542605918217)) (node (lf 5637734469) (lf 141298385207334) (lf 5637734469) (lf 5637734469)) (node (lf 6375989279) (lf 6125057700878335901710) (lf 6375989279) (lf 6375989279)) (node (lf 3441021) (lf 8781532975879558823974) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 1138821) (lf 3383707) (lf 909818389697478694) (lf 1138821)) (node (lf 57728185999397) (lf 9371900854828492554298) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111747289221) (lf 93463991631905) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967070879) (lf 738668411999256590) (lf 14967070879) (lf 14967070879))) (node (node (lf 41783321034765) (lf 9150566931048665137180) (lf 107760059318340) (lf 41783321034765)) (node (lf 130303739076749) (lf 9298239990318203011150) (lf 130303739076749) (lf 130303739076749)) (node (lf 113263389532298) (lf 5682236760618164142088) (lf 113263389532298) (lf 113263389532298)) (node (lf 62129856700463) (lf 891802890870751252) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7674638256168252850312) (lf 9371900844932887904296) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1499317) (lf 882782497342234636) (lf 1499317) (lf 1499317)) (node (lf 122609439694991) (lf 8781532959386884407304) (lf 122609439694991) (lf 122609439694991)) (node (lf 69827377979483) (lf 1071986461069115412) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 121506572230797) (lf 7822347324439237607470) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094074925) (lf 1157516374034399258) (lf 4094074925) (lf 4094074925)) (node (lf 5973401625) (lf 747674509460684812) (lf 5973401625) (lf 5973401625)) (node (lf 3375389) (lf 1071941381629263898) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355835527) (lf 9371783738148436525072) (lf 891806190211219498) (lf 13355835527)) (node (lf 128105521160357) (lf 9150503904843137646664) (lf 128105521160357) (lf 128105521160357)) (node (lf 963883583378350214) (lf 141300398473284) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 2105567) (lf 8560172033800502018062) (lf 2105567) (lf 2105567))) (node (node (lf 112711552835717) (lf 9371783745845017919518) (lf 1062958371898753094) (lf 112711552835717)) (node (lf 34637770743823) (lf 9298276023513268551766) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827939109294114947084) (lf 882780298318872584) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856946281) (lf 1071947978161569812) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429708441) (lf 9297942734051098345516) (lf 14429708441) (lf 14429708441)) (node (lf 65424767508519) (lf 141296773791758) (lf 65424767508519) (lf 65424767508519)) (node (lf 5436448841) (lf 1044909888126124040) (lf 5436448841) (lf 5436448841)) (node (lf 114852675792889672658419772) (lf 8560027925209495666714) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12819095707) (lf 9150666020136072118318) (lf 12819095707) (lf 12819095707)) (node (lf 4228341807) (lf 1071945232335880218) (lf 4228341807) (lf 4228341807)) (node (lf 16711884953) (lf 7453376395475658784780) (lf 16711884953) (lf 16711884953)) (node (lf 3424565) (lf 8781415881189735350308) (lf 3424565) (lf 3424565)))) (node (node (node (lf 92918464454789) (lf 7822194189957278826520) (lf 8781695107665167712298) (lf 92918464454789)) (node (lf 96218878664843) (lf 9298140907827865796680) (lf 96218878664843) (lf 96218878664843)) (node (lf 99135754527527676485877768) (lf 141300801159242) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 8707773007988211138574) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113809185431691) (lf 7379481348182792060968) (lf 127551536955474) (lf 113809185431691)) (node (lf 131403384971407) (lf 141298653020193) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306960629901) (lf 693629114908885000) (lf 130306960629901) (lf 130306960629901)) (node (lf 9445818464107210014928) (lf 107757643005972) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 119309428007049) (lf 9371864818334892130348) (lf 119309428007049) (lf 119309428007049)) (node (lf 8120639541) (lf 1157554856136638478) (lf 8120639541) (lf 8120639541)) (node (lf 5839167571) (lf 639588121087950860) (lf 5839167571) (lf 5839167571)) (node (lf 140203773386943) (lf 765696604551594010) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1351717) (lf 9372080995515052818484) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 909817293339967524) (lf 12819226783) (lf 12819226783)) (node (lf 120960977551514) (lf 1044912087149379596) (lf 120960977551514) (lf 120960977551514)) (node (lf 3457357) (lf 891802894092255268) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10403029131) (lf 9371657643955939688476) (lf 8781560013969997512772) (lf 10403029131)) (node (lf 59926403915789) (lf 9150666036628746534988) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443769540) (lf 141303217029230) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68177238007884) (lf 738675003700232212) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 1187857) (lf 9150422822457658785832) (lf 1187857) (lf 1187857)) (node (lf 3288702993) (lf 1157532865501102088) (lf 3288702993) (lf 3288702993)) (node (lf 61028197556239) (lf 7305658325498614562824) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826975031351) (lf 1044946171204288532) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 120407194820747) (lf 7896026214343152943150) (lf 120407194820747) (lf 120407194820747)) (node (lf 34638576050203) (lf 141300532297748) (lf 34638576050203) (lf 34638576050203)) (node (lf 14765719765) (lf 6125012663782550487052) (lf 14765719765) (lf 14765719765)) (node (lf 3482023) (lf 891797396534116378) (lf 3482023) (lf 3482023))) (node (node (lf 3087335463) (lf 9372062982216054931510) (lf 3087335463) (lf 3087335463)) (node (lf 1515697) (lf 891803994342080550) (lf 1515697) (lf 1515697)) (node (lf 14832803997) (lf 78073244581902) (lf 14832803997) (lf 14832803997)) (node (lf 3482023) (lf 1062939679932645412) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 11074084997) (lf 8043492064049366286352) (lf 1071947978161930278) (lf 11074084997)) (node (lf 97318121824421) (lf 9371909862027747311674) (lf 97318121824421) (lf 97318121824421)) (node (lf 116561655931012) (lf 1157554858015686698) (lf 116561655931012) (lf 116561655931012)) (node (lf 17114587343) (lf 7231889366900686536718) (lf 17114587343) (lf 17114587343))) (node (node (lf 112709673787531) (lf 9372026939125384740892) (lf 8560199086184591867974) (lf 112709673787531)) (node (lf 8707655931444491223180) (lf 8855419056655101018196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921925) (lf 7305550239107557474312) (lf 44535388921925) (lf 44535388921925)) (node (lf 61580100878382) (lf 1062939679260966932) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 679963) (lf 8855419032465845207080) (lf 679963) (lf 679963)) (node (lf 1482805) (lf 1157533965281181708) (lf 1482805) (lf 1482805)) (node (lf 131405532684431) (lf 8781541966586139164680) (lf 131405532684431) (lf 131405532684431)) (node (lf 69277555056730) (lf 130849669234708) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 8117414157133615939724) (lf 9150512897748741242926) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8389107741) (lf 891801247240732698) (lf 8389107741) (lf 8389107741)) (node (lf 5973286937) (lf 7453250294686092181516) (lf 5973286937) (lf 5973286937)) (node (lf 3359007) (lf 84670583586842) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 9371873810140984098832) (lf 891806192627138602) (lf 1122313)) (node (lf 8560118009301034123428) (lf 9150512912042392404040) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646665) (lf 1157552660871446598) (lf 1646665) (lf 1646665)) (node (lf 2105565) (lf 882783600209592334) (lf 2105565) (lf 2105565))) (node (node (lf 7527046280383705464964) (lf 9371864810638310735902) (lf 108859839381574) (lf 7527046280383705464964)) (node (lf 91277957943850287122137102) (lf 9298239996915272777818) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912724082829) (lf 1044909887320129544) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856913457) (lf 882798990016725012) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100066162573446) (lf 9371765739143089799212) (lf 100066162573446) (lf 100066162573446)) (node (lf 1515703) (lf 1157518572252381198) (lf 1515703) (lf 1515703)) (node (lf 5436416017) (lf 1062924287038291976) (lf 5436416017) (lf 5436416017)) (node (lf 140754468831420) (lf 6272640667264605274138) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 12819095695) (lf 9372062977818008420398) (lf 12819095695) (lf 12819095695)) (node (lf 4228309023) (lf 84670314455066) (lf 4228309023) (lf 4228309023)) (node (lf 67626341195851) (lf 891789699952721932) (lf 67626341195851) (lf 67626341195851)) (node (lf 3375425) (lf 7453367401470543560740) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110512261111941) (lf 9297996766251510611992) (lf 1071950177722286122) (lf 110512261111941)) (node (lf 102266259734699) (lf 9372026963314640552008) (lf 102266259734699) (lf 102266259734699)) (node (lf 128106595147973) (lf 17247928402) (lf 128106595147973) (lf 128106595147973)) (node (lf 65977744687144) (lf 1062927584633438222) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 113811198713999) (lf 8855220874082240544808) (lf 129750560243794) (lf 113811198713999)) (node (lf 131404458745999) (lf 141303082745889) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898132620) (lf 693629117190586376) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9445818463007429755056) (lf 107759924707348) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 32437673631771) (lf 9371873825534146887724) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416639157) (lf 141296774627342) (lf 12416639157) (lf 12416639157)) (node (lf 1744981) (lf 765688905285664780) (lf 1744981) (lf 1744981)) (node (lf 1153061708313116862) (lf 765696606967513114) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 3489988645) (lf 9150485880549023481910) (lf 3489988645) (lf 3489988645)) (node (lf 516145) (lf 141298250694692) (lf 516145) (lf 516145)) (node (lf 6241820749) (lf 693632409685622798) (lf 6241820749) (lf 6241820749)) (node (lf 3391829) (lf 8707773020082839044132) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11476787339) (lf 8855220867485170778140) (lf 1044942872669470788) (lf 11476787339)) (node (lf 97318390292621) (lf 9372062994310682837068) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 17247977588) (lf 1663051) (lf 1663051)) (node (lf 139104396091597) (lf 891797393312530452) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 26939175854089) (lf 7600959370658021179432) (lf 26939175854089) (lf 26939175854089)) (node (lf 7583703057) (lf 1157552656710696968) (lf 7583703057) (lf 7583703057)) (node (lf 61029271330831) (lf 7305676339897124077576) (lf 61029271330831) (lf 61029271330831)) (node (lf 69277219209270) (lf 111058593857556) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 981871590655615114) (lf 7600896323561772761134) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 11585104751533025091610) (lf 8657715220) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1761367) (lf 693631313932140556) (lf 1761367) (lf 1761367)) (node (lf 3375377) (lf 1062934181703204890) (lf 3375377) (lf 3375377))) (node (node (lf 96218610196615) (lf 9150485882748046737466) (lf 96218610196615) (lf 96218610196615)) (node (lf 2105521) (lf 141298384912422) (lf 2105521) (lf 2105521)) (node (lf 6376087639) (lf 7305604285601620901902) (lf 6376087639) (lf 6376087639)) (node (lf 3424633) (lf 90168141725732) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 13221798021) (lf 9297933711458680799248) (lf 7305793452179133595690) (lf 13221798021)) (node (lf 97318121824393) (lf 9371927876426256826426) (lf 97318121824393) (lf 97318121824393)) (node (lf 47284235075655) (lf 141298653675562) (lf 47284235075655) (lf 47284235075655)) (node (lf 778329) (lf 8560054940210190172174) (lf 778329) (lf 778329))) (node (node (lf 86321394720901) (lf 7527046288075924013086) (lf 1071965570347974726) (lf 86321394720901)) (node (lf 1433647) (lf 9372026969911710318676) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 8781289765007005958152) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507191861423) (lf 90168141053972) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 3557007381) (lf 9298239969427482083368) (lf 3557007381) (lf 3557007381)) (node (lf 64325524299797) (lf 1157552656979132428) (lf 64325524299797) (lf 64325524299797)) (node (lf 8781587041621250719886) (lf 8707773004689676255240) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2072701) (lf 8188231700) (lf 2072701) (lf 2072701))) (node (node (lf 52228882915343) (lf 9298113871936450363438) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091067) (lf 84667898535962) (lf 16980091067) (lf 16980091067)) (node (lf 14564384969) (lf 7453367388276404027404) (lf 14564384969) (lf 14564384969)) (node (lf 3506473) (lf 7453232293481722200100) (lf 3506473) (lf 3506473)))) (node (node (node (lf 40134926082057) (lf 9372026932528314974224) (lf 8781559999676346351658) (lf 40134926082057)) (node (lf 8560118009301034107016) (lf 9298113886230101524552) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 40136939708425) (lf 141300532691014) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777825) (lf 8560181040999756775438) (lf 1777825) (lf 1777825))) (node (node (lf 1171471) (lf 8855419026968287068190) (lf 111058459705418) (lf 1171471)) (node (lf 97318524477583) (lf 9372081016405773746266) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960629963) (lf 74774709698568) (lf 130306960629963) (lf 130306960629963)) (node (lf 111225898279994892218925104) (lf 1044928579017981972) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 117659959279750) (lf 9371783753541599313964) (lf 117659959279750) (lf 117659959279750)) (node (lf 1499303) (lf 1157532865903755278) (lf 1499303) (lf 1499303)) (node (lf 16174948559) (lf 6272532573176966791180) (lf 16174948559) (lf 16174948559)) (node (lf 69827243729007) (lf 747682206042079258) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 270367) (lf 9371864822732938641460) (lf 270367) (lf 270367)) (node (lf 8523341855) (lf 84670582890522) (lf 8523341855) (lf 8523341855)) (node (lf 67626072694811) (lf 8781559983183671934988) (lf 67626072694811) (lf 67626072694811)) (node (lf 3506497) (lf 882795694703280164) (lf 3506497) (lf 3506497)))) (node (node (node (lf 110512261243017) (lf 9371900836136794882072) (lf 891820483862380612) (lf 110512261243017)) (node (lf 1417261) (lf 8855365009061525962828) (lf 1417261) (lf 1417261)) (node (lf 119310502125705) (lf 1157555961688080488) (lf 119310502125705) (lf 119310502125705)) (node (lf 131957033337000) (lf 78073513525262) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 113811198697607) (lf 9371756729744811786280) (lf 7919796306) (lf 113811198697607)) (node (lf 8781505959783715651726) (lf 10805583994) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535523139655) (lf 6272631650169745866760) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727329169461) (lf 108857154650132) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50031738724379) (lf 9298140892434703007788) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416622761) (lf 91262015512596) (lf 12416622761) (lf 12416622761)) (node (lf 46734814781461) (lf 76971317035020) (lf 46734814781461) (lf 46734814781461)) (node (lf 1056889) (lf 882790194863439898) (lf 1056889) (lf 1056889))) (node (node (lf 99517145063557) (lf 7896134305132256542774) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564857) (lf 141298250973220) (lf 1564857) (lf 1564857)) (node (lf 6241755165) (lf 882783596853755918) (lf 6241755165) (lf 6241755165)) (node (lf 3440993) (lf 1044925280483426340) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13624500363) (lf 8043618171436002656284) (lf 107760059039812) (lf 13624500363)) (node (lf 130303739125925) (lf 9150548944137946316878) (lf 130303739125925) (lf 130303739125925)) (node (lf 6040420427) (lf 6124949611188743929864) (lf 6040420427) (lf 6040420427)) (node (lf 138554573168844) (lf 1062934181702746132) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 82209907429036952849072136) (lf 9298059825442386935848) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16174686383) (lf 141296371974152) (lf 16174686383) (lf 16174686383)) (node (lf 131405666967755) (lf 8781415865796572561416) (lf 131405666967755) (lf 131405666967755)) (node (lf 66528306077753) (lf 130849266352148) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1286173) (lf 9371783754641110941742) (lf 1286173) (lf 1286173)) (node (lf 12819325099) (lf 141303216979988) (lf 12819325099) (lf 12819325099)) (node (lf 65427317907527) (lf 7231862344203410636812) (lf 65427317907527) (lf 65427317907527)) (node (lf 3490065) (lf 84670583291930) (lf 3490065) (lf 3490065))) (node (node (lf 100066833784966) (lf 8855355991966666555450) (lf 100066833784966) (lf 100066833784966)) (node (lf 46734412161093) (lf 1071947979437228070) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604055) (lf 8781343811501069385742) (lf 8523604055) (lf 8523604055)) (node (lf 3539321) (lf 7305793449980110340134) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 11208302727) (lf 9371765723749927010320) (lf 8781532978078582079530) (lf 11208302727)) (node (lf 128104447402121) (lf 9298276008120105762874) (lf 128104447402121) (lf 128104447402121)) (node (lf 118211393167559) (lf 1157552660737228868) (lf 118211393167559) (lf 118211393167559)) (node (lf 106390194915959185433296928) (lf 765690010166181902) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 112710479126669) (lf 8043600158137004769310) (lf 8781695123058330501190) (lf 112710479126669)) (node (lf 26941189316623) (lf 9371927891819419615318) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162573) (lf 693629111150739464) (lf 59928820162573) (lf 59928820162573)) (node (lf 131957436039342) (lf 909818389160312852) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 46731190542357) (lf 9372080988917983051816) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622757) (lf 141296640376844) (lf 12416622757) (lf 12416622757)) (node (lf 5436465229) (lf 1071931485487513608) (lf 5436465229) (lf 5436465229)) (node (lf 68727732019293) (lf 7231862351899992031258) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10551960982613844549658) (lf 8855419035764380090414) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 12684992669) (lf 1044923634571608090) (lf 12684992669) (lf 12684992669)) (node (lf 16711885013) (lf 8781532961585907662860) (lf 16711885013) (lf 16711885013)) (node (lf 3457325) (lf 747687706284572708) (lf 3457325) (lf 3457325)))) (node (node (node (lf 110510650499207) (lf 8043483061248158040088) (lf 1071950177185185834) (lf 110510650499207)) (node (lf 3087368235) (lf 9298122893429356281928) (lf 3087368235) (lf 3087368235)) (node (lf 57729259986953) (lf 1157554860163170378) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 891790799464349710) (lf 1908841) (lf 1908841))) (node (node (lf 25290780835855) (lf 9298239963929923944478) (lf 1062977062656868434) (lf 25290780835855)) (node (lf 96218744414351) (lf 9372081032898448162936) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323533) (lf 6272586614173472079880) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192074449) (lf 93466407550996) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10330573028833030774792) (lf 8043699245025388494892) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 3825655833) (lf 88520216166414) (lf 3825655833) (lf 3825655833)) (node (lf 14027432081) (lf 639588118403596300) (lf 14027432081) (lf 14027432081)) (node (lf 69827243663423) (lf 747682208457998362) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1319071) (lf 9371900851529957670964) (lf 1319071) (lf 1319071)) (node (lf 17114325179) (lf 1157518573728776228) (lf 17114325179) (lf 17114325179)) (node (lf 122060556427466) (lf 1071933684510769164) (lf 122060556427466) (lf 122060556427466)) (node (lf 3457353) (lf 891802891676336164) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7379454317793297612932) (lf 9372080980121890029592) (lf 891820486144081988) (lf 7379454317793297612932)) (node (lf 24741897609229) (lf 9298122895628379537484) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906181) (lf 1157555961956515948) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930637) (lf 1071934784425279502) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7600842263877932630150) (lf 9371765736944066543656) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3288719401) (lf 725164211529007112) (lf 3288719401) (lf 3288719401)) (node (lf 61028197556295) (lf 738665111182671880) (lf 61028197556295) (lf 61028197556295)) (node (lf 68177573347380) (lf 108859436351508) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 6107389979) (lf 9372080991117006307372) (lf 6107389979) (lf 6107389979)) (node (lf 16711622825) (lf 93469293232148) (lf 16711622825) (lf 16711622825)) (node (lf 102762974726248130400632852) (lf 76973598736396) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105593) (lf 891797394118197274) (lf 2105593) (lf 2105593))) (node (node (lf 98967590576260) (lf 9371909859828724056118) (lf 98967590576260) (lf 98967590576260)) (node (lf 1548473) (lf 765703206922960934) (lf 1548473) (lf 1548473)) (node (lf 16980353243) (lf 1044913185855012878) (lf 16980353243) (lf 16980353243)) (node (lf 3539297) (lf 90167872995364) (lf 3539297) (lf 3539297)))) (node (node (node (lf 42333143965709) (lf 8043699236229295472668) (lf 1062957271984472132) (lf 42333143965709)) (node (lf 130304007577765) (lf 9150566958536455831630) (lf 130304007577765) (lf 130304007577765)) (node (lf 120410282221707) (lf 8781280757807751200776) (lf 120410282221707) (lf 120410282221707)) (node (lf 1135039063399170220) (lf 84670582833172) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 114910844559503) (lf 7896134297435675148328) (lf 114910844559503) (lf 114910844559503)) (node (lf 11879653521) (lf 738678858970333196) (lf 11879653521) (lf 11879653521)) (node (lf 122609439695047) (lf 7305793433487435923464) (lf 122609439695047) (lf 122609439695047)) (node (lf 136904835801273) (lf 1071984262045827092) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85837127663781805736280084) (lf 9371846805035894243374) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 855787295844155546) (lf 17247977492) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122060287959238) (lf 738667312487628812) (lf 122060287959238) (lf 122060287959238)) (node (lf 3424537) (lf 1044919784133427226) (lf 3424537) (lf 3424537))) (node (node (lf 57727112241189) (lf 8043708259921224646714) (lf 57727112241189) (lf 57727112241189)) (node (lf 5637767237) (lf 141298385240102) (lf 5637767237) (lf 5637767237)) (node (lf 8523603999) (lf 6272631653468280750094) (lf 8523603999) (lf 8523603999)) (node (lf 3473789) (lf 882796794214907942) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 1138823) (lf 3506559) (lf 909818392381833254) (lf 1138823)) (node (lf 57727112224777) (lf 8043744288718243676218) (lf 57727112224777) (lf 57727112224777)) (node (lf 116561924391109) (lf 93469293559850) (lf 116561924391109) (lf 116561924391109)) (node (lf 14967038159) (lf 738668412401909774) (lf 14967038159) (lf 14967038159))) (node (node (lf 41784394776589) (lf 9298140883638609985564) (lf 107760327753796) (lf 41784394776589)) (node (lf 130304812884109) (lf 9372026966613175435342) (lf 130304812884109) (lf 130304812884109)) (node (lf 119860459298954) (lf 6051171642093026263048) (lf 119860459298954) (lf 119860459298954)) (node (lf 69826438094895) (lf 909817289648668692) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7674638256168252833928) (lf 8043744278822639026216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1532085) (lf 882794047046451212) (lf 1532085) (lf 1532085)) (node (lf 131405532717199) (lf 882780301943144456) (lf 131405532717199) (lf 131405532717199)) (node (lf 69827377979451) (lf 129750157590548) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 121508719730843) (lf 7896134300734210031662) (lf 121508719730843) (lf 121508719730843)) (node (lf 8389107765) (lf 765700457674129434) (lf 8389107765) (lf 8389107765)) (node (lf 5973385289) (lf 8707610877302113878028) (lf 5973385289) (lf 5973385289)) (node (lf 3391773) (lf 1071941381897699354) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1368199) (lf 7600959357463881646096) (lf 8707755008982864412714) (lf 1368199)) (node (lf 128104447385737) (lf 9298077857433082495048) (lf 128104447385737) (lf 128104447385737)) (node (lf 113263121064070) (lf 141300398506052) (lf 113263121064070) (lf 113263121064070)) (node (lf 1826977) (lf 8707745986390446866446) (lf 1826977) (lf 1826977))) (node (node (lf 112711552966797) (lf 8043681222930297585694) (lf 1071965570750857286) (lf 112711552966797)) (node (lf 61027123585067) (lf 9372062999808240975958) (lf 61027123585067) (lf 61027123585067)) (node (lf 100344827939109294114897932) (lf 891787497707831304) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856946257) (lf 91267250044948) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14429659271) (lf 9371729710346070769708) (lf 14429659271) (lf 14429659271)) (node (lf 65425170161703) (lf 725164211931660302) (lf 65425170161703) (lf 65425170161703)) (node (lf 7583965261) (lf 1044909888260341768) (lf 7583965261) (lf 7583965261)) (node (lf 114852675792889672121417788) (lf 8707601877799440515098) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14966579355) (lf 9298239972726016966702) (lf 14966579355) (lf 14966579355)) (node (lf 4228341791) (lf 1157555956453589018) (lf 4228341791) (lf 4228341791)) (node (lf 1794139) (lf 891789697536802828) (lf 1794139) (lf 1794139)) (node (lf 3359031) (lf 765702104525652004) (lf 3359031) (lf 3359031)))) (node (node (node (lf 110510650499205) (lf 7600842268271616311320) (lf 1044928579958013994) (lf 110510650499205)) (node (lf 102815948431499) (lf 9371927884122838220872) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135754527527676485861384) (lf 141302814277714) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 65978214719560) (lf 8781559984283183562766) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 96216999387271) (lf 7527055300772736909352) (lf 1071986461069115474) (lf 96216999387271)) (node (lf 105015105872015) (lf 141300398063649) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898132676) (lf 8559982879317617229832) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9445818464107210014896) (lf 1044942872669356052) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 972878685320454280) (lf 7896134299634698403884) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 3825541145) (lf 1157555955648282638) (lf 3825541145) (lf 3825541145)) (node (lf 6107603027) (lf 693631310173995020) (lf 6107603027) (lf 6107603027)) (node (lf 140754603065566) (lf 8560054946807259938842) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 29140078370853) (lf 8043618185729653817398) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 1157536165915082788) (lf 17114325167) (lf 17114325167)) (node (lf 122060489179290) (lf 1044912087283597324) (lf 122060489179290) (lf 122060489179290)) (node (lf 3490125) (lf 891802894360690724) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11476770955) (lf 6641602571436743295004) (lf 909834884653596740) (lf 11476770955)) (node (lf 90673421238059478307651596) (lf 9298239989218691383372) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7969930299079227113608) (lf 141303217045614) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68177238007852) (lf 747682203089190932) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 9346855575561) (lf 9297996775047603634216) (lf 9346855575561) (lf 9346855575561)) (node (lf 7583703085) (lf 1157533965012746248) (lf 7583703085) (lf 7583703085)) (node (lf 61029271330887) (lf 747672310437429256) (lf 61029271330887) (lf 61029271330887)) (node (lf 69277286588502) (lf 1062960569982205972) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 120409073901723) (lf 9150404811357684154414) (lf 120409073901723) (lf 120409073901723)) (node (lf 67624193450027) (lf 141300800765972) (lf 67624193450027) (lf 67624193450027)) (node (lf 14497259716) (lf 6272586616372495335436) (lf 14497259716) (lf 14497259716)) (node (lf 3514795) (lf 891797396802551834) (lf 3514795) (lf 3514795))) (node (node (lf 3624206375) (lf 9372080996614564446262) (lf 3624206375) (lf 3624206375)) (node (lf 1515681) (lf 1157533967026012198) (lf 1515681) (lf 1515681)) (node (lf 16980353229) (lf 78073513017358) (lf 16980353229) (lf 16980353229)) (node (lf 3506545) (lf 1071946879455838244) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 13221568645) (lf 6346436645261274316816) (lf 91267250405414) (lf 13221568645)) (node (lf 101716168335525) (lf 8855419042361449857082) (lf 101716168335525) (lf 101716168335525)) (node (lf 116561924366468) (lf 1157555957527330858) (lf 116561924366468) (lf 116561924366468)) (node (lf 14966972575) (lf 7305676343195658960910) (lf 14966972575) (lf 14966972575))) (node (node (lf 95118293049483) (lf 9372080982320913285148) (lf 909835984567877702) (lf 95118293049483)) (node (lf 8707709976289488486540) (lf 9298140914424935563348) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928820162635) (lf 7453124191697502322696) (lf 59928820162635) (lf 59928820162635)) (node (lf 69276682272814) (lf 1071946878649925652) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 150638596145172) (lf 9150566937645734903848) (lf 150638596145172) (lf 150638596145172)) (node (lf 64325255864357) (lf 1157536164304470028) (lf 64325255864357) (lf 64325255864357)) (node (lf 131406606491791) (lf 891787500929466376) (lf 131406606491791) (lf 131406606491791)) (node (lf 69277555056698) (lf 130849803452436) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 990895282853224588) (lf 9298086850338686091310) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12685107381) (lf 1157533966220705818) (lf 12685107381) (lf 12685107381)) (node (lf 8120901657) (lf 765688907970199564) (lf 8120901657) (lf 8120901657)) (node (lf 3408159) (lf 6272640672762163413028) (lf 3408159) (lf 3408159)))) (node (node (node (lf 22541666230281) (lf 9371900831738748370960) (lf 891806192895574058) (lf 22541666230281)) (node (lf 8560081976655523119240) (lf 9371873840927309676616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535120453701) (lf 1157554859894734918) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810593) (lf 882783600478027790) (lf 1810593) (lf 1810593))) (node (node (lf 7527046286980976582794) (lf 8043708244528061857822) (lf 1044946171204354122) (lf 7527046286980976582794)) (node (lf 97318524510375) (lf 9372026973210245202010) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793849541) (lf 1062924286098046984) (lf 121509793849541) (lf 121509793849541)) (node (lf 111225898279995991999184944) (lf 891806189405683732) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 117658348617862) (lf 7527109346167288709164) (lf 117658348617862) (lf 117658348617862)) (node (lf 12416639143) (lf 882783596853862414) (lf 12416639143) (lf 12416639143)) (node (lf 7583965201) (lf 1071931486293049352) (lf 7583965201) (lf 7583965201)) (node (lf 140754468700348) (lf 7231871359099246788634) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 14966579343) (lf 9372080992216517935150) (lf 14966579343) (lf 14966579343)) (node (lf 8523341879) (lf 88521021767706) (lf 8523341879) (lf 8523341879)) (node (lf 67626341195803) (lf 891789700221157388) (lf 67626341195803) (lf 67626341195803)) (node (lf 3408193) (lf 882795692421578788) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92919001391241) (lf 9371783742546483036184) (lf 93466408157226) (lf 92919001391241)) (node (lf 95669055742090) (lf 9298276015816687157320) (lf 95669055742090) (lf 95669055742090)) (node (lf 110514274869385) (lf 17247944786) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789159081) (lf 1071934784022396942) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 96217938911371) (lf 9150368779262130241576) (lf 130849669234770) (lf 96217938911371)) (node (lf 7010555477762724118670) (lf 141303216980001) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854107422429315212) (lf 693629117324804104) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727597867093) (lf 107760058925076) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 50029859676187) (lf 8043735273822407524396) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416639145) (lf 84664610144276) (lf 12416639145) (lf 12416639145)) (node (lf 64327403610195) (lf 882782497342128140) (lf 64327403610195) (lf 64327403610195)) (node (lf 2105473) (lf 765696607235948570) (lf 2105473) (lf 2105473))) (node (node (lf 3490021413) (lf 9371846809433940754486) (lf 3490021413) (lf 3490021413)) (node (lf 466993) (lf 1157552658589745188) (lf 466993) (lf 466993)) (node (lf 8389369941) (lf 738668406630416398) (lf 8389369941) (lf 8389369941)) (node (lf 3473751) (lf 909817292467552292) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13624270987) (lf 9371729701549977747484) (lf 1062957271447388228) (lf 13624270987)) (node (lf 130304007577771) (lf 9372081008709192351820) (lf 130304007577771) (lf 130304007577771)) (node (lf 50033081294923) (lf 17247977590) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104396091565) (lf 909811792090447892) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 82208726765350394861289480) (lf 7896107275837910876200) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 11879702701) (lf 1157554855733985288) (lf 11879702701) (lf 11879702701)) (node (lf 100949364644900102929465358) (lf 7453250292487068925960) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2039929) (lf 111058862293012) (lf 2039929) (lf 2039929))) (node (node (lf 981886983952629915) (lf 8043618181331607306286) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107371) (lf 17247649812) (lf 12685107371) (lf 12685107371)) (node (lf 65426915254355) (lf 8707556834106585333772) (lf 65426915254355) (lf 65426915254355)) (node (lf 3408145) (lf 1071941381092163610) (lf 3408145) (lf 3408145))) (node (node (lf 100617059360903) (lf 9298059835337991585850) (lf 100617059360903) (lf 100617059360903)) (node (lf 2105505) (lf 1157552658723962918) (lf 2105505) (lf 2105505)) (node (lf 8523604059) (lf 7453178238191565750286) (lf 8523604059) (lf 8523604059)) (node (lf 3449251) (lf 7231889380094826070054) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 882795696314450053) (lf 9371720687753653223440) (lf 7453367404769078444074) (lf 882795696314450053)) (node (lf 128104984289447) (lf 9150666026733141884986) (lf 128104984289447) (lf 128104984289447)) (node (lf 5235081287) (lf 1157533969039278148) (lf 5235081287) (lf 5235081287)) (node (lf 761945) (lf 8707628892800135020558) (lf 761945) (lf 761945))) (node (node (lf 95117487743109) (lf 8043555122140730982430) (lf 108859436449862) (lf 95117487743109)) (node (lf 26941189349415) (lf 9372081013107238862932) (lf 26941189349415) (lf 26941189349415)) (node (lf 59929625469003) (lf 639585921662042120) (lf 59929625469003) (lf 59929625469003)) (node (lf 140203773255855) (lf 765703198936973332) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 5704491029) (lf 9372026945722454507560) (lf 5704491029) (lf 5704491029)) (node (lf 64324987297813) (lf 1157554856002420748) (lf 64324987297813) (lf 64324987297813)) (node (lf 8781650092566125297806) (lf 909801899304763400) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727732084845) (lf 8188248084) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 52231030431771) (lf 9371900848231422787630) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685058221) (lf 88521021472794) (lf 12685058221) (lf 12685058221)) (node (lf 16711885015) (lf 882782498282045452) (lf 16711885015) (lf 16711885015)) (node (lf 3522857) (lf 747687703600218148) (lf 3522857) (lf 3522857)))) (node (node (node (lf 39585103085577) (lf 9372062961325334003728) (lf 909820591136653354) (lf 39585103085577)) (node (lf 1400875) (lf 8043744296414825070664) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 141300532723782) (lf 57729796874311) (lf 57729796874311)) (node (lf 2105553) (lf 8707754993589701623822) (lf 2105553) (lf 2105553))) (node (node (lf 25840603766799) (lf 9150566932148176764958) (lf 111058593923146) (lf 25840603766799)) (node (lf 131403519221927) (lf 9298276037806919712880) (lf 131403519221927) (lf 131403519221927)) (node (lf 121509793849485) (lf 74774978134024) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192107241) (lf 1062942977795899412) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1253401) (lf 7527172396562072010796) (lf 1253401) (lf 1253401)) (node (lf 12819292327) (lf 1157533965415399438) (lf 12819292327) (lf 12819292327)) (node (lf 14027448465) (lf 7231763265011608305676) (lf 14027448465) (lf 14027448465)) (node (lf 69827243728991) (lf 8560036932408750424090) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 270365) (lf 8855364995867386429492) (lf 270365) (lf 270365)) (node (lf 12819325111) (lf 88521021800474) (lf 12819325111) (lf 12819325111)) (node (lf 67626072629275) (lf 909804098462236684) (lf 67626072629275) (lf 67626072629275)) (node (lf 3522881) (lf 882795694837497892) (lf 3522881) (lf 3522881)))) (node (node (node (lf 6198790635083801870468) (lf 9298140881439586730008) (lf 8560181070686570725444) (lf 6198790635083801870468)) (node (lf 26941055131685) (lf 9298086866831360507980) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 141302814376040) (lf 128106595147913) (lf 128106595147913)) (node (lf 136355079848104) (lf 1044913186795225102) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 113811198828687) (lf 7379517376979811090472) (lf 8188231762) (lf 113811198828687)) (node (lf 8781505959783715618958) (lf 1157502079175065608) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523139599) (lf 7231862342004387381256) (lf 44535523139599) (lf 44535523139599)) (node (lf 68177774944340) (lf 1044943972181000212) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 3959676955) (lf 9298239971626505338924) (lf 3959676955) (lf 3959676955)) (node (lf 12416622745) (lf 91270269943828) (lf 12416622745) (lf 12416622745)) (node (lf 64327135158293) (lf 1044912086343385100) (lf 64327135158293) (lf 64327135158293)) (node (lf 1056881) (lf 8781532969282489057306) (lf 1056881) (lf 1056881))) (node (node (lf 98967590600869) (lf 9150512902146787754038) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564849) (lf 141298250989604) (lf 1564849) (lf 1564849)) (node (lf 8389369885) (lf 891790796242714638) (lf 8389369885) (lf 8389369885)) (node (lf 3473761) (lf 1062939679261343780) (lf 3473761) (lf 3473761)))) (node (node (node (lf 7453250302387237781643) (lf 9297996768450533867548) (lf 107760327475268) (lf 7453250302387237781643)) (node (lf 130304812884139) (lf 9298122896727891165262) (lf 130304812884139) (lf 130304812884139)) (node (lf 6040436811) (lf 7231754255613330292744) (lf 6040436811) (lf 6040436811)) (node (lf 138554573168812) (lf 1071941381091704852) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 82209907429036952849055752) (lf 9371846801737359360040) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11879686313) (lf 141296639574028) (lf 11879686313) (lf 11879686313)) (node (lf 114912858300559) (lf 765686711228645384) (lf 114912858300559) (lf 114912858300559)) (node (lf 113643749955258445950812216) (lf 7785299988) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 15944730714125) (lf 7600959373956556062766) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325083) (lf 7784898580) (lf 12819325083) (lf 12819325083)) (node (lf 12618104422856315822150) (lf 7305649320498383061004) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 3522833) (lf 8707908122574102265882) (lf 3522833) (lf 3522833))) (node (node (lf 100067236438150) (lf 9298077849736501100602) (lf 100067236438150) (lf 100067236438150)) (node (lf 46184589230149) (lf 1157555957258895398) (lf 46184589230149) (lf 46184589230149)) (node (lf 6376054815) (lf 693632415859687438) (lf 6376054815) (lf 6376054815)) (node (lf 3391869) (lf 882796791933206566) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 13355786375) (lf 7527109330774125920272) (lf 882798993238163498) (lf 13355786375)) (node (lf 97318121808009) (lf 9372062984415078187066) (lf 97318121808009) (lf 97318121808009)) (node (lf 113812943986823) (lf 1157554859760517188) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827037) (lf 7305793436785970806798) (lf 1827037) (lf 1827037))) (node (node (lf 112711552868493) (lf 9371765731446508404766) (lf 1044943973389238342) (lf 112711552868493)) (node (lf 34637770743847) (lf 9150666042126304673878) (lf 34637770743847) (lf 34637770743847)) (node (lf 59928551661581) (lf 738665108095533064) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144046262788145326) (lf 91264968343572) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 46732801155093) (lf 7527055302971760164908) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058213) (lf 88520082276364) (lf 12685058213) (lf 12685058213)) (node (lf 5436465225) (lf 74774575988744) (lf 5436465225) (lf 5436465225)) (node (lf 68727732019261) (lf 7305649328194964455450) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 86441664369572614550798350) (lf 9150566940944269787182) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16980091053) (lf 1157552657918656538) (lf 16980091053) (lf 16980091053)) (node (lf 14564368537) (lf 882782500563746828) (lf 14564368537) (lf 14564368537)) (node (lf 3506477) (lf 7305676355290286866468) (lf 3506477) (lf 3506477)))) (node (node (node (lf 92919001325703) (lf 9297861658262689251352) (lf 93466273660970) (lf 92919001325703)) (node (lf 3892674603) (lf 9371909869724328706120) (lf 3892674603) (lf 3892674603)) (node (lf 57730333745221) (lf 1157555959674814538) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642313) (lf 891790799732785166) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42884040622095) (lf 9372026940224896368670) (lf 1071984262045827154) (lf 42884040622095)) (node (lf 131403384971431) (lf 141296371245064) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306960629957) (lf 7231817306008113594376) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192074417) (lf 93466675986452) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84628054252200188107194376) (lf 8855355984270085161004) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8120639543) (lf 78073983287310) (lf 8120639543) (lf 8120639543)) (node (lf 16174948553) (lf 8707502790911056789516) (lf 16174948553) (lf 16174948553)) (node (lf 115457138711704186634747998) (lf 747682208726433818) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1319069) (lf 9298140896832749518900) (lf 1319069) (lf 1319069)) (node (lf 12819292335) (lf 1157532867380150308) (lf 12819292335) (lf 12819292335)) (node (lf 999920078253801626) (lf 76973599244300) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3490121) (lf 8560181053094384680996) (lf 3490121) (lf 3490121)))) (node (node (node (lf 7379454317793767399558) (lf 6346391615862070296604) (lf 891820486278299716) (lf 7379454317793767399558)) (node (lf 59926403964965) (lf 8855419052257054507084) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502109321) (lf 141303082811500) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930605) (lf 1071934784559497230) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7600842271574581174410) (lf 7379535391378320605224) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 3288719377) (lf 747672307484598280) (lf 3288719377) (lf 3288719377)) (node (lf 43435743043599) (lf 738665113598590984) (lf 43435743043599) (lf 43435743043599)) (node (lf 69827109511255) (lf 108859570569236) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 102815008792731) (lf 7822230230848925761582) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622809) (lf 93467145748500) (lf 16711622809) (lf 16711622809)) (node (lf 102762974726248130400518164) (lf 76973732954124) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2105585) (lf 8707755000186771390490) (lf 2105585) (lf 2105585))) (node (node (lf 1368103) (lf 9298140897932261146678) (lf 1368103) (lf 1368103)) (node (lf 1548465) (lf 1157518573862993958) (lf 1548465) (lf 1548465)) (node (lf 14832853149) (lf 1062927584632930318) (lf 14832853149) (lf 14832853149)) (node (lf 3408241) (lf 90168141430820) (lf 3408241) (lf 3408241)))) (node (node (node (lf 42334217707533) (lf 9371864809538799108124) (lf 1062957272118689860) (lf 42334217707533)) (node (lf 130304007577741) (lf 9298140911126400680014) (lf 130304007577741) (lf 130304007577741)) (node (lf 120410416439435) (lf 630578722407284744) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 747687700647411732) (lf 1957999) (lf 1957999))) (node (node (lf 6493974569610265067656) (lf 8855364989270316662824) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16174686377) (lf 1157515273583230988) (lf 16174686377) (lf 16174686377)) (node (lf 131405532717255) (lf 882780299258789896) (lf 131405532717255) (lf 131405532717255)) (node (lf 140754200363224) (lf 127551134302228) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 85837127663781805736280076) (lf 7896125293534955274286) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094124085) (lf 738678859909857306) (lf 4094124085) (lf 4094124085)) (node (lf 5973401685) (lf 738667312621846540) (lf 5973401685) (lf 5973401685)) (node (lf 3473689) (lf 1062934182240288794) (lf 3473689) (lf 3473689))) (node (node (lf 26940786663433) (lf 9298086856935755857978) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111747322053) (lf 1157532867782803498) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070935) (lf 7231862345302922264590) (lf 14967070935) (lf 14967070935)) (node (lf 3506557) (lf 882796794349125670) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 9262121092) (lf 3539327) (lf 1044926379995054118) (lf 9262121092)) (node (lf 89464347826477860678582280) (lf 9150548933142830039098) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 954875284611965060) (lf 141298653347882) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 17114587351) (lf 7231871352502177021966) (lf 17114587351) (lf 17114587351))) (node (node (lf 41784394874893) (lf 9371927859933582409756) (lf 107760327770180) (lf 41784394874893)) (node (lf 6936768500368374268044) (lf 9372062995410194464846) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119860593516682) (lf 6272532570977943535624) (lf 119860593516682) (lf 119860593516682)) (node (lf 69276749652046) (lf 90165456699412) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 221205) (lf 8855401018067335692328) (lf 221205) (lf 221205)) (node (lf 1532087) (lf 882782501436162060) (lf 1532087) (lf 1532087)) (node (lf 131406606491847) (lf 7453376393276635529224) (lf 131406606491847) (lf 131406606491847)) (node (lf 68727731871803) (lf 129750291808276) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 846764701413228684) (lf 8043708253324154880046) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4094009373) (lf 882794047985975322) (lf 4094009373) (lf 4094009373)) (node (lf 8120901717) (lf 747674511876603916) (lf 8120901717) (lf 8120901717)) (node (lf 3440925) (lf 84670315135002) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1630343) (lf 9150485859658302554128) (lf 8781541985277836836906) (lf 1630343)) (node (lf 128105521160329) (lf 9371864833728054919240) (lf 128105521160329) (lf 128105521160329)) (node (lf 117661167575174) (lf 1157536168196784198) (lf 117661167575174) (lf 117661167575174)) (node (lf 1810649) (lf 8781532962685419290638) (lf 1810649) (lf 1810649))) (node (node (lf 6346382602072256233604) (lf 8043699237328807100446) (lf 1071965570885075014) (lf 6346382602072256233604)) (node (lf 61026049810447) (lf 9372081014206750490710) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912724082885) (lf 909801896485748744) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856946225) (lf 91267384262676) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14429905049) (lf 7822230229749414133804) (lf 14429905049) (lf 14429905049)) (node (lf 1396180759832100919) (lf 1157509776159227918) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 5436448785) (lf 1044909888528777224) (lf 5436448785) (lf 5436448785)) (node (lf 114852675792886373586534460) (lf 738675009203240986) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 105014032031887) (lf 9372026949020989390894) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341883) (lf 88521021751322) (lf 8523341883) (lf 8523341883)) (node (lf 67626206978123) (lf 8707754992490189996044) (lf 67626206978123) (lf 67626206978123)) (node (lf 3522871) (lf 765702104794087460) (lf 3522871) (lf 3522871)))) (node (node (node (lf 92919001325701) (lf 9371765728147973521432) (lf 1062942978467528746) (lf 92919001325701)) (node (lf 102816082649227) (lf 9150666034429723279432) (lf 102816082649227) (lf 102816082649227)) (node (lf 114912455614661) (lf 141303082745938) (lf 114912455614661) (lf 114912455614661)) (node (lf 65978214719528) (lf 909805197973864462) (lf 65978214719528) (lf 65978214719528))) (node (node (lf 113809185431687) (lf 7600842277067709333544) (lf 129750157590610) (lf 113809185431687)) (node (lf 131404458746023) (lf 141300800765985) (lf 131404458746023) (lf 131404458746023)) (node (lf 8117504253868195217548) (lf 8707556831907562078216) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9445818464107209818288) (lf 1062957271447273492) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1269787) (lf 8855364991469339918380) (lf 1269787) (lf 1269787)) (node (lf 8120639529) (lf 141296774578190) (lf 8120639529) (lf 8120639529)) (node (lf 6107619411) (lf 738667307118788620) (lf 6107619411) (lf 6107619411)) (node (lf 140754603065534) (lf 8707628899397204787226) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 28590255439909) (lf 9297996782744185028662) (lf 28590255439909) (lf 28590255439909)) (node (lf 17114325151) (lf 90165456699425) (lf 17114325151) (lf 17114325151)) (node (lf 6241869901) (lf 1071933684913651724) (lf 6241869901) (lf 6241869901)) (node (lf 3457359) (lf 909817290185850916) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13624254603) (lf 7822194192156302082076) (lf 909834884787814468) (lf 13624254603)) (node (lf 90673421238059478307602444) (lf 9372026965513663807564) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8560262142083443769480) (lf 141303217078382) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 61579966644268) (lf 765696601867108372) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 26939175854093) (lf 9371783751342576058408) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288670225) (lf 1157536164036034568) (lf 3288670225) (lf 3288670225)) (node (lf 52232104501263) (lf 8707610875103090622472) (lf 52232104501263) (lf 52232104501263)) (node (lf 69277286588470) (lf 1071967769371164692) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 120409073868939) (lf 9371765740242601426990) (lf 120409073868939) (lf 120409073868939)) (node (lf 67624193450011) (lf 5503197204) (lf 67624193450011) (lf 67624193450011)) (node (lf 14765695172) (lf 7231817308207136849932) (lf 14765695172) (lf 14765695172)) (node (lf 3547567) (lf 909811792627712026) (lf 3547567) (lf 3547567))) (node (node (lf 3624255527) (lf 8043681238323460374586) (lf 3624255527) (lf 3624255527)) (node (lf 2105529) (lf 1157536166049300518) (lf 2105529) (lf 2105529)) (node (lf 14832738461) (lf 6272586617472006963214) (lf 14832738461) (lf 14832738461)) (node (lf 3539313) (lf 90167873273892) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 11074117765) (lf 6420223621556246741008) (lf 91267384623142) (lf 11074117765)) (node (lf 92919941079177) (lf 9150566947541339553850) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 141298653626410) (lf 1630279) (lf 1630279)) (node (lf 17114587295) (lf 7453250295785603809294) (lf 17114587295) (lf 17114587295))) (node (node (lf 112710479093899) (lf 8043537107742221467678) (lf 1044943972181098566) (lf 112710479093899)) (node (lf 8707709974640019669132) (lf 9371927890719907987540) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921869) (lf 639585919380340744) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203907735759) (lf 90167738400788) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1946361877) (lf 9298140890235679752232) (lf 1946361877) (lf 1946361877)) (node (lf 64325255864341) (lf 88520081948684) (lf 64325255864341) (lf 64325255864341)) (node (lf 8781650092566125297862) (lf 891787501197901832) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68177976049722) (lf 130850071887892) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 1302559) (lf 9371873826633658515502) (lf 1302559) (lf 1302559)) (node (lf 12685107373) (lf 909815645750247450) (lf 12685107373) (lf 12685107373)) (node (lf 4427619445341766090776) (lf 765688910654554124) (lf 4427619445341766090776) (lf 4427619445341766090776)) (node (lf 3490079) (lf 7231871364596804927524) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40133852274697) (lf 9298140877041540218896) (lf 909820588720734250) (lf 40133852274697)) (node (lf 8560118005452542083208) (lf 8855392028460266979400) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166964805) (lf 1157555959406379078) (lf 48933166964805) (lf 48933166964805)) (node (lf 1777873) (lf 7453376396575170412558) (lf 1777873) (lf 1777873))) (node (node (lf 7527046286980775231620) (lf 8043735266125826129950) (lf 1062960569982271562) (lf 7527046286980775231620)) (node (lf 97318524510351) (lf 9298276025712291807322) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886871749) (lf 1071931485487005704) (lf 130305886871749) (lf 130305886871749)) (node (lf 111225898279995991998988336) (lf 909820588183601172) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 117659959279768) (lf 8043618180232095678508) (lf 117659959279768) (lf 117659959279768)) (node (lf 12819292327) (lf 882794047180668942) (lf 12819292327) (lf 12819292327)) (node (lf 14027448525) (lf 639588114242846732) (lf 14027448525) (lf 14027448525)) (node (lf 1153060608667254972) (lf 7305658335394219212826) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 8191210140627843104910) (lf 9371765743541136310324) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228243487) (lf 84671053348890) (lf 4228243487) (lf 4228243487)) (node (lf 67626072694859) (lf 909804096046317580) (lf 67626072694859) (lf 67626072694859)) (node (lf 3440961) (lf 8560172045895129923620) (lf 3440961) (lf 3440961)))) (node (node (node (lf 110511187435657) (lf 9371864807339775852568) (lf 93466676609066) (lf 110511187435657)) (node (lf 102266125508746) (lf 9372062992111659581512) (lf 102266125508746) (lf 102266125508746)) (node (lf 128107132035271) (lf 17247977554) (lf 128107132035271) (lf 128107132035271)) (node (lf 136355549880520) (lf 78073110872078) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 113810124955787) (lf 9297942731852075089960) (lf 130849803452498) (lf 113810124955787)) (node (lf 8781505959783715651750) (lf 17247928353) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898083468) (lf 693629117593239560) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727597867061) (lf 107760327360532) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3959660571) (lf 9371900847131911159852) (lf 3959660571) (lf 3959660571)) (node (lf 12416639129) (lf 88521021014036) (lf 12416639129) (lf 12416639129)) (node (lf 64327672045651) (lf 891789696731086860) (lf 64327672045651) (lf 64327672045651)) (node (lf 1056895) (lf 7305793443383040573466) (lf 1056895) (lf 1056895))) (node (node (lf 99517413531813) (lf 9298077847537477845046) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788214909369626001440) (lf 1157554857613033508) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820701) (lf 747675606019375118) (lf 6241820701) (lf 6241820701)) (node (lf 3375457) (lf 909817292601770020) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11476885643) (lf 9371765730346996776988) (lf 1071964470836346948) (lf 11476885643)) (node (lf 103915460059301) (lf 8043744299713359953998) (lf 103915460059301) (lf 103915460059301)) (node (lf 49483258363979) (lf 630578715964833800) (lf 49483258363979) (lf 49483258363979)) (node (lf 132507057627309) (lf 84667898478612) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 82209907356971112272592904) (lf 8043681228427855724584) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11879702697) (lf 1157555955245629448) (lf 11879702697) (lf 11879702697)) (node (lf 100949364644900102929432590) (lf 765686708946944008) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528440393833) (lf 127550328815636) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 981886983818403978) (lf 8855274920576303972398) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12685107355) (lf 141302814277652) (lf 12685107355) (lf 12685107355)) (node (lf 65426915254343) (lf 693631316213841932) (lf 65426915254343) (lf 65426915254343)) (node (lf 3440913) (lf 84670180638746) (lf 3440913) (lf 3440913))) (node (node (lf 100067236446375) (lf 9371846811632964010042) (lf 100067236446375) (lf 100067236446375)) (node (lf 9445588753034933305504) (lf 1157554857747251238) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087583) (lf 693632413443768334) (lf 6376087583) (lf 6376087583)) (node (lf 3473785) (lf 7305676356389798494246) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 9597689991) (lf 7600842263873569800208) (lf 882798990956462122) (lf 9597689991)) (node (lf 101716168335497) (lf 9298239979323086733370) (lf 101716168335497) (lf 101716168335497)) (node (lf 5771952199) (lf 1157536168062566468) (lf 5771952199) (lf 5771952199)) (node (lf 761937) (lf 8781415869095107444750) (lf 761937) (lf 761937))) (node (node (lf 112709673787525) (lf 8043564129339985739806) (lf 108859570667590) (lf 112709673787525)) (node (lf 26941189349391) (lf 9150566962934502342742) (lf 26941189349391) (lf 26941189349391)) (node (lf 51132458688525) (lf 639585921796259848) (lf 51132458688525) (lf 51132458688525)) (node (lf 139654084813006) (lf 882796790993436692) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 5704687637) (lf 9298275998224501112872) (lf 5704687637) (lf 5704687637)) (node (lf 11363716799950966136868) (lf 1157555955514064908) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8781650092566125265038) (lf 1044909887320637448) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727732084829) (lf 6125057707475405668378) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10551816850933027127310) (lf 9150548926545760272430) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 12685058205) (lf 84671053053978) (lf 12685058205) (lf 12685058205)) (node (lf 14564384921) (lf 8560172032700990390284) (lf 14564384921) (lf 14564384921)) (node (lf 3375405) (lf 8781397866791225835556) (lf 3375405) (lf 3375405)))) (node (node (node (lf 39585103151113) (lf 9372080975723843518480) (lf 1044928579018309674) (lf 39585103151113)) (node (lf 32438747504683) (lf 8855401035659521736776) (lf 32438747504683) (lf 32438747504683)) (node (lf 57730333745223) (lf 141300800831562) (lf 57730333745223) (lf 57730333745223)) (node (lf 1712289) (lf 8781541969884674048014) (lf 1712289) (lf 1712289))) (node (node (lf 43432789811215) (lf 9298140884738121613342) (lf 111058862358602) (lf 43432789811215)) (node (lf 131403519221903) (lf 9372063014101892137072) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886871693) (lf 6051225685288554807304) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192107217) (lf 1071950177184858132) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 48929945329673) (lf 9150485875051465343020) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825655861) (lf 1157536164438687758) (lf 3825655861) (lf 3825655861)) (node (lf 14027432137) (lf 7305550241306580729868) (lf 14027432137) (lf 14027432137)) (node (lf 69827243728959) (lf 8707610884998695272474) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 270361) (lf 9371873829932193398836) (lf 270361) (lf 270361)) (node (lf 12819325103) (lf 84671053381658) (lf 12819325103) (lf 12819325103)) (node (lf 121510733373595) (lf 1044912086343893004) (lf 121510733373595) (lf 121510733373595)) (node (lf 3547567) (lf 882795695105933348) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7379382255801213173892) (lf 9371927857734559154200) (lf 8707755023276515573828) (lf 7379382255801213173892)) (node (lf 59926672416811) (lf 8043735291414593568844) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035269) (lf 141302814392424) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117024664621220008) (lf 1044913187063660558) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 6420178585566483398790) (lf 8855256902879259574312) (lf 8188248146) (lf 6420178585566483398790)) (node (lf 8781505959233624260750) (lf 74769005445128) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523106831) (lf 7305649318299359805448) (lf 44535523106831) (lf 44535523106831)) (node (lf 68177774944308) (lf 1062958370958917652) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 6107160603) (lf 9372026947921477763116) (lf 6107160603) (lf 6107160603)) (node (lf 16711622837) (lf 141298384551956) (lf 16711622837) (lf 16711622837)) (node (lf 64327672045637) (lf 1062926485121302540) (lf 64327672045637) (lf 64327672045637)) (node (lf 2105599) (lf 882790197547794458) (lf 2105599) (lf 2105599))) (node (node (lf 94569275629700) (lf 9371873831031705026614) (lf 94569275629700) (lf 94569275629700)) (node (lf 1564833) (lf 90170759004196) (lf 1564833) (lf 1564833)) (node (lf 14832853205) (lf 909805195020632078) (lf 14832853205) (lf 14832853205)) (node (lf 3490145) (lf 1071946878650302500) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1155085) (lf 9371783744745506291740) (lf 1044942873609175108) (lf 1155085)) (node (lf 130303739125901) (lf 9371909873022863589454) (lf 130303739125901) (lf 130303739125901)) (node (lf 120410416455883) (lf 7453115184498247565320) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957301805228) (lf 84670180179988) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 79724190736521) (lf 9298077839840896450600) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879686289) (lf 725164211797442572) (lf 11879686289) (lf 11879686289)) (node (lf 131405666967751) (lf 765686711362863112) (lf 131405666967751) (lf 131405666967751)) (node (lf 113643749955258445145505848) (lf 7919517716) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 51129237069845) (lf 8855337970971087274030) (lf 51129237069845) (lf 51129237069845)) (node (lf 105015911211163) (lf 17247928340) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384967) (lf 7453223273088327909388) (lf 14564384967) (lf 14564384967)) (node (lf 3358995) (lf 1044919783730774042) (lf 3358995) (lf 3358995))) (node (node (lf 1384489) (lf 9371864826031473524794) (lf 1384489) (lf 1384489)) (node (lf 5100863557) (lf 141298385190950) (lf 5100863557) (lf 5100863557)) (node (lf 8523604047) (lf 693632416128122894) (lf 8523604047) (lf 8523604047)) (node (lf 3416479) (lf 8560172046994641551398) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1171591) (lf 8043618164838932889616) (lf 882798993372381226) (lf 1171591)) (node (lf 128104984289445) (lf 9372080998813587701818) (lf 128104984289445) (lf 128104984289445)) (node (lf 118210990497927) (lf 1157555959272161348) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827033) (lf 7453367389375915655182) (lf 1827033) (lf 1827033))) (node (node (lf 95118293049477) (lf 8043618172535514284062) (lf 8781713137456840015942) (lf 95118293049477)) (node (lf 25841409253391) (lf 9298239994716249522262) (lf 25841409253391) (lf 25841409253391)) (node (lf 59929625468941) (lf 747672307484491784) (lf 59929625468941) (lf 59929625468941)) (node (lf 139654017433774) (lf 1044926379994693652) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 46732801187861) (lf 7600842279266732589100) (lf 46732801187861) (lf 46732801187861)) (node (lf 103366442524836) (lf 141296640409612) (lf 103366442524836) (lf 103366442524836)) (node (lf 7583965263) (lf 74774710206472) (lf 7583965263) (lf 7583965263)) (node (lf 68727329366109) (lf 7453223280784909303834) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10551960982613844549646) (lf 9298140893534214635566) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 16980091037) (lf 1062938033081122842) (lf 16980091037) (lf 16980091037)) (node (lf 16711885001) (lf 882782500697964556) (lf 16711885001) (lf 16711885001)) (node (lf 3359023) (lf 7453250307880231714852) (lf 3359023) (lf 3359023)))) (node (node (node (lf 110512261111943) (lf 8043492068447412797464) (lf 93466407878698) (lf 110512261111943)) (node (lf 3892690987) (lf 8855419050058031251528) (lf 3892690987) (lf 3892690987)) (node (lf 57729259970569) (lf 141300801110090) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 909805195557945358) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 42884040736783) (lf 9372080983420424912926) (lf 127551134302290) (lf 42884040736783)) (node (lf 105015105904783) (lf 88520082333708) (lf 105015105904783) (lf 105015105904783)) (node (lf 121509793800333) (lf 7305604282303086018568) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057856721) (lf 891820483057057812) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12416393353) (lf 9150503889449974857772) (lf 12416393353) (lf 12416393353)) (node (lf 3825639465) (lf 141296774299662) (lf 3825639465) (lf 3825639465)) (node (lf 14027399313) (lf 639588120685297676) (lf 14027399313) (lf 14027399313)) (node (lf 115457138711704186097745982) (lf 7231889373497756303386) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1319065) (lf 9298239976024551850036) (lf 1319065) (lf 1319065)) (node (lf 12819292319) (lf 1157533966891794468) (lf 12819292319) (lf 12819292319)) (node (lf 122060556427418) (lf 76973733462028) (lf 122060556427418) (lf 122060556427418)) (node (lf 3539273) (lf 8707755005684329529380) (lf 3539273) (lf 3539273)))) (node (node (node (lf 7379454317793767399556) (lf 6862900449926877265948) (lf 891820486546735172) (lf 7379454317793767399556)) (node (lf 59927477723179) (lf 9298140910026889052236) (lf 59927477723179) (lf 59927477723179)) (node (lf 128106595131529) (lf 141303082827884) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722466349) (lf 1071934784827932686) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7600842271574581174406) (lf 8043618178033072422952) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 7583703087) (lf 747672313591545864) (lf 7583703087) (lf 7583703087)) (node (lf 61029271330891) (lf 6272640657369000624136) (lf 61029271330891) (lf 61029271330891)) (node (lf 69827109511223) (lf 108859839004692) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 120409073885339) (lf 9297969756748374245422) (lf 120409073885339) (lf 120409073885339)) (node (lf 1531963) (lf 141298653020180) (lf 1531963) (lf 1531963)) (node (lf 120960776315076) (lf 76974001389580) (lf 120960776315076) (lf 120960776315076)) (node (lf 3416479) (lf 8781541976481743814682) (lf 3416479) (lf 3416479))) (node (node (lf 30239724216359) (lf 9150666024534118629430) (lf 30239724216359) (lf 30239724216359)) (node (lf 1548449) (lf 1157532867514368038) (lf 1548449) (lf 1548449)) (node (lf 14832804045) (lf 1071934784021889038) (lf 14832804045) (lf 14832804045)) (node (lf 3441009) (lf 1044925281423130660) (lf 3441009) (lf 3441009)))) (node (node (node (lf 42334217805837) (lf 9371873816738053865500) (lf 1062957272387125316) (lf 42334217805837)) (node (lf 103915460010125) (lf 9371927887421373104206) (lf 103915460010125) (lf 103915460010125)) (node (lf 119860593524939) (lf 630578722809937928) (lf 119860593524939) (lf 119860593524939)) (node (lf 69826572574799) (lf 765702099425329172) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7674566190327676371080) (lf 9150512894450206359592) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16174686353) (lf 1157516373094875148) (lf 16174686353) (lf 16174686353)) (node (lf 113813078204559) (lf 8560172030501967134728) (lf 113813078204559) (lf 113813078204559)) (node (lf 140754200232120) (lf 127551268519956) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 85837127663781805736230924) (lf 8043699246124900122670) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094124061) (lf 1157515274522755098) (lf 4094124061) (lf 4094124061)) (node (lf 5973401673) (lf 7231871351402665394188) (lf 5973401673) (lf 5973401673)) (node (lf 3490073) (lf 1062934182374506522) (lf 3490073) (lf 3490073))) (node (node (lf 57727112241161) (lf 9371873833230728282170) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713432342661) (lf 1157533967294447658) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967070927) (lf 738668409717555214) (lf 14967070927) (lf 14967070927)) (node (lf 3539325) (lf 891803991187963942) (lf 3539325) (lf 3539325)))))))
set_option maxRecDepth 524288 in
private def p41519 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47e63bd813aa3e747648fc91f323e147663ab875b13c618c41f683e7069247f48ec51ff8122001a8fcc7570eb6278c4ec875913ca1b348fc8af0a3f7073c32851f98eae1d6c4f189d90b0e1d644f286cd0e9a1be43f587610ede1d744f091f90cb6274432e892b239e18d431591f723de133c22f8c54a3df01dc04e881b037247ba8fcd1cf0eae1d6c4f1875d13c21d644f2874d15da314422a845f23ee47e43ef87610fd647f48fd89d90d9a161c37c51fd868e0d2446d8053108d47ee8e78aed18a2117c8f851f9a39e1d5c3ae89e10e9a18d431586230d661ab4292851f0a5a19f44e889d71036133c07b8516a3ef0ba417588db00a2206a8fac63107da0f9c0a251f3a39e1d5c3ae89e10eb227941fe89d10cb62bb422f8c50a3e318c43158568a3df14b407a51cf8eae1d6c4f1875d0eb218c43158673239e161c2c489d9139a47b61fe8560a3d716d461b51e98ef204e28f3c2eb0a5a1aca8f2c3850e4d473e3ae87590ce619d43ab862b07da0f848f091cf23c721bc052818ca39f473c32c87570eb6278c3ae89e10eb227943a6863107da0f9c2ea838b0e4e477c3fa83cd068e0d243af88db108e1f740a286b300a614a44e651e18eae1d6c4f1875913ca18c431586cd0ac627628efc38b0baa1be439387e923bb1fdc3fa51db8fae206c01691d9828a211a3ebc63507da0fac04e81048ab71b342c385cd0df2156c3eb87e8a3af193c62a51d58d5e02cc33e82d2a39f1d5c3ae89e10eb6278c31e89cd0eb219d433991cf0982474e1fe87590eae27943ad89e313b21b3408751cf8eae1d744f0875b13c618fc46d83e707c2473c0e7831ea3a3063443751cf8eae1d6c4f1875913ca26bc3678c4b0c6218ac2af8c2113b247362a98b76a397073c11551c9807e012c00351c7987216bc62251c580d243d28e1cb790dde2dba8e0c1530e0e2ee28dfc9d70bf222728dccc0b162a096c5e751b58eba1d6433a410f8eae0f8431583ed031a21bc58c8b7702ea2ea48da8b770eae0f8431583ed031a21bc8db810f108d46de31883ed07ce00640a251b58eae18ac1f683e707c22ddc0c6886f236a001c8dc831f236e46f61bc8308a3731d5c31883ed07ce444c00589d9028a046c42351b7981e2c643ab83eb07c246e45e951b596321d5c31a83ed07d60f848db806f00d204048da81f31036083c03c8287125546ee0378006a3730a1c12d892aa36f2fdc3ab83eb07b201bc0348c0f168e0b3414f8966a36b2d1c3ab863507da0fac578810301ca206a8d9cc0b18b60a845f751b1986a136c63351af80d205c28d6c1a102d546ae3ae87570d2d46a60858ba0a34f018c00351a5a31a2e828d1c6350c6200440048468a3430fac1ec802900460b328cfc3eb07b2009400f82cca33b009c214519b80d2001a8ccc3150399465e3ae87590ce505861dc8161035d46561d48337079d464e17a81cf045117ae3a985810bd6186a8c8c5810ea60cf41d486e1079e1bdc8b687aea31314dc8c451718c461d5c8b8518f87b2188c0d7518d80c602aa8c5c2ed051946261fe8464a30f16642b151758a6217fc8c091750c7211dc8c2c59908191b2e3ae853d0d952c165828b0907dd460e3ae86caa303175c2ec840ca2ff11dc288517d8f5a0f3a8bdc6a30d1545d629891750c7145e60fa8228a2ef073c1195175889214428b9c41d000d45c634c8516a2df1d9c3ed516d8ec21faa8b5c61b0f0a1fdc3e851698fee1e623ebc7f70f951d963b287d70c35459e1c49162a2cb187c28851638ba2198413384a50f3a1f163ec87c49003200c4004fd19fba16c47e851618fee1e828afc2310052119a8aec2f5072a073c57dcafd15f60fba5ebc2f5072a073c14347a397ae2f641f7478782fe0c643c387ed0f45456e1ca82f507dd2f6e5ed8bdd07dd4566014800696bf2d6c5af83eea2af137482947418e9e1d028aac7f70f09454e3aa86b122a30f3c3f087e30f61453e3a887550cc945363fb87dca297112c210514980ca09c405351478eba1d643ab8a890d022a0a8a2c2a105522caa8a1c6350c560064003800d0012133a471c3eb07c2004c008829091c318d41f683eb013a040246ec75d0eb6238c46e863d11c14506149823ea27f0a7c11f4a318eb618c431585690ab228c289ec06122312a763ae875b153944ee003800b050d44e600581d6a26f1d743ad864f0856105289ac00d081144ce006800693bf1d743ad86410c86277a54ec6410c862a72898cba502163122897c75d0eb2448a896c01109621032895c10b1749449e3ae8759224d44a600c8006a24f09cc33a51258896193a891c4af0ce544860fd81caa23f0aa40f3511d98d21544611511b98ca136c61951198022001a88bc11d16ed445624c8472a22718c431580130ad14446003824503b5443e01d8102a21b03dc00b910b80c2036a884c6e3135543ee3708a86a1f31d743ac90fb21f1441e5e281fb187144165de81fb1835440e5e981fb18a944060308023000d43fe2488472a1fb07dc0f150fb8eba1d6432f8661134943e6491865b124143de3ae87571336268433f8474a1eb007c00350f380c243c600b8006a1df018400350ed89220fea875c261093224ea874ca7f0d0229e2873c65f0cc22aaa872c75d0eae0af434c50e3854208fa870c2a103cd437e60482a118a5437626d8474a1b714a417486410d61) (ReplayFast.packedGroup 6 0x299c31a83ed07d6194432781f7044a0844215810517ee20a40f181e505d60fdc8c88c21082e112c61849e5a32e1d5c3ac8a6d18a231544f1c71518b12786010800693b71d6c3ab8a6b0eb229b41f383e10d9e276618f89b293af1e143fb877893a31d8c3f049cd828a213a4d7c7570eb229b4315862307c20f641bd85c1125727dc3838a6091b70fac1f0829100ca0a22423c17304a6197403c80b11629206e3ae875b18aa2f4c11286568fd72b94571843115d51eee3f187ba8f7300e4003410f80260316006823281230fac1f3822b0462002c878403d8eba1d6c3ac87570e9a18c431589e513c2278c06289cd0a52162431e803d021e24ac172865d0d661f7c3b087b90122236c22240918fd601dc3ab8091108e03144e6863507da0fac015802f020a206a3f5c7570eba278406289cd0a521d6c4f1863d0eb22794087892b0cba1d3417286b30fba1d7c3cc91cf18ba1b3c4d7838907ce0f8413381c3063d043e3ab875d13c21d6c4f180c5139a18f48e7875913ca0f9c1f087eb0d9e26bc08789d10cb6314418f89678eba1d6c0e7865691b70fc42b4410f8eae1d6c4f18091108e0d240db80c5139a16243ae89e1021e236c04e881b05d648048f748db821e1d5c3ad89e30eb227943f586cf135e024442383490eba278406289cd0c7a162429491cf0c6a18ac1f583e1099e0a441f881c3039e111446d87bf05d208243b387948fd71d5c3ad89e30122211c1a4875d13c203144e6863d0b1214a48e7875913ca1d3431a862b18ba1be432d87ef13a21d8c3dd810f088a1fac1f884ce821f1d5c0488847018a2734015802f0fae206a048c7570eba27843ac89e5239e478462e865b13a2259c01e86310c5615a48db88e3000e02440874967807a1d5c3ae89e10eb6278c06289cd0c7a473c3ac89e50c6218ac1f683e707c224ac32e8c5118ba1b3c4d78569063e0514006886f844a075a3f5c0770eae1d744f0875b13c603144e6863d0b1214a43a683490df21fac3b08967036e1dbc437809910360bac07a496780ee1d5c3ae89e10eb6278c06289cd0c7a16243ac89e50e9a477c8f9865b103602744e840c9a36e001a01ec7570eba27843ad89e3018a273431e91cf0eb2279401e840b11c624ac44e865d18a100f63ab89d9018a22743158635239e1d5c3ac89e50eba278406289cd019227442678077098a019c3ad89e30c7a0fac1f38c510cba24ac04e80a3014a206c43791f7068e0d241a188db108e26bc0e78233007a001a44ec75d0eb6193a064c65b07e63072062d1cf0eae1d6c4f1875d13c21d644f2915913a2196c06289d90d9a3172062c7570eba27848ac89d10a4a1d644f2865b0ba2474c015874d0c6a18c431583ed07c247c41f880c908ce18ec44e80c510360bac35987dd0ebe1f04252807700f64742062c7570eba27843ac89e522b2274432d91d30056473c31a83ed07d6040c06280c712ce275c34e868318b5227631a91d3005618c406484670c7647c420083f10eae1d744f0915913a214943ac89e50cb617443a683ed07d6476c03b84a50f821d7c3ee86b305d6206c89e8102819347c420083f1239e1d5c3ae89e10eb227948ac89d10cb62b2c29285d123a600ac3ad89e30e9a0fac1f383d90896009c628863f11b608cc11881f523b601dc44e84a513b61f043af876d0fa21f7430d80c9103602ac17580f104e24752064c7570c6a0fb41f58103019603248df51db8eae45644e891d3005618d41f683eb020a481c40d489d804e1d5c3ae89e10eb227948ac89d10cb6474c01591cf0c6a0fb41f5806300c2463c0818b43113a206c05b89d723b3106c0995159a3a600ac3ae875b0c6a18c48ac91d907fa194423451d98eae1d744f0915911b6474c015875913ca18c41f683e723b219748ed892aa3c7009c00351d98eb21d5c4f2875b13c6276436691cf18b945668ac91cf18ba1d5c3ad89e30eb22794318862b0d9a47b44ec5159a3a600ac8e787570eb6278c3ae89e10eb2279431a86310c560f9c32e91d912561f5c40d91e3098a133c234846500ce01dc05180a50c7621bc4ed91f30d9e26bc8ac919293b71d5c3ad89e30b02276c20f8006a3e71d643ab89e5071617543ae89e10a5a0bac0dc875b13c61d341f691f2a3ef1d643ab89e5071617543ae89e10a5a0bac0dc875b13c61d341f686cd0b0e47ce37c87e90fd61d7c3b087850ede1f4c0be80f10c36051c0c980b3231e22728f1c7570eba27843ac89e50cba24ac8ec91d300561d6c4f1874d0c6218ac1f683e707c20fc41fe89d90d9a161c2e691f30c761be43f4875f0f9615740a288470236478a8f9c7590eae27941fe89d90eb6278c36683ff0eba27848e9802b0cba24ac8e786350c620fac1f383e108ce08c401481f518aa1a8c63182bd23fe0a328e9d1cf0eae1d6c4f1875d13c21d644f283eb07ce47cc31d863f11b6474c57682330cba24ac0e789af0d9e2bc28e9c7570eba27843ad89e323e618fc46d91f723fa014c01f80510096211c40d81b70b1a14b48e989d1240a481e3ab875d13c21d644f2865b239e18ac1f683eb07c22c5403d807d10de24ac0c591bb0519474e3ab875d13c21d6c4f191f30c7e236c028881b00a6211c8fe91f7239e18d4315920723a6133a904c071000d481e3ab875d13c214b43ad89e30b1a06dc902c077240703d4900c76f0ec2)) (q (ReplayFast.packedGroup 6 0x23d4525519187d60f9c8bb47998c7e1e628b0c61b01e22b8c3ea514d8c36067455e87cea22f1dec3f687d295c71d8c3b84abd90061e2a535c61b0f9e1da43c5819a94cf01cc00349d7827a275c0bf4a59841e0762044c089000d236e3f5843f11b5250e6168c470ae2317a427c75d0eb21d5c4278943157123e61f583e10522213c47c4a2780e60a324fbc067000d2796321891493c7308c2488c4091eb18fc47a49db80622baa4d9c7590eae1d6c55d875d157218d4318846914a218f40178aea9287197c4ad48f98eb21d5c3ae8ab90c6a0fb41f583e1020a0a4441b895b00fa197c58a484f8eba1d5c42748db886630aa019c75d0eb6195c3ab8ab710b22454525864300662baa427c65b0cc2255a18cc75d0eb618d431884650c9d026604c91970eae1d74533875914da23e432e894311b60c643ad8a6b0c6218ac1f383e1063e03242b189b3109e29644ecc6cf222d27360128006935f30fc2d78c6a91f3465c04c89db18b921f622f840890531d743ad821b0ca11fce18c8099232e1d5c3ac8a6d0eba299c31583ed07d60f8414889430cba46e43f98829108e21f40c5806f000e006418c8099232e1d743ab8a670eb229b41f083eb0522250c32e91b90c560fb43f98829108e21f40c5806f000e2c545e783e715da03945a1802104522fbc0fc88f88fe702648cb875d0eae299c3ac8a6d07c20fac14889430cba46e418c863507da0414080878780d643c218cc3190132465c3ab875914da1d74533875b0c560fb41f583e10f0e1fcc14889430cba2c54576818d10fa01e44148043008a195a3f9c787063218ec04c91970eb61d5c535875914da1d74533874d0c620fb41f380770012276c5768abd028a197442789430b1a0d2404a86f910521fcc175852d01ea22ae3b387748f0f02648cb87570eb229b43ae8a670c620fb41f383e100561e1c0a2884f115620a404a8093128621f432e8b7102322762455c75b0eae29ac1f683e7005618c43c38145109e00448cb875914da1d74533802f1156250c04f887d135e26cc367811916ed26be1f0809907ce0c7a455c65d07ee30723c3c02b07ce0fac04c87570f0e23e411480030002465c3ac8a6d0eba299c31a862b07da0f841488105128620a432e91b9162a01e4072887d1686062c15d824902ba035a3c3c75b03ee27dc18cc099232e1d6c3ab8a6b0eba299c1f583e106320a443c388f90c7e22ac8d18009012a289c5758031105122ae3ad875714d61d74533878711f218fc04c8bcd232e0c6446d8007004a2fb40fc801915d51e660168aea8f0f02648cb831911b60f841f5829107ce08cc115801b0e47002400343198132465c3ab875b14d61d64536875d14ce18ac1f683eb07ce0f844a1865d18a218f431f8a2711f2457c119802b00a2012c414884710fa0c648dc91bb03150c663ae875714ce20a429691970eb229b44a1865d15960e2417280990e9a01dc05589db01ea019403380630eda26bc3af87f50e4502663ad875714d61d74533809911f218fc8cb875914da0c643c389e318a11e5e1af823c8f0f1d6c3ae80990ca10c663ad875714d61d74533809911f218fc3288c548133279403b81c30eae1d6c535875914da1d74533874d0132289c294863d062e250c0e789b30d9e475a18bc2e50cba0e2413386b3229a1e6204cc9e500ee070c3ab875914da1d7453380990056014441481b905d614b407a876d0ebe1e6418b89b3039e250c32e838904cd0c5e3ab809900a6213c02888290eb629ac3ac8a6d0d9e0c5a04cc9e5001e1d5c3ad8a6b0eb229b431a862b07da0fac1f080990d9e26cc0e783190312018c0558007003e040a18cc63507da0fac05880af00c2040a04cc9e5001e01dc0e1875b0eae29ac3ac8a6d0c6a18c41f683eb07ce0c64414810300c2026443e80af0baa0e2c0e789b306861e1c08c89cc8f0f06d43c340998c6a0fac1f681030166279403b81c3232e1d5c3ac8a6d0eba299c3a6862b07c202644a182e50cba0e2456582670f2e1e6c3b487630f161fec0c48727028e18440cc81a111550c664f2800f0c560fb41f080e30632073c05880ab0f43018c0c443198eae18c41f683e71366273418bc75b0eae29ac1a1875914da0e144f2800f038618ac1f683e10b1a0c6408c887d0312018c571875f0f420c5a571c75b0eae29ac1a1874d0fd21be431d915f000d0c663ad875714d616341a1875914da0e140dc81c306321e843af91e893cb070c8cb875b0eae29ac3ac8a6d0eba299c318862b07da0fac1f383e113ca18ec31e863f144e23e48ac8829232206e4571828d039e26cc1c2818d10fa45841188145109e439408c8b730d462dc28b0c3430056014c427858d023204f418c91610ef1457e31a863107d60f9c01f915ea37f00a41184ae38eae1d6c535875d14ce279431e8a270c7e23e48ac8829232e1d64536862b07da0f844a1865d162a01e457151918eae1d6c535875d14ce279431e8a270c7e23e48ac8829232e1d64536862b07da0f8436789b3039e074c4a1884715c5456631a83ed07d601440824ae3831a21f2567c75b13ef1d7432849e593ca1d5c3ad875d0c560fb41f0818d10fa19443ab89f7136627948cb875914da1d74533863507da0fac0e781d3044a250c0828847105129863ae875b042219424fbc75b0eae29ac3ac8a6d0d9e2b3c1c289e50eba) (q (ReplayFast.packedGroup 6 0xf9c08d80ea81df1d5c3ae863507d60fb40768105106618c41f38ad5005e03ae0a2885881d31d5c3ae863507d60fb407681051066039c3af87c10f0a1d6455c838b0baa06d4315862323e20fc41fe809900f6149c0be84a1028e11ac58f85c10f41039e3ac87570eba2ae41c581b501da1d6c55b86350c6218ac1f683eb0ef2039c4e080e910b216341a4813b027200ac08d8105152620cc016802f122a292c07581c3039e255c03c856905c60fc41fe80990a4e458a075c3e707c20c7a074c7e901da1d5c3ad875d156e1d3431a83ed07d603ac550858101de20cc08291f7009a013c48a8657068e2c4c5b786f702ea03a2077c7570eb61d7455b80eb1542039c4e080ef02420d1c091891482431d5c3ae80e7138203ac55087ad036a1d643ab875d15720e2c3a680ef079e1f4431883ed07ce0f840a281230242002c18f4121a36e0fb41f38631028a038c02c80070eae1d6c3ae8ab70b021d6455c85d5036a03b43a686350c46048445e85f5075e186c4d385270a421fcc5428b2701a211e4226851082431d743ab862307da048401e83a1075228644d380cd02c1048e1f683e70c62051401591b70eae1d6c3ae8ab70b021f443b68759157217540da874d00a6011c525852b0c3617ac07985f5155a02cc45e918f02c6001a077c0ed0eba1d5c31883ed07ce0b9c17182dd122a255c4d38bd70486051402380c881d71d5c3ae87ad0eb22ae41c581b50eb62adc3a68123024e049445e803d067a0eac1e787570eba039c4e0878d036a03b43ad8ab70c6a18c41f683eb07ce051407580ef1066013408091f70cae02cc5b78b1302ea065a077c0ed0eba1d5c17382e305ba24544ab89a7008e2f5c121800681d71d743ab804f00a620cc173891481cf1eb43c687790eb21d5c3ae8ab9071606d4076875b156e1d3431a83ed07d60d0c5d4885901de184c2c08aa10246049c45e803d07560f3c0cf80b3020220cc075875d0eae0f2c073819f024622f2075c7570eba1d6c55b80ef0b12292c2c08aa10c261de45d4885906861eb43c6875915720e2c0da80ed0e9a048c09388bd007a0eac1e7819f05ce03ac48a805315a903be3ab875d0eb62adc3bc8ba910b20d0c3ac8ab90d9e0c2c3f4876d036a1d3431883ed07ce1be48f9811f028a46dc549802b23de001c37a91f71066296407780f494b303b43ae87570a4e14ac3f98a4b07fa2c9a077c02b01da1d743ab83eb07c20f6417382e305ba24544ab89a700a6090c52582870a56296407780b3059947de026804f11e91bd61f687570eba1d6c55b8779175221648f983430eb22ae4367874d0fd21bd43d6878d071606d4076863507d605d40748aa10246049c45e803d0756065c1e780b301ce47da074c7d10f1a1d643ab875d157217540da80ed0eb62adc3a6863507da0fac370803d024222f42fa861b033202cc07491f7820220ca8f9c7570eb61d7455b875915721b3c5bb51ef8092011c47a4ba9868606d42c6811902710e960db85d50232473a076c3a501da47bc00387570eba18ac1f683e100c2018c03381891752222a8e1d1c316ed275e0db89d68f5f0f3c09d87af0f171fb43bd43a58eae1d741d28859001e00443ac87570eba2ae43ad8ab70c6218ac1f383e10f1547568ea8c3093b31ebc1e7478b8ad20c7c54989d913811d8e3ae87570d3103b6076801f0c6a0fb41f58019020503b600c80ec89cb1d743ab863522e21a72076c0ed0eae1d74419863507d60f9c0138763149614ac00f889d04621fac0f5917109c91d8e00f875d01da009c318863508ca0014000862307d60f9c1ec878b09ca14448b884b103d60b3405582710451139607687570eba20cc3ad8ab7074a21642c681b700ee1d6455c874d150a1e9c4d3869d01720b745a28b3501e2139426d8771166e1d8c25887d50132174430d47a78eba1d5c1f583d903d61d8634b82d481db1d5c3ae8833000a00041d28859036e01dc48a802d05ce006401987a70ec21dbc07a80ed0a4202cc54291730f151e9e01687570eb61d7455b83490b1a06dc8fc47a18b6a2ab23c5c7570eba18d41f583ed020620cc31886230a4214ac2938a851496026428884b108c90e968db83a48f071d9c3d343a5a3da01dc3ae87570c56188c1f6800700ca018403180670f42463c44588bd23e600f40938aa10bea47dc1d24769854e2fd21d2c7590eae1d7455c838b0baa06d41f083d902fa1e0c3b4878b03360e941bd8a18a3e71d643ab875d15720e2c2ea81b50c56188c1d591fd02fa1e0c3b4878b033617bc8f951fd8eae1d74315862323ed1e9640187a497531d5c3ae83ed231e22f43158623175247de0a691f38b822ab28f7c7570eba1d6455c875b156e18c431586cd0ac62a4a8f6c63107da0f9c00481448f4318ac1f683e10f4145ae8b5817c964f1d743ab86350c560fb41f583e1098e11ec036807108f22ab4080818b231e2a14419888b117a02dc0a68b26a3d31f643bf51e58862308c2b88c18a3c30b7c35950dfa3ae477c21890df17d9477e5f28bff054230ba8edc2a115c1475e5fe8c1f05422f7a8eacaf1086630824f0c06d13c1276e32089daa3a71d743ab82c90d3147466158c3909b6314a30ac6cf0686236c30a86f8a39f0e2c0bf48db8d9e47923f5c8db0fd6305421d8c1a93cb193c01f865091eb1d743ab88f50c7a279247ac75d0eae) (ReplayFast.packedGroup 6 0x40425885108277013462a855700561d643ab875b15760f9c1f087e10fce1f8c3db87950276216c029891b068e08240e1883596de0c7c18a89c282771df456487590eae1d6c55d83490b1a04ea2abc0330eb21d5c17482eb1236014441b404d80561d643ab875b157600cc3a68a510a5216242ab885b113a31545a08c2b16de1e0422287bd0fb21f943f886b121b60bac48d804d106d1fc63ac87570c6a188c33e84e90a2e2a223c0c7590eae18c431583f10ab222f23b0c6350c460fac1ec87608def1d643ab875b157618c431583e707c20c7c2b4857393861b4454a45578eb21d5c3ad8abb0e9a0d245288589005606dc09d877f0fb21fc437b80330a521e043db87bf08861f6c31886230aae186c2b988348aaf00cc3ac875714a214a4015875b157616240db834902761e043db87bf088a0fc43a6877f0fb21fc437c86310c56155c45e49a798ba2f3c18a8b708077006401d47618a2e0b544d3403b804e00cc3ac87570eb62aec01d8a510c7a18d43118a19168230ac3b08c390a2213745444a19807622724d3c7590eae2a2401989ad0d0628623b0c7570eb218d41f583ed020620dc019875b157600ec528863d00022d0457587eb01ca10242588b1280771d743ac87570c6a188c4d388370076134420e8511003245c44d3875d0eb618d431883eb07ce0f6423384650ca207ac11482cd0ec2289c89b8ae501ca2c2a513c001000a09c425880aa8ec344dc59a403b8eae1d644d388370eba0fac1ec8a89007600943b08a198eb21d5c544875d135a1a7405c8b4493b71f944e0c7d90ee5269e1f6863507d6443a01dc7590eae00cc1f583d90cfa1a0c4d6802505a900e63ae875b07da18d41f58103007600e432b495785d614b40784915836e04ea473c7570eb2216c1f686310c560f848d38189111a236e08d88bd8ac22a52443c08b000d21de031872290db1e6448d48698eb21d5c1f686350c620fac23489b314a220dc3f580230205218e24e84cf14d921661a383491236014c42d484f8ae220d62bd8aa69067469c0c4481596de306c2a98c4490131d743ad86350c46144420e864e8feb276c52847f384ba2f320cfc75d0eb2067c04c47e980661d643ab865d00f222323e5c00d089a10223c4c7d90f111eb60d082d48f4347743d645f58bea221c43b815910c517d62fa88a3029a284a3c8cb13173a05d45b7478d89fe121a3c2c62b0c4616f23b3c7670f210f2e3ae8759013219ec42783ca8ef318fc1a3875fa2a21aca37ac44d00b1184e019875b0eae287431f88e68beb054c0a588b88abb1d5c2ae886c8bd70da411e455d8eb21d5c4d689a1238225ca250c15317710f2e3ab83eb07c22c5414683ab8756202403f8814875701ec03e886881db00cc3ad8757149e20d44ed891880671d743ab862b07da0f840768033031a222a1a1c44d00ad067e33d884f1629058e0058006824b2e4424c8af881df02dc5a140eb850e19d2073c3e107d60a1c3ae8759013219ec42791b880671d643ab875d157217543ad8ab70e9a0f9c1f080e70ebe1fd401980eb0cb2236c18f89c081d7049401980e70ebe03b43ae87570c6a18ac1f583e707c20f6414884cf0996255c0b1819f15f609745808073228603ac0778a9307fa292a0cfc1630eae1d7407683e107d600cc14889570c5618d409284cb07da01e4130826310662eec08280732285058e3ab875d01da0f841f580330522255c3158635024a132c1f68b15237201e4039883322860412092c03301da1d743ab83eb07c202648cb829112ae213c03f8b1480671d643ae81630ce61d743ab875915721d6c55b838b01ce1d7c3fa85d50e9a058c32c87270d9a2a4c0928033001603b41fe8b272251058e09280330016039c3af87cb0eb21d5c3ae8ab90baa03b43ad8ab70c6a18ac1f583e102c6133c26583f107fa2a4c36685870aba046c42c80532286289c0eb416381ce1d7c01981250242058a0cbc06b000d058e04c800b0fea1d643ab875d15720e2c2ea80ed0eb62adc3a683eb07c22a4c36685870e4e213c1468197081a058a0cbc7cb0f0a17540da91cf093a15720b1c0ed0eba1d5c1f583e707c20f6408d8859236e013c003883300e601ec586849116090496019800b01ce1d7c3fa87590eae1d7455c838b0baa03b43ad8ab70e9a18d43158a4b02422a4c36687270cb2102c267809907e63082091c6590c6a18ac1f583e100de01c414684cb109e0262090c6310c56158a074c06d000d00ce073875f0eb21d5c3ae8ab90eb62adc09186cf138200cc09087570eba039c3af80eb01d22a4a019c75d0eae03ac549863507d60fb4076810510661f043ac8ab90baa18c431583e7006605142b4885907e20ff404c807b0a4e049425241238eba1d5c073875f01d62a4c3fa87850eb22ae41c585d50e9a1c9c32c812301d200ca092c84f15aa073c016891480671d5c3ae83ed07ce18c40a288590232270431a83eb01da04144198a4b006603bc0e7807912ad048e3ab875d0c6a0fac1f680ed020a20cc3ac8ab90baa06d431591cf00f61fcc26783fd0243292c3ab875d0c6a0fac1f680ed020a20cc31883e7028a2b64017885881d71d5c3ae863507d60fb4076810510661fd43e587850eb22ae41c585d5036a1d6c55b874d0c561b342c387270cb203ac8e7855d00f60fc426787f281d71d743ab863107da)))) (q (q (ReplayFast.packedGroup 6 0xfb430b40cd80761d643ab875b157600cc1f6862b07c2008c0668a510c7a081c89e80070c2f01a40c587911119081e0068013040d110e15d8250868f2a5408d888c819b00ec011844d040e004c3ac875707d60f9c1a3891b046200ec1f6863107ce05141998007025603340fa434780761d643ab875b157600cc1f6863507d647d442d8799106e44f408242078eb21d5c3ad8abb00660fac1f38233123618fc05040ef8eba1d6c892404b850e131c33d403b8076012c077820708aa112c091420980ca001a091c7590eae0fb4318862b07ce0f8418f81450dee15a44e1885b02462dda103c0ef0076012c3ac87570eb62aec01986310c560fac1f383e1063e02844e1863f123608cc2268053040e15a442d8123823a2a52077c03b0eb21d5c3ad8abb0066294431e889d014331545e687590eae0f9c1f08834811b2d1c5a086ef1691013603b87590eae18d43158659068e133c446807b14d900ee0e1804b00761d643ab875b157600cc1f6863507d6013441b81030202002c0468a510c7a206c0508887081102363ac87570eb62aec019844d08aa0144050891b0c7e3152026c04b0eb21d5c3ad8abb00660fb4318862b07c20134005808d031a2234077844d08aa15a40508a9518aa2ddc58c811f0c7e01e44e1891b039e256a077c7590eae0f8431583ed009a002c046818d111a00ac019852d01c6012c207803b0eb62aec3a68a5100b218f42c482250f22110c3de80070fb2048c3f291e6811b00ac019852d05d606e4025840f0eb21d5c3ad8abb00ee03d43ba87b70f7e0234528863d0b12110a046c04b00761d643ab875b157600cc318862b089a11542b48a95011a028462a863f1236014c47340a18eb21d5c318862b0ad22a5404685550f023062046cb7701422d82026c04b0eb21d5c318862b011a01dc007808f14a201345bb8207089615a45b08a95014315445b6404d8eb21d5c03b808f14a20fb41f38631028a216c071804b00761d6c55d80330c560134446811b152a15a4225820910d9023e3ab875907da0f9c318814510b61d6c55d8033005e03bc578878115b102363ab875907da0f9c318814510b6070c019862b07c20634047888d0236046454a89c30ad2023403c807b12b629b40e783fd12362b3c3fa408d87e21d643ab875b157600cc1f383d915aa03bc0168a5112360ff48ae819e809700ec3ac875707da18d4318862b07d60f9c1f0804b020620dc04680a1028a063442d888d011e046c09d8a950c2e46242338a6d14c201ec0038761033e13948cb82432315185e04687570eb218d41f583ed0096040c41b875b157600cc528863d113a2d0457580e5162514963ae875b0c621194528864f0fd5028604687570eb218d41f583ed0096040c41b86310c560f9c1f08145031a216c44680a1002604ec047caf515b20394591408d809600ec3ac875707da188c1ec808d117e06bc04791a6811b1d643ab808d111a01dc31a83eb07da012c08188370eb62aec019863107ce051442d808f01420fc40778a5108ce1494016891b04122c8c5b180b7226d149602587570eb218d41f583ed020620dc046888d014218c4019875b157601dc1f3814510b60fc40778a5108ce023c3ae8ad904121942077c58d0a5a0bac0dc863d005e03d422287750f6e1efa050c7570eb20fb41f38631028a216c31a862b08ca15a45288a95005e046c56c408f8eb21d5c31a86310022003c23286f723aa2942046c03b0eb21d5c05088bf011a023c00340a180761d643ab83ed0c460f640d791a7011f0044050809f0a3e256a046c7570eb218d41f583ed0096040c41b80330eba188c033808d011e14444ad867b14da2a2432f80ee809b0fb431583e11065012e3ac87570eb62aec019802b009a18f431f8a511236155c029805110b620dc0db83490b1a14b4025920284131d643ab83e707c2223408d8119152a270c1fe831f039e02c2025c7570eb200cc3ad8abb009a18f4528863f1236014441b805310b6012c31a86310c76118c2ab802b00760fb431583e100ee082410787610cfa14940c6888d00f204644ad81cf1385149603b80330a5a1d643ab875b1576216c2c68349036e1d3409e877f0fb21f943578347111a1fa403d895b14da073c1fe89c3152a1b445bb434787da18ac1f0818b0246001a104c07700661d5c3ac875b1576013431e8a510c7e246c029885b0c7604ec103c7590eae1d6c8e18aba82771d643ab83ed0c560f9c1f0818d063e223408c89c2809b1d643ab875b1576013442c804d0aae04ec22f82090eae1d642928837037200ac10387d90ee603cc07a86170fc21f8c3f7875b15761d341a3891b00a6089442d858d0dee1be230bc07700661d643ab874d0c6a18ac35886b30fe219644318c14868f07dc56742078eae1d642928837009a04ec22f82090aae00ac3ad8abb00661d343c987e50d6219f43b081dd0436246c1a382068a4b013409d845f00761d643ab83ed0c6a0fac0228101110e147c044895a8a3f1d5c3ac8a6d00661d74129865f0cf6317460e878116e1082601587590eae1d6c55d803307da18d4318862b07d6186430b852d0a4a20dc536810100a2013c04e809b00ee246c42d895b111a0d1c1c388db13ad04ee026855700661d643ab874d07da18d4318862307d62d042318c2b0fe204ec358852d0a3e149441b8a8914da) (q (ReplayFast.packedGroup 6 0x1d5c01988f5117a190452748cf8c7e19044bc48c98eb21d5c46888cf0e062322465c9a31196190c4bb48d9834204ca46ac75d0eb623544ef89c90c7e272a46bc369047d23563ae875b11ae236431e88d491ff003489448f992de1c144d248eb8eb21d5c4c7898d11cf1c0c23a48db91fa23fc31e88ea917b1d6c3ab88f51231224e399868c8c331d6c3ab8618910f1d743ad898b131218f44ba487d94ee1a0453846198c3221f436f86dd12c521f63ab875b0c3200f4370899890e3007c0d080e090db0d7c11f486b84a619d2434c00f17a1218e31e890890b32a643828a9a908f15ac20c4835956a244c3218a4890671d6401e89c50e06271a40ec7090e0e00ea40dc7ed14fe1c1453e47f598b6136c61647f18e661efa3f7c48908e51fb63ac875713f627fc38189fc8fd31d6404c89f50e0627c23f0c49117111efe3ab803b13421c1c4b947a1924219fc48f47998cfe266a3cacaff04c22fba3bec757129618d4235862b09961d7449c8947123e1a043c045578e0624c20acc46b0c560f841f6818b0aae18d4265875d0eb2188c1ec837b0b821e640ac877d024a207443889f3108e27d2092c46b024a16d43ba477d8eba1d643be41598f3218d4235862b09961d6411b879513021c140ac479988d618ac31185c10eb21e6409287750b6a1dea3ccc46b0c56188c2e0863509961dfc0ac479588d604941b487748f2710c41fb4791962e098462d4781962e126462d477f925a1c2449d415988d618ac31185c10c6a132c58f8bb918c243ac130892d02b2224a3beca0d10e62844423881e824b04945d0477b925e1c144a94775963e126463044a189421dce3428683006512863ae855d0cfe25bc435870909411dc65d285b518cd1dbe5d2836918cd1d865fa820f15dd1c9e05b80b9112d1be652f8a5d0cba24ea37bc0990eba1d64529867f1272197452a46b1898219ca02fc975145a1a04514405d80be000402e461992ca44244cb46178a820bfc08145cd8a5e45fa2b9c5370bb218e22b4c7550d61149616f86ae8a3f17843964401837a06321a3c2f70519067e099812f00320d540a2417f87161c92091c00d10f9039e30e8621099503362c986050a6218e2064c3f30a461292050c01f01ad023e1c2875105b219848ca87a1011d026e0da838700f205fa047c7510b9a1b4c393404d8692163430d9117027100fe033848080770f841f3862b0c620fb43ab8759007600fc04d806b009a028442d8569011e033454a818d111a047c4e1831f00160322050c0a1019b00ec0268017013601ac01f8b77000e002c37b40a1807e1d643ab83ed0c6218ac1f08569011e0282026c03f0eb21d5c3ad8abb07da18d4318862b07d60f840478105106e06e48fa885b0692163402687ed0ef604e42b480a1831a0d1a026c7570eb218d41f583ed011e041441b803f136618ec019852d05d606e401d80b30e9a18c4315876f0fbe03cc4ab91e7005e00b432c8a511236133c2328a6d019a008c47c81d10099026e01d801f0142039c877803a811f039c01d806121e21d643ab8631007e18ac2b48a9501ce00ec03083ed0c6a0f9c0a2885b011e223408d800716c22b64011846516c610cc528408f87ce1d5c3ac8631007e18ac2b48a950eb62aec0cf86d113860fb40a2885b0246039c01d806100ee18d4003802310d211945288967011e256c41b809b0a3d067e3ab875907da0f9c318814510b600fc3158569152a039c01d83e116ee046c4468189003e469a073c03f0012003c09140a1807e1d643ab83eb07c20284073800b050e1bdc4ad8bd31632096c60740e78c5618d401f80e7098e00ec03690f10141039e01d80a1002e1d643ab83ed0c560fac1f08a6d232e0a344ad819f01ce01fc005888d2336062a09dcc5305422fb2050c7590eae1d741f6863507d60f84082883701420334339828c819b1d5c3ac8a6d12b601f40cf40a18c6a0fac1f68105007e00ec3ac875d0c6218ac1f083d9098e133c03680a1004613fc06d91ab059e10942348a6101d502863ab87590c6a149401fc03b01661d643ab80330eba1d6c3a683ed0c6a18c431583eb07ce0f8401f863b01de0334050806100d201ac036818b111a06d42008105106e0bac29685570cb2479c3f287d90ee603cc4ab807b14da04ec0a2885b005e046c52891891529155e31a862b07d60f8414684cb0795100622f864e827700ec06680a100c22bd45bb87590eae18ac03483e107da062c446806b007e03bc3ad8abb0c6a18c41f583e7020a051456c883710b600b4017807b00f2246c5288a6d12b646245eb8572819b1d643ab875b15760fb431a86310c560fac1f383e1001a0044009818d020a0c7c0a2888d106e270c42d811916ee2b64368802f152a100452840a1a1ea00ea01fc7590eae1d6c55d80330c6a18c4066813b007e18f431f8a5112364724233403f807e04ec066803b0c6a18c405080130816081e003801708cd00fe09d803b007e028400990f4807f04ec06687590eae1d6c55d80330c6a18c431e863f14a2246c2338401007e001a09dc0cd007602cc3ac87570eb62aec01983ed0c6a18c431583e100c201a4035818b111a06d4103863d0c7e294448d846700a200ac2ab8053106e216c29683490b1a03cc3b887e30efa04f408d811902762a544e183fd039e0f2a103c7590eae18ac01d806107c2) (ReplayFast.packedGroup 6 0x235463386350c4626cc28b8b4b09d223ea538c4631337003423348fb8c62188c2bd875d0eb631b462c89f3007a29cc43e8a710c7e07a447d45bd8c6a188c2878c432362188c31585bd0c6215ec6218c4f13e6266c5dc49398b4a11d201ec03d0eb61d5c49c491f804a247a516c75b0eae00cc543863d1459281e13b824e940b233426d8b3693670ccc53b49638c56188c2dd86310af628145f384db13650fb631886230af60fb41f38a07031a01cc01283330262258c0f94a77857600840fa418d8c62188c2bd83ed0c5616ec012833303ea04cc09882bb231e01bc1bc818d02dd29d631586230b761d5c4d9885909b60de462089d70e662a6a503c6310c4615ec1238bed17f2281450386ef17ed281e3ad87590eae18ac3118aa3154a1c143818a07152e29be1bc85be91bb190446e4a5991aa44c247ac3eb07b201bc47a47ed8fda207440d4a0b8e2a315240dc7590eae206a490cc2f186630ac61a88f30e6600ca47ac1710f5a0942123c8d50eb61d5c3158623048e16fc49088f4848f091c31886230af6077446a83eb07b201bc12882d513f3068400f8169025a06360c6800692df06848d74921848e23540ee83eb07b225bc16a8921132f01ac127492183ba2354123896f07b20fac16a86230c5616fc1218921090e035406982930c6215ec52881329243188c31585bf0c6215ec46a899713ae216450a8a0b01222444399892092df188c31585bf0c6215ec46a875707da18d41f0825100d601cc0328517231e265c0c5896f10b228542b887330bea2e62123c8d50eb61d5c315862306f216fc12388f5985e30cc6158c35171a30a461887330dde16cc55842478c4618ac1bc85bf060e18c42bd88d50c6a27e41238073090e093428b80d301aa04ca123c75d0eb227e433a8379060a0c1c1af88d503ba0fac1ec899711ea275c14982d5048e02440ea81e30e1e441c881871512861fd420c49f98c4618ac1bc85bf060e23540ee875d0c6a091412088f5090e13448b88415083202442158a15141627cc48488ca91eb188c31585bf0c6215ec46a875b0c6a143c4cb89d712de18644fc91d10ee623d463186ef152d27fe1ff846493fb10c44b3c55107f1235687288d517d604245ab48d58eae1d7434c82930eb6235487e865091ab18d43ab875d0d2e188c34c82c30a2201cc4b38379049e0a4c87289fd14a230ac61986310c4615ec1f583e7061227fc8e588d494a30c840f349fd8eae1d7434b8699058618d4311851100e6259c1bc824f09a227fc52889fd1416479420a4a518c6a188c28886310c5644bc4718563081527f63ab875d120e1a5a4b3c7570eba188c34c82c307da463c14990e50c6215ec4fe832103ce259a525c321147b0a4c0f348d591aa22f24b1c963000d27565ff8c0908622ff201ec75b0eae275487d803c93ab1b7437189d494771d6c3ac8a4d0e062902515c3ed0c6a0fac0818009020123ce61786a318591f3631f88f28f8f1f1c3f187cc91b71d7446d8a2b0c8618fc5144a2b8eba1d6c54086411455235646a8862947307fc0f24a378d9a265246ac6e311a9231e3ae875b118e262c31f8988946b1d6c3ab8bed17f22fec3998033135618fc468490180662a1c31f8900944f00740034a198036001a49cc93914ed285647a8c6493f3188c31585bf0c6215ec3ae875b0eae0a4c4fc89f313ae29ec53c8a7f0dba1a0463249f990fa27e463348cb8eb6232a46dc75d0eb6236a476c8ed182125963ad896511b927ce61a89f318d928165028bf8928b1d743ac8a7114ea19744a24a0b9856315c2b88c4492171d6c48549ff8c6a18c42318467225e238c89449e997ca13a45fa48cf87c20f641bd48cd93fe27a461748cb9196233c466863d1185242e48588ef921a18f447749f98eb21d5c315862314ee29d44d987050b7e0de44fc4a098eba1d644c4865d13191da63b4829f055230323b4c76917b928165f2857117d523b6603857117fd218e3ad886311d927fe27184e9184d27f609791b7026527ce2b88c4e91eb30bc2b88c4890c71d6c47a8a9d10c527a626e8c3c91db23d451c863f11d9277e507863f11bd275e4eb91eb1731275e2d985af172124463ad875700662ac431f8910906720cc40e89d693bb1d6c3ab87330dc22ac24ebc759007a20cc38289dc93a71d743ac803315561c1450649cb8e2a1c3a4e4cc21138f10c420a49c5848219d24e1c8bd0d02270c4854909917a2354340890912162fac2d98b8293871d743ac86810e0620d445d8889029a2e7202fc75d0eae017a4d9c7590eae29d453b870314dd26963ac8757147a28d43818a3a90b31d643ab8859103a282c3818a08933716c453749998ae210624b7c75d0eae31946208c4d09b616bc4b7492192422ec24cbcc4f02162ee24c2c7330e2125e65ce8c3912eb16d423a496fa1d2261a42cc7590eae2164502418da3da0fb431583e10319259e5f5810b1705242e3ae875b147e2aa4321890a91971d743ad88ca92cb18fc4f548d9803e23624b1c0470289256e543898b0d022a0243ec75d0eae21f44c2493993a61b7c53948f58eba23d2497cc4502162e72490c10b1899247e19981329237134448cc2930d39244e45e875d0eb620d438288dd142a190c4f448358eba1d6c3ac883492131d743ac81df0d02244c381890a920f134420c48f5920e2a7451b48bd8eb6))) (q (ReplayFast.packedGroup 6 0x30a66148474816302c400180aca49f13dc908524d83d2437a925c3510dfd492627b844f0849491e26e8ad8a48b0c843734ad995b21052921c42f0ade105a920c027247b124491e523f8896102291ed1f109a243a291dc42b222d48e61ad86fea46f089c37f4c95992a4664640523580221022919cff5053e3882918c54507f548be2158424a45b086419681f2a457042c78d522982123a02913c4db08e1489629c86c6a44714cc36352218d46192290fc2b5042a07c290ec1091945486e37f8650a43300940f84f5f82163d7a90bc02923e548560848e96a4270034226840aa423111c212520f88961092906c1f90391482e153823aa40f0034205520589b61062901c4db082548063778644a3fb1e3c1e751f980c644a28fbc29f03cd47d619283230f6947ce2258426a3e3124423851ef8ca6193c1ad91eb8b2a1bfa8f3c35f02d147960ff81e2a3c310ac2a5840aa3bf0a7c8eac1f903c5473e0848e62a3970fec8e4c54508e5470e14f823aa383152c2a451b78876105a8d7c1091ce9463e0098253231e46560fb81d6a32707dc0f9518f8912197c204842b0c9146260858f4ea2ff1bbc36c517189ba11c28b7c1091ce1458e2969152a2bb0ad410581f0a2b712648a4c0e50109451e12e9108a2870424746513184ba2f3288cc433082d443e299910ea22f2bac212510f85fa460a884c205039143ee0128bdca1e307dc0e450eb859207c2874c42508560fda86fc1f521b70a4c11d4f2f885630a6268842497ff0a4c350869a97bb0ccc0fa4bcd839208ec0fb829303e12ea60319118940b00445024b8d8dde1ba25c4c10b170704247324b63871e0a325abc10b1e5d2cde3b28804964f003c0ed4b238c8a1cc43508696961b004c2064afb84c212643344af98dde1b5432d86449543009c5504af1821239f2575c4d108e12b9600981da95b311c456ac42b156f12242044aa7889a007402b4aa5893211c2550c00f234d2a760848ea095371cc43724a9982163cd2502c027234d275626e841891f71abc4e887d082b308d40ac44a18b4a12823bcc2e90ef106de03888fa809b06dc02648ed831a437a401c67d14090c5e3a883168c2b1d4c30a455b8ea2156a3fbc18d13a91f8e0c688ec8a4b1d5429246f5801a1bd2064c5cb019105fe3a8817e8fb706348ef47d98eaa47823eac1b5239d1f4e1a9915a82fb06d40be417b836a05ea39fc74f0e7d1cf63a7873c81eb06e407a40f1837203c2356c7550d591ace3aa86b2827b06dc09e4139836e04e2392c7510e491abe3aa86ae8f7b1f643de478f8fb21e3a3e1c7e30f851e6e3f1879a8f831fdc3e047a98fee1ea2086c8030219186e3ed861a8fa31f5430d47cf8fa6186a3d9c7d10c351ec63e7861a879f1ecc1e747778f620f3a086c777021906660d98198833706cc0cd419d83660672079c1b901e517362ff85cc8a3f1d6428f4a978026102a4abc1b912ad2a563aa91e682c306ec0b04a9386a6464a544c00f22912a163b99146820b070408240ff838203fa07ec1c101f9040e0e08102831306f40c44101838204020c3c1bd030d062e0de818a8d931d7436446c78eba1b1a362c75d0d891b0e3ae86c294fb1d5486d4145837e0512380c75b0e011bfe3ad86fe8dfb1d6c37e41af837606ba3a5c7570e951d263ab87488e8f1d5c3a347458eae1d12397c7590e5d1cb63ac872c8e571d643954a0780ca281a30bc1c10c2d29d6039848694b306345ff49ff89a21a6a3dac3cf0c3645bc3da49f983f627ce12e81c893bb077c0e447ab8f560f3a3dbc3cf0f6e1ed247ac1a101b123562d2896e90fb142c011842890e3018407b80aa90b307ec0f2451980d221c2289c5af08e90b5e28c86210a250b4616883d505ad20a624883f68f3f1d646338bd118b6307c6318b730e2a156418a89b8863320a418c403d8c4618d428b8c65168a233401e45bd8ad62362123c8030f3d063646a86350c46091c0c680731366145c42c418d831a091e46a86350c56188c1f583d9048e01cc2de851705aa21f22dec9f9048f16f45f288d5186a30bc61987330c62188c2bd8c290eae18d4315850f184e16ec2d78a9b14fe27743b9824703ee0782123cacf048d216624182470eba1d6c01289fe8b7b091c42c8a610c4618d446a85bd0a2e18ac1f583e1031a01cc24184870b7e0de412788f50522028c4e648f58eba1d6c31a8631095e193c414846490b316f446a83d907d60b5431186350a2e18ac42c807310fb121c537825090b316f446a83d907d60b5431186350a2e18c42bd885918ce27cc502887c90b323d442c45bd8b7a27e603586310c4615ec123875d0eb618ac52c806b06f227e252cc5bf090a007c4ffcacf000e193c31a8631239227fa2dec9b30c56188c2dd88d510b223d42de896386f225ba47ac62b0c4616ec31a88d50a1e18c42bd896311ea29d2490cc410ae230da47ac92111ea1fb44eb877309b6079c4ee8c4092430d7c1bc89d70e221ccc86e8c4090b318ac31185bb0c6215ec46a8c67142a21641bc8a5887db094c127424787da30a446a8c2f0c6a188c61a8c3312421ccc1238517166a29f40398483091212bc60a83fb0aa62d8a53ecc3518521d5c3158623184e16ec46685af14fd091e1f6824713662f92221c06b088529ee0378a7986f20942539c07304a123ee243816501c10fb612383ed17f6) (q (ReplayFast.packedGroup 6 0x43b18c5311da18d431180910a1e06345a288cd0d56006c3b4888722be231a355cb4518a630bc31a863107d6119c5778103081210ec260882501ca2c5a30ac76302ce314c47686350c460244287863107d60f9c30a8b45119a001c006801308ce08cc46d46158ec623b431a86230122143c3188615221a004426084670811185631a87630c46024428780db07d644cc082416782ce1dcc26d8381a5a22962152c20f2595059e30a81670533105452c416782ce0a8431a87630c4602442878a850c62185402f846711da1d6c3ab8299259604ec5fd88e712010a661538299054a18d43b186230122143c542802b07e2063432c875700a2014c1c088e7006620ac355852d00ee130407980990eda17443e084a48d571d6c3ab874d0c560f840198a87105621440dc852d01e60d244e083cf0716100443f438185420a9c015875707d60f8496e8b4b17f61a04886820f163e0a1c5ec825b1295059e47686350c621d8c31180910a1e185402f8467001a00ac0c6875d0eb61d643ab874d131e26244c6898b0f7a231c355915f00a2014c40b884503720d242c681670fbe25ac1c083a70f5d1f7e4368c1282cf1d644c68757131e0f841ec87050e0625ac4c3837b02ce001a3dec18d0f79185604886350ec6188c287818d08564b5c26d8615110e1ef69688c088c2b4b5c26d88ed07e218d43b186230122143c0c692df181204ec1538b41004207c4971818d18120a641528ac9150a19643ad87570e9a18c41f385290d021f6454387e50fce1f743ef85890f7a47748b684450c2a00ac4db9191028a252c428838906921eda971cc5900664b863998c56a5bf18d43b186230122143c54292d709b610ac0c691db087628b434088e725bb1d741f583e118262bcc15382a116962fec886820f163e0a1c5ec825b128d4b662448470a5af10ac31a87630c4602442878c2b25ae4b6451652db8dde30ca96ccc350e6630ca96bca590ee64b463ae875925b1268e3b9875d0eb61d5c4d1867f135523b6318863508c61d8c31180910a1e4b4402f87f70fd61d743ac92d7221a23b496cc86b047523b6318863508c61d8c31180910a1e4b4402f87f70c560a9c4768b2f08622d0296bc63501221d743ac862b25ab131c33952d3986a30942188c5891db18c431a84630ec6188c048850f25a230ac8ed805f0fee1fac0c682a711da2cd4107910d00954b460488763183e30f46178c5308624b445e883f70eba1d6424484930cf60a0c58b52d18ec624943ae875910d60722025c75d0eb218d431583eb07c2012a492c1fb040a07dc5fa92cb15dd1e8689d87a1124944ee3b9875d0eae251c340894a918b019c25b8482812325a404886310c6a44bc23187630eba1d6433a867304a6122425b88c52276017c3f592cb11da2e72965c01b03e1476e465877311b523161f0818d07d60a1c12986310c6a118c46287eb00be25de1fb8c1e80bf1d743ab805f0ee625dc33f897a918b231489dcc1f185e1e4c62948c5841e07dc0c688c518122fb409d81e2918b083c0fb88c50ee62e760c6823b17fa1fdc1fb4969a25e06343ae875b0eb218d431883eb07c2193c33a86730ca2119425b8225050d230e12d81c8812344bc46186230c6a1d8c28b806d031a1d743ac83eb07c219d433984b7050e07440488006918b231452c87db0475231620a88ed0862078c5ef409180420242461d2cb0c4618d43b1851700da13440c6863108c64b440f889692276476c604813b118a230c5ce87eaa3b718c431a84630eba232c45e88ed0d0223c289dcc1f185e271c6294969831a188c31a87630a2e4b448cb92cb12d201b45cec4b70eba1d641f583e1227619d24b4c18d03e218c431a846300da1d8c3ae87590fd619d433987d701ae06844b483f717bd25a696791db119e30245ce8c5902760da44b452d18c6a188c3b1801f0a2d476e46581ff23b54b3e5778c5303fe2fd2966c75d0eb219ec1f583d92356120c12182d2a59712248cb52c985e2040443b8102879b06e43e887cf15c61e2c07983cd02794b1e0028003020203fc17d805aa58b004c20452c387360a32960c2f30d8d4afe01481f4a57b0b44169802905de07ca95dc3c3035d4ae60298359028910862cc859108412cce3518666965f2cbc59986388c8f1bbc32352b78856194a95ac0e101b24ace1788104a56315c490252018d464802957c12b255b165c0a252ab866607ca954c56f23e94a9e14f9286a54b098411e52a384a6076c18584890cc24a86206854b0db546561299194a53f0bd4146529d872a0bb41f7529b841e075a94cc56b0dc92c466a985591b792c3e5888b0f07dd2e665cc8b9507dd4a5e0848d58a52b1bbc32552938aa21b6a948c6ef0dad4a3e87e81d6a50f43f4943528d8026498417e8409251714e48c15289889a08c2943c1d7250b094c11d52838212353a940c5511d4949fe24c84911afd49f617c86c6a35f042c8d7527b8256165c2bd5279887e192293bc1071de549d6129823ca4e704246e952718212376a937c571082d49b60848dd4a4d714cc2125269842207c2933c43f105149961a98230a4c713442b58422a4c3004c36582fd05f2075a92fc1091d9149760848e98a1df003c877525b8ab243b292cc1091d45495e1308084a4ab089422a8652a4a709848a4522fa45e1912928c02900463822903c45f240d) (ReplayFast.packedGroup 6 0x1d6433a867301221d8c31a86310c56188c42291d717be09dc15484c7165e01cc27f802310fd211646481670eb21d7433980910eb61d5c3158623095e03bc2dd884517f22fb45f38bfb17d61bbc39985af1561211604880ef02ce1efc15087590eba19cc25788450eba1d6433a8253180209cc88381c9178921163ac875d108a19ca464c7590eba19cc2508c21095e30fc422c1670f7e1dcc96c40c587d60f9c54b80c508151efe04886150eb61d5c42289ab0066128404883eb07ce1efc61180ef1196315a3dfc84509421d643ae86730122232425780ef0f7d232e31f863d11a24a244bd47bf8eae18ac31185bb13421efc4d78c4a8f7f1d6c3ab89ab00761b3c377896118b20c143df48c98eb61d5c4d5803b0c6218ac610855f146d211625081670eb21d743398489012221146128c6d18d612bc0778c4318b21bbc4d18470908b059c44384a10eb21d74339862b0c461ccc61184af188216ec2d790f6902b1c144cf44a18122009c25047ed8f32473462547998aa215645b644a18eb21d743398845096e059c33a80910c560f84250847708f213fc3cc827304a229e4183830503164afc40a8acf0fda23241ec8623035e232c1548bed13862fea465cb4b12122d02464c3d90c4606bc8ec4815a57e1d743ad83eb07ce08ac8bc84550c9d1fb631583f10c62157c3ad8759159e28d43f68815110e1544463c99113261b3c4ae4887989a1ccc627481598d6440c46447ed8eae00ec4b088d1132a1b4c88147998122211425084ff0eb21d7433984790c560fc4318855f096e059c33a87570c6a0fac1f08287000e07440058acf03e211a43cc88cb18b2315c40a873313291e661f583e707c20f648a287db17b5157660987331821128631583f10c62157c3ac875d0ce6211425b816707c20f6443f807100da01cc23d818b06f612843f68c4f182631ac5a58551054e260a250c75d0ee612843cc855c90ff188c3188091084a1d643ae8673096e19d431a862b07d60f8424380070b7e29e4143885183a2002c5678468908b0fc43ae87590cea19cc31a862b098e028c8ff483396f61ccc5bc480f88f2001a3ebd2e118b1059e3b18167187a44bc60f8c630eb21d7433984890f0b3124356c55107f5059e3b18acd012219643ad87570e9a18ac311846b02ce0c8495f8bf518ca319c63183230b7631242d783250f0a00cc01d89a115620b7c38c86ef0f6e1f9c356478586461b7c1d6875d0eb61d643a6899d155e2aa40ef82df0e321edc3f385250d5a14a4325416782ce024430ac333257d059e30a8091004e1d8c5a287590eba19cc33a88e10c6a11ac311851504a6024431583eb07ce10940b38785162e131c3eb844d224e2bbc11892cf0ed2039440747858eba1d6433986350c6213043c284688c2b11ac30a882b89a220963ae875910374b6433947d781de314c5e8892503911e163ac875d0ce612240488763085611344bb46158122008c3ae87590cea19cc21284290c2a4afc0f8812900a21f5a094c12901bd18560488023085210943ac875d0ce61d8c31a83eb02ce1854260844d020a036c06f806b00d2233c3c28c67025220ca30ac6350c6218ac234910d098d059e3ae87590cea19cc31a862b07d60f9c56780ef08aa131c141822881231d8c31a86230122143c0b38615185e1ac45a28c490a3244aa358c8cd226d18560b3875d012218d43b186230a1e06343ac83eb07c21854358881b14c20a1c33d87610912489c52c8bbf04b62c2a40dc1670eba1d6c32786150ca207dc215881b082a1d8c0b3875d0eb619440fb86150122206c31a86230a1e1e8240dc77309b6078c5f2481789c6136c59a47db854e0a8459447a18fb623ac61a46b18eb61d740b386510c9e024431a87630c46143c0c686b1102e0894886881b228a1e841c0481b82ce1d743ad864f0ca21ac440b86350ec6188c048850f221a06341f583e707c20f645ed8b29054e4b4240bc75d0eb218d431883eb07ce119411484c1050619ea358c75d02ce1d6435883188fbf00945d4461587c2063404881670c2a0fac8da8287184e1d6c3ae864f085618d43b186230a1e1e845f383190f5e200c20a47af804244f23d0c75b0eba19441f583e703ba44dc114910d10051d863ae87570f4118560c68c010eb61d7432881f714c22f9c1e6c2a103c5059e04886350ec6188c287818d0eba1d641f583e102ce300461e83cd0cea094c1438615054a2f9c355c2a1047518566138c390c6a18c457384670876017a1e6c8ed0eba1d6435841678ec6059c629818d11da18d431180910a1e18540018005079a2d1446686ab0f5e2ea43b092cb0ed2231a3b0c763005606343b047bd84b62f323b0cc0d0eba1d641f583e10cea0a1c95387608f5f1d743ac86b100e90f3630a80050ec6059c6298c2f031a303447686350c460244287875b0eb21d3431583e1016644f40348b1703162e943d7802b0f7a1f7c0288053119e319c3b8876f0b82206c4398a0f1422212440f84d909a617540ba858d07991f7e606875d0eb618ac31188cf0ee21dbc2e089df14191f06244867a8f7b02440c68763181a1d743ad862b0c46233c3b8876f0b822834507863d13cd1ebe3b1816700d200140c68c53185e18d431883eb07ce119c577843b0f5e2f7411847af98a630343ae81f1259e233c478876f12c918560b38615003e))))) (q (q (q (ReplayFast.packedGroup 6 0x310c339867504ee090426387ed117a1f04489870511b90e063ae87590cea094c0b180eb1802436c04840eb81d620ac1c0481b83f6078a3e0c42b0eb61d6441a86410c7a245a1c0c04b085602448d5812792ca1092075c09105260e0440d818d113a46ac1ff804b0856058c07591d10822136c218843b183e2bbc4c884c1001a02441f583d9031a22748d582d30042012c215875d0eb20f8433a8287041e248402d812710c503ae04882930eba1d643e0881b113a06341ff804b08561d743ac83eb07c21fdc6048991098210ec57088db041e03aa44ec16310a318d4311850f23a6144240dc18d01220fac1ec88f1059d0ffe025842b1139012e048875d0eb61d641f583e107b2012c40d80ef0c9e063433a867309820ffc1438a61059e0b348d580d301a2001a422c3150395206e048875d0eb2211440d82430ce9206e40d816318722144478c82b235521ae26892d890a3206c422809107d60f641698069125d21160b1881b187221140c6899d11e23022422c04b012221148d58965084a263c00348459036465c24484d102c611c461c482584b64662025c0910c6a18c4412886b133e4684428898709a246ac2148425108a11a4003809107d60f64169816300c20304025820f1242049c02a499f903621ac4c3899d82c613448d591d0930f206c412886b1812058c4788c3890d7209404883eb07b221ac18c82cf2356465c268848907ee44dc60a486ba32e12243ad875d0ca20244412885103d246843ac83f717fa21ac86f482582c61d743ac86350c5646d43398277098d1fb6893818d02c6024431a862307d60f9c115823321ca0aec0f5844d10491e663f68c210f3230642aa8b60922318d43188a7091bf18ac31185ba904b1454212481b91be1d743ac88252356134440d490f83f60722478c09105261d743ac87c18f8211c2412c90f104a18ac0b186230b76237c048829307d60f646338911182623c41694911904a31b463586ef01220634893896517b2192c0fb81fb25562fea478c8f1047e16c41af896f1771243e4128c4e91bf20940b18c42904b261c412461391be184a428c0910eba1d5c1f583d9059e0b342858696908b058c8d18850904b21140b180910eba1d6431a862b104a06344878a07236a090c48892d5131f0ffc8cb4911a2e6001c8d589648c27184c40e8910921f02443ae87591389239600e872291bf1d743ad875911be20743818a17143618fc47248df8eb2274c4c1863f121e1c1446f49838eb61d644b4caaf0e0a283a412c8451822303c3ae875712d21ccc606869709a2058c4128c0092d31bbc048875d0eae0fac1ec86e70c960c840fb89210d2e13444b482cd0a160a624b4c7570eba1a5c0b180910c6a188c16481f3083a1442490c3eb07b20b4c167802103e521164c7898302c602443ae875b0eb21d5c4228921182e310460086ef149a293c38289eb0482257433d4921908a263c4c1863b0eb61d5c4908bfd1846449c3778a4f0e66307c32590e5220a2f7a490c845131e260c1f583e707c20f644908c110dde25a2490c98302c61d6c3ac87570c56188c49086ef149a293c3828a3b13d60de42e049218eba1d641fb8489092619ec13b8b1a908b24840488235234210942688845131e260c0b18c1718821bbc5188b64931f1d743ac898f0cea264426086310c560fac1f082870ac62a5a4c8c75d0eb20fac1f0867b258a102400882869307058c61f8983181e26443f79196932302443ae8759138a262a2aec55d1819262e40e87590eae262a4c7c16301221d643ab862b0c4646d412085bb131e20744c5498f8eb21d5c4f38a450e0a290a4c5c9ef0e0627b2490c1630c6218ac311898b130616ec2bd89a51242309a4c5c6310c56188c2dd857b0fc626924c3c09105264b424c1c09105261d743ac823b047e094c40e87ef0cf525a65188b5e92c31d743ab83eb07b20b3c16685050d2d058e897816312d20244149875d0eb219cc33a848904a62e720b1d12f01220a4c3ae875902c625848938675250a2ff24b0d12f02c625845de875d0eb219d4129919916c11e1637786e482c702444b58965225e18d431883eb07b21e1489382d3059e01b427f8a61084a058c234478592c21e143ae87590cea094c339848913061ab45e549838eb61d643ab83fb039a154436886d3110e2aea3c2c96b0eb21d7433984890f0a25824bbc4ff118925ae3ae875709fa1a5a4b0cc6b012225ac4b084fd18c61344149889318d125868978c2112d230c462a843112c2465a4b5c091235625dc0028965090612244b54977a35644bc610809107d60f644bb82d3259a063424490e892f7094c0e44977a25e30840368483091243a44b5d12f184225a4618879318a925961f583d9004600a416a4961a25e30844aec48907ed256e15481e2918f1d6c3ac88c6929715442a44925803a109a484c27700ca0932480cc4502122dba47cc49308e123c63ae875908ea11cc3b987c091db08fc3b984748f831f0411d48e18eba1d6447c48158eb2274c340881512d91f0612987c091a301a40d080d69197014408148518eba1d6431a86310c56131c02588510cf523260228104902b1a0440a487f93461d743ad875712b521163ae875908e211d4244881d24ea19ea0b3c81d04790246048861502cd1efe0098006894301cc183825082cf1efc25081670eba) (q (ReplayFast.packedGroup 6 0x57408787750c7618d431184d10a224b640b1c061002218d431882070811057609b810f11ce1dd40c691ab09a211c424c8b1f09322c040258167231e1cda09bc15d11ce1dd403f804b0c6a18ac311850f026e132c0b188bb09322c2a0b1c18d07d60f84025828d0c761d7431a8631070e136c37b8163092a119a1c3c3eb07c2012c146875b0eb21d3458b8781181a2b3423882610132134c26c89410de224fa09bc6350c46143c0ae810f0eea239c03f863b0eba1d6c3ac87570e9a18c403b80110c7a119c1c384090a961224379816315de2b3423884d309ba136438e8721149e293438a865d0e3e24dc052809d10f2209c4ab876b0eda2b8c40091550fa21cf43ea81370ade163a390c6ef18c91c763ae875b0eb21d340198a49148e1bc638a871f0dde1bc459b873c8de7012c3ae875911e629244318a288c7b0634025875d07d60f6441a86f314b223cc617863d166a0b4c27187348de700ac24a871d0829125624a848d00961d743ad87590e9a0fac1f086a309b600cc5408a830de61bc433086cf0e42251c4da8289039e23f48bd920305b60ec43f085f315861ed245dc04b0eba1d644798a6514a6218e38a91b0906b20d4617847109c618f459a48358056489c238871d89ba1c720aec77502ba18ec31a8631106a119c4888775031a303c618810f11ce1d743ac86230912126458c88630a1e318c35184db150619843f0917a90c70634618867d248e2d1c03080f70156094c4318c6a906b043c3ba88e702ba122424c840900222c620aec15d1861058e35184db145105763ae875708e2134426d869718c5043e3ba88e700fe18ec025875d0c6a18c431584c508c6043c610849114421a8c41a8c62821f18d4315804b098a18c431d8463031a043c24888bb17fa058c11e881d02b922ee3ae87591175043e025875d0eb61d641f583e114422894511889d0d9e18fc49a810f1361239e03f88e711d3012c4a148e78096105c61648dda33e1392460c491113922ee32f8661149122763ae87591442197451247e180960fac1f0829322760a2414682a5221a1f6a087c10f11d11dd603f877509a231040258c3b0eba1d5c34b8c3d0d4619143778c3e8eeb01fc3ba44138dba104a3bac415184d01fe3f0807f0856310c3ba847109a246ac8d840c58eba1d5c21280c52342222634e8c668fc310ac03f87751886009c88b47759886012c630848902ba48d43ba47b38052109a3d8c271001e075a3b3c76916891d8e02583eb07ce0f841ec8c610f4609746094737a3721cdc5dd826115f91cde12e826316011cd615389888e3b2d1431e8aee8e374b6c618463d802e44f221ec00b2535031631d80c5084a46848ed422b98ba1bbc62f40c587d60f9c0624163892208ec23a81630ee6307a0aecc4309223092062c425003a46fa03fc0c5006610f403f87030e2a05741154589804610921c3c04b0c6a18ac20584050022132a115c473187d057603f80c500661c0c3ae875b045601fc21e866109121c5406280330e0610ac31d875d0c56188c1f083d90c860e1c0ae81470b82274c4a8837b04821d8c4f1819b8e66318a0aec43d0c7610ac062848900fe198432183870066057439a89e282bb10f431d842b018a122403f86610c860e1c2d5863d0b12148c38d874d0f6605748aa819a8c7b2b142488ac68b571f845c8438780961d7420488e3070223020cdc62b0c4610ac062843d006601fc381871b0e3a190c2dd84890c761d744858881070205f424e8499182d057621e807f0e3616243a685230f622af43218489018a00cc381842b0c761d7431586230b76242c4e9838102ba278c4598737033501fe21e80c500661d743ad87590e9a18ac3118ab50b1216ec555881d0bda275c50b81470cc6199429185c700fe22240ae85ab117501fe0da838700fe45aa2d5c1b3076629aa294c7670c3510f6062804b0eba1d6461d843d11be236c555443d809630ec06280330c56188c38181271816311c2dd89d306f246a2115c62b0c4616ec55441278e061c14025875d0eae239c26888ed047e246462d40c5812210ac320863d018a08ac025889d18162b2c294874d024e12242e888dd18b6059c17286af0fca23c46168913183a10fc21e8aed0eca00742d58c289227012c9628409002246e2478c42b009610c421d8c1d226a2bb246ec04b0c6a188c33e88dd0fea143c4738a2c91bb19f402583ff08ea236e2d78c46824f012c23887ed09a2316c09387f4913b1a8c32e871510c7303c0b38c62845708ac351865b031a20d4632886310ff009c21248638c6a188c268851508de008c3819299084d20d657591aa8457063402586350c4608ac62d81270a2a008c213856b18be20ae39986e4824f049c43f43ff89a2049c4d1422b80961d8c872829303c62fba062c0910c7a10ac31d804b0eb61d6431a862b0c461f0411583ff0cbe29a426280c50a9616ec55785af0daa312a3f6c75d0eae11c423984d1103a450434e43ff8c7a0ffc048422b84560ffe025875b0eb218ac3118c470b7616bc557422b8c761a8c334848909221264115838181d61022115c7590eb6256460f8b0904562ff40b3c16702c508ae1f583e704e2439411541638eba1d5c11d891b08e9043e0e7828881d70fac1f3810e812330dc0848b6480971d743ac86350c5602440b1804b08560ffc0758c390702) (ReplayFast.packedGroup 6 0x1c86358818d07c20fac0258289021e1d743ab872109a21a748e84721807a043c0258c51031a30240ee80910eba1d5c390813b8d3204ea390d0f908e11ac601e81dd021e063404883eb07b20b3c358876118121c840b38c588ec3012c3ae875b0ca244dc0fb8c2d14b227cc5df46b1807a07741f5818d07b223f4167441f89a21a5a0c5c75d0eb60fac1f386510c9e0144114405f807a063404886350c4614448d5805f0316107c52c86b11655107e0c681dd07d60f64166804b0eba1d6420f9137131a1d9c616418b8122205c4668b4480bf063431a86230a22043c04891d100bd056603480390eba1d6c31a86310ca2193c11287bf08c900f601e87750eb61d743b4865103ee2fec53081c917b100f63ba875d0eb61da432786510c6a188c01e85110a1e063401c804b07d60f840ac8a6106320b2447b8289227a234402586350c56132c04887590c460f841ec837b0b82062c1e5877f024a1dea0acc75d0eb61da432786510c6a188c01e8511031a00e4048804b0c620fac1f383e107b22f6c3b0822511ee119489e8013000e0a3406780d100d205623bac7690c6a188c01e8511031a00e4048804b07d60f9c1f083d90eea2f6c3ca90ef0ec11dd60c6804b14c20c6489e87368ed300f4087885117d912360258c510072024424884990faa306a01ec10f091a2fb43ba803d0ed1017e629804b18a230241f583d916820b4c153805e8ed3012c0878c51012247c460d403d8eea00f4025810f18a20634048875d0eb20fac1f08769051225244a3865b08e11dd60878c2b01221d743ab91d109ba1a741648b408ed3063401c804b07d60f841ec80130ed24a6c152828d227a1dd23b4c013021e30ac01c8091009618d4318862b08ce102424484cb227a45c45a0403d8096043c628818d181200e41f583d904a61c841308b13001e4a6c3b4913d007a1dd68d582d28ed318d431884670096043c62880910c56131460d87eb118112362468be500962fbc1ec83eb031a02443ba82cd1652139426e876900bd1dd6246809100962fbc3ba849915fe1d6c3ae86510ec2089431a864f0c62119401c913c8eeb12345f2809108e2136c8d58bf48ec3012c5f7875d0eb6193c215865107d60f9c114845f10522f7a246d1ab031a0f841f5804b14c20a243ae875b0c9e10ac328803901221f6c24687f510061dd412e924d0ec1200e246804b01221fd43ae875b0c9e10ac53087db0ca207dc401448d8eba1d6c327842b14c21f6c025865103ee123462d880393e62f42246c0910eba1d6c327842b0fb6012c24684151859123618c83f114c206341f083eb00960a24238847509321234401881d0ec644ec11d4803847e08f416c8a8504ba459a3edc091031a296460687a789b6105201cc027003e00e452c818d0eb61d743ed86510c6a188c28887a71656139435847db8072009c0c6810f181100e6013801f0071017e3ae87590ece263201cc05f0072094c11a83eb07b20b34272841f04751d9e238865b1311017e11a83e107d6012c01c8289012218d4318802900360084530810f1856119c5a08c5109ba11c42448491258a306a01ec10f185602445a084dd0c6a18c423386230a221394629805f25b24b143f54039804a00e43ae875b007a1d9a38fc04b0e3d00f6013800103ae08d400f83eb07b20b3401c804b0c6a188c1f3851109ca107c00c8231007a30b459a88cd141100f600f823507d60f6416684e5007a28544019136807b00043ed81d703ee00f23edc0390eba1d6c3b3c027021e218c4f28720883f08d43ed8766807b08d400f83eb07b20b3401c8001000a0244025875d0eb61d5c31a862b07ce075c01e801d020608c432780ef1012107c262869d015621e43c88795054225f201ec00103ae08d400f83eb07b20b34048804b021e139401e822516823144615813b21f245c201ec235003e0fac1ec82cd09ca18d431185110002075c1f3823111ba242c01e86198642079201ec23507d60f6416684e5012200f415086189217012c5f78b2913d2251246ec6310c4615ea431c75d0eb60fac1f38721045219423bec04b18be098458d46198eba1d5c30c8c33226e134434e911a8073007c013823511ba18d43118511021e0004002809100960fac1ec886305a62d1462988cd00721df496c80aa91fb13448d548f580d223d247bc6350c6201448ac913d08c92216508814b110923ce0378170917b0fac1f38009234608cc45e48f18fe6298a476c7590132297c38287e891cf197c3bd48bb8b6a11ca37cc75d0eb21be243cc3eb07ce0f841ec887909322c142488879809630742498b1490e30ccc09548638c6a188c1f583d90a2a0b4c3b04835801221c2413c1eb059d200636781ca8fe71d6c3ac8a690cba24fa3f0c06b04991f5689e8b128f0344c45fe4775978a136c5df476d805207ca39ec75d0eb61d6453288f70c7e29a239ac64103911c8602587f318a11c7e62f825d17a91c760848b768aaf012c3ac83eb07c20f64242807100ce01cc1bd828d0ef620742ab46f798ae1a8c33246f38066196c01d46f1806600ec3518a0a8c7b08d40a387570c56188c1f083d90b660da42df837b1426274c340823e8b1f005c8cd456f8e06228a24ac073049d0e1e11a804b0ec60da45d0825d16fd081e03384b10905057632f865d13e904de2678484821f1d743ab81370d2e))) (q (ReplayFast.packedGroup 6 0x93c126829322f613445378486807300e45bd80390212313a092c75d0eb623c2075c0ef01d5048643d88a7029627c205bc85d112a054c4484091816e11c202fc1f70c9500e6048804b024e00e4623803d8b5e11ca01cc04b007a017c07781270eba1d6c32881f7012200e4315862310f204842e091a7001e2f3c4d381ca82430244025812711b6012c02f81270eba1d6c090865103ee04945308bcf18be012c3ad87570e6600ec558880118b9049601e805f0eba1d6c32784550ca20fac1f38229024a049e090867d0c6a18ac025803d00be03bc262875d0eb6193c22a83eb07ce1944048862307b208ac0ac822902ba21e400785bb031616bc0938271059e059c40a415d82b2048431a862b009600f402f80ef098a188c0d985bb02b906ce0ac81210c6a18ac025803d00be03bc262822b0e761ce433e875d0eb6193c04887590e9a0fac1ec85a70b6a1c0c5328a690d021a9433f898114aa0b5406a841b016622a452d81b3033a1604294415d845619f43ae83eb07b229740ae8681059e25fa0acc1210c6a18ac025803d00be03bc262822b0e660562115c6f30131056602f8a610c6a18ac025803d01de131431183eb07c2056411582890b76049e3ae8759024e24ec4a9865b12a108ae0ac805f024218d4315804b007a03bc26288df13c605763ae80990df223b452e82410d0225fa0acc03d00be03bc3ae875b0c9e10ac04885af10523062093c2530eba1d6487386f882431d6c3ae805f0ca20fac327803d08aa0f9c0ac8229024203bc01c8127183e2ef4872878082b3017c53081210c6a18ac025803d01de13143ae875b0c9e115432880910eb218c4311812718421c542dd855f183216bc52f8aab155e2a3432f86d112a62a4c4de41278122017c3ae875b0c9e10ac41481218096048462d4125838602440258c470b5e18ac31185bb007a017c0778c1d0c6a13143ae863b0eb21d5c3188c5d0abe154452b8a8f151a2a2c249848b10f21c1418b800f1402253413881668243012c62380910b5e23f423a407f8026075a02fc9010242017c025807f024a049c605412580fe048402f8091024e301c2d7803d007202440ac854b08e61224248840d17f901fe03f81210c56188c2dd8091009618d41f583e7002200240078125117a131411985af0e06062c39e412780720822090c0910242049c0ae8091009600f401c815918ba15545b8415d812200f401c84730932056458c855515e9049e02583eb07ce0f841ec8c47222a2c3a090c04b0c6a18ac26580910eba1d641f583e707c20f642d78c45188e2c3c24c80990e062994351847111fa312202fc05f024208d42d2881d00fe00f401c83eb07ce049c11f823d0526094c0ae801102ce184c4c5844d046608c40ed830303e9057602f8121009618d431584cb007a1f2c11583eb020a08d41f0828d0e6e004c0ae84010795057611a83eb07c2012c146873703b618d431584cb103a1c0c182804b0eba1d644108a1700fa057458a422b846a0fac1f0804b051a20742d2875b0eb20f9c04c87e90e061cf4534894101d608cc0ed83010efa1b7c4e741278242024411a804b0eba1d6431a862b07d60f84262812710f20a3404c870312822994238867f0fda1e42093c6350c56012c26282350242169440e80910b6a00e4093800f02ce1fa48d385ab1741062e0258c4709223062093c6350c56012c262823500be048440e80910b6a01fc3ac83eb07ce0f84144823d024e07dc11986490012059c4c5815d00a246920b3c0390455049e11a805f0242169403f80390eba1d641f083d90c260dec0318007234622f451d87030f9a2922090c62b0c4616ec048847300be00e411a8091024221e403f81250456274c8d382df024e1a8c248865f02ce307a093c0910096062c09342df80961d5c3798a1303170da45d041258eba1d6c1f583e7234600240078a41147e08cc31f88ee824308d401e804b0c6a18ac1f583e1024a12243e58121051a041416f835f021e10040c583ca85bf0fac31a803d024a12243e58121020a08d41f0804b051a1d6431589d308020f2c473818a82430494244801102421032115c3e107b2469c1bd418b80be0244025812706be08ac4c14127824e1c3a0acc5490ad610a409dc4d108e9043e11e86610e1d017e048803d0072012c628805f09a210a42b591c7021e04ec244849916260044206854b0a92311209dd1c7024b11cc048410fa38e012c628809121fe306a02fc04b18a2024401c847112f2124424c8c1b17522c4a01ec75d0eae0634087803d03ba0494604805f052604ea02fc10f024a31640c6803d03ba024431a862307d60f6402f850f059e4744475405f8122043c0c681251812316402f848d0fd9049601e81dd031a1d743ab83eb07b20564167841f02490566315862300be062c0ac85c1007a0634467863503ba024416f867d0a1e1ac489b87a08d6319f43b991b10fe2446a16fc62b0c46017c0c581590b820634467875d0122012c3ac8757024a134434e877118b6319c606876f13a6284432d8472824b024402f818b02b21d743ad864f0c6a18c4328822508ca00e4025847108ea44f4092418b831a0f841f5804b051200f40ee810f01221d743ad86350c560f9c05986b10e421944327818b045200ac22f84c5106a21e439b891d1022026449e82df0d0214b42b489db01e5) (q (ReplayFast.packedGroup 6 0x264093835f01d600ec019804b18ba303c32e823c824f0314075803b014600cc02580990eba1d6c0938c5d181e1974378865103ee08ec1508bf714c207245e94127818a03ac01d80a3024e012c04c803907d60f6438a8c0b06d22e840388c5f026e056416782d30042063462886ef112620ac268856b085223a20c6c04b0eba1d6c3288a6103ee07a45e781638612057618581ca82b30314075803b0146012c38a80390eba1d6c3ab86310c5626ac36686ef1126265462884d10abe193c1fe8482826f03ac01d80c50e2a012c04c81591815028e02580a318b5049e075803b00660264062804b0eae0fac1f083d9024e3174607865d0de224cc1448a61059e2fdc1508972824f1d6c3ab80eb143a00ec318862b0d9a158c5014125891203be268848281d703ac062804b013200e43ae875b0aba049462d8c65024e04dc38a80ef0dde16942d98c53174a193c038842b090e12142688489082619a4617825d0f2221a48b94127824a318c092804b18b603ac06287150daa15545b940ef8eba1d6c36e86ef18a6193c4a5842b183e105c0778c2e824b03143998c69009603143998c5f0132157407580390eba1d641f583d90e2a18f45d8807102ba0d7c0928163031a255438f877d046e003c0938007104e075a0c6c04b18be02643ae875b07d60f84129828923f61bda0b1c04b18be031438a86310c56158c0cd412581321574062815d06c20d7c07587330096317c38a873b0e721d743ad875907d60f8434086a50d4e049432881f702c60c2419081e117f229840f482890e3e248a0b1c04b18be031438a803915a202643ac874d07d60f8418583030db61b5c2a58587223a153c3da912d067a0a343be892882bb012c062873318be1c5404c855d0eba1d641f583d902ba0c1450b868102c60b3c4b8415d81d602642ae80c50e6600e431e8bb100e2012c62f871502ba06343ad875907d60f640cd868102c60b3c4af88c70da226a20cdc75d0eb61d6455a89bf0da22a420c6c75d0eb6193c0258c5f018a00e4318862b0abe0ff424285a51395057602580c50e66317c3ae8759024a1bdc50b82530e3e1df41828b26826f066c63441258d461f5a075c1b3007603140258c470e2a312a051c71518c5026601c807307d60f6404c818d024a028c16a824d0c56188c53c85bf01d61212051c03900e60634315862309fe008c53a84830b7e001c1bc80a3092903ae05191e2813300e4039809904a205740c64099831a00a4092803900e6012c1f583e10132001c0e380eb092a0a440e892aa81d706340928099005200e40398007038e012c31a862b0c460c1c1bc81f30b7e03ac09b41c7818a012c3ac86310c560f9c1f08011001e157c3cc831f0f3e071c38a803b13721ccc419831517a9071e38e8c4a8367221c624418b910a22da0a6c63507d6232a076c14d10e902660c68029007201cc003804b031a049462d80c501321ccc62f4099857628ac0c6802900961d5c1f383e101da09040c58099002603ac07786f5179e0c7c4d38c5115da0814469409980962c5401c80730eae18d43158623099e121404c85bf02be0eaa0c5c03b006608d402587570c6218ac1f583e700ee0024008800f23da2bb460e8b71188e15842a9894f10a620b41728389005a0994481916904661f7431d8a9481db00e402587570c6218ac1f383e1092a238c60e8c4701da003c5b885610aa60c7c4d389ba81db012c47180330eae18d431883eb07c20a44530800b03a2444c3cc8c5108d203b431f89028147012c47186350c56028c2674159852646cc15381591685059e4b889730e0625b20b1c0c500761ccc35187d714c21c7c11c415980422f72093c8e1006504964b58038818b049c609875d0eb6031461a812518b2194432781f708561054268816317f629840ac41638eba1d5c0f182a105262222092c167018a30d40258c61024e304c1f583e707c20f6431d818b036610ac48881250f46058c0e386a318ce46ac114c4d10829071e32491950ccd058e1f583e707c20f6409287a30c7603140938c13009631846358167031606cc488842b2546071c32481f703ae0a340b18b4b04760a4c15384e518cd071e1f583e707c20f6409287a30316059c31d80c5024e304c0258c6118d606cc488840d0a9618d4318846700721d743ab86a30cb6319c36d830b0d3207641078960824b062c0b3863b018a049c609804b18c231ac0d98911081a152c21583eb07c2070c12e8289024a2be463641258eba1d64092893d128218fc36781c68367012c6308409258a00345ec914715e5062e0b3804b18c2049c60980390eba1d5c24484b1163e098411d8b3305261a646334167824e012c63080c518d61d743ac86350c6218ac612816708c64b4c627855f0aa20fd4519865b145d059e3ae875b0c6a18c4328864f03ee1194112815997b21d8c0e441538962048a062c75d0eb603140a98c58818b012c630803912d6319c3518127182631ac63686ef0c8a10ac06283ff09fe45ec1538b4a824f056462c818d007201cc0938489090613fc5a584d1009631844b58c6722f60a4c154825117f60576014830703e905660c6875d0eb6054e328864f01de11540fb842b184a2bcc01b83f902222dea093c18d0eba1d6c0938c590c9e03bc21583f71849049e0258c61007206344b58c6700e618ac3118b3304a6) (ReplayFast.packedGroup 6 0x18d493586c88d971b2c93591828f2b00a431c84290b2611a23c8c2f307b218d431c4781804243aa3bfc50509051df62ca86fc8ef7009419a81f48eeb14d43b9c5ff0a2d1b0e29986c28ee3003c25b828301551dbe107800b003649a40ec843d0ed307cc1de834b00651d9e23484268ec30f1c30781ae8daf1d8415682410dad1d8e15c808c8ec30844001800503ae090c934475d84220d5c1a885cd8b9a076236bc211049a093c30981d505720d2c36b475984e21d623adc2730ced1d66126824f031a18fa3abc2f1019604023a6c61d099d0eee1e283bb14e51cf62cf859b152d1cee1de83b514e51ce600980730cb6076c0eb824f071a1a9a39bc60b05311c861dd87488e3f01cc37c85aa8e3b1a5c34f82f323051c6e2fe80990b26164454b40cd819a181454b859101311be6009840d090a4b142cc85ff0bae14c404c46f78b5629d437ac425085203ae2fe80ea8de714ec08246f189260fda36ec2730cf11a0630492ba8c7f003c13887b10c7e1a040ed46d7871a0232366c06f049d1ac6149824c8d4b0014000824f049a075c0ed865b071a1a92340c38d0d011a9e24a824d0d4b0edc340c2ef011919fe2f384008cbb178c200465b83b60d4c0eb4221801608840ec4645887e0fda31fc271001e1ec41a981da8c7b18240d746398052109231ac53d0d9118c6005820f0c4517de01082c903e90eb62fb83ad0f6918ae2ef80988c47075c1ca81d88c2708440eb85cd800207ca2e0c029085116ae0398482899b14bc28a44c9899a18a426445a788660fda2c3c3590255139603582bb00421394221458184a20e3c1264573855a0bf417c856183e20014126455f857a09322aec21b259503ae2c980ea898b00a40f884c504a102b613b8a07015a0e440af81888aaf12b422480988a5301cc0148a7309cb07c4262c24d076a0d3426143b984a2130c12643ab89c611d20b0c2bd09ca0eac1dc8161049a00940fa81f1065a130a1d5c2bd09ca0eac12883bf09891396306860f0d3d131603781ae89870bd41c7808c891b15641fc448b8422195223cc53d08cd104e0e081bf0036002c2094463837606fc438441f837606f41bc81688827083c02a43ff838206ec15d80d687eb12241fd43ef885601721f5c013073219ac28f840c87cf19d433b839907c3179439643d98a661a4c17986c8879719d41e0c5390d910eae15e8251000a07d21c4c60501310e1e34c869f221e07c21c0c001082e00dc0f2856b026a0c84098433d882e1b840f243198736062218bc10501fe0bc43f0430187420cdc8be417d8baa47748aa91690e4a05f41b4826485bf181c14cc3c10e9108e6128824d071e0bdc148422b895e120a0f5c39d0ce21cba0f0c5a306ba05120e3c2ff020906ce2c985a10261066e2609234831b019412683b7049d056635a814d078a1a5a0a6c6b50d3502be05780a905ee040a09bc4c3024f1ad433b403380664a72075c0330ae5033601980cc818b00cc8ba40a380661f4a04cc0330c71023601983ee80971b2436182f3007709b41264039806609340f881f504da0d341f74033807200cc8d5803b12d6296426887e3083100ee046809907c20fac02580390eba1d5c019869912c200ec5308289235614143ad864f0ca205344b5831901460e1c39b807109620044055408d8eba1d5c01990db0d3100ee01c803312d646ac268803b1862312c4cc8c68807700e4019896b01d60314051881d06be1d743ab8699052646ac3ad87590e2a00ec480808d0e362ad44c1823b0cbe11dc12987f2811b00e4019896b018a03ac48087150c4618c42bd91ab0a0a1d6c3ac8127011a2d2459f85711545049e3118631007200cc4b5857b01321d743ab869912c20a4c8d584d1017e10540c787c103d607a409940eb807200cc8d584d112d6012c61688e90831028e07581270eba1d5c0198699052608fc3118631007200cc4b5857b018a1d743ac80a30fc61c5454f40eb8eba1d6c075864f08561d5c0198699052608fc01c8033235613444b5829881d703ac01c8033235613444b58099009604dc6048bbb14b2105421587f70c8210ec570800d081212c439b81c8826f1d743ab803322821a62093c75d0eae00cc34c82930132012c09340eb81321d743ab80330d320a4c02580eb024f08fc60540eb807202643ae875700661a644b08a6112d618d431880eb04a6197432f812708c6063444e843d0fd5049e01c80990eba1d5c019869912c229848d5896b0c6a18c400981d7253607ac233880f070103ae07580c5013200e4025875907d60f840ac819b002604dc2d2855709620a340938930833700e4062818d0aae1694387418d8c6218d401c80990eba1d5c019869912c229844b584632356012c3ac862b08f2133c007818d0fd627b4182800703d607620c6c00f00364a6c107809d00b1056607580c5007202643ae875700661a644b08a610e061c5409b8039006625ac8d584d11862272462a41378c6218ac00981370ac6103209bc013007200cc8d5850512d60264062804b0eb20fac1f085cd09620a34093877a81d7031401d865d0e2a03aa093c30503b503ae3ae875700661a64149823901470264607403381d600ec062804b013200e41f083d90146049c1af837b060e01c4019871518be04dc4c288930b4a134424341378096302c14991b3054e07d40108b428067)))) (q (q (ReplayFast.packedGroup 6 0x2b04048865903620d242908aab05d614b48a8838a8a4306ec0de816d174e024435a8b9b0dde2eb2144c36106ca06ec0de816d174e08d4048863307ca06c40df8bad0dfe0a243838717032a215c55886ef0b1a0d245cd85210cfa1ad455682eb22c514861498235158206c41f483d717460b4c44980b30bf214848a64289837606f40b68bad15820244319862507ca07040d883df07d20f5c0df8ab310b6223445f8abb0b9217bc377858d17362e642d78b8f05120b4c036881d109e2e2a144c6590cfa1ad41448ab88adf1414243452b837606f40b68ba31582024432c81b1037e284443a884b14361724377858d17360a2435a8a1687170bac357428985d614b447d41998e661baa0c8c067096e1212076c1bb037a05b45da81c107be18b4076872d033103b60dd81bd02da2ed40e083df0c5a207c41887050e5a20ba048c1bb037a05b40e083df0c5a03b4048872f176a06440c9819983321c1c3818822833320843848836832718941eb8748832303b40dd81bd02da2ed431683df0e5e02445cf81c1032220ba048c0ed037606f40b6838b170a064c5cf809103322e3c144806700da2bdc59282610add0a262448484833312245cf8b85038206f4235849111de2e1c058801104a602a403085fa812306ec0de816d01da2e7c1c58b8503260704048825304ba09845be8af7001e14ac053409181da06ec0de816d03262e7c31b862d0512162c5c784cb00ee11cc04885ef0cce255c3b58abd033117ee2b78b248b1706ec0de816d01da0e2c5c2858b164a08ec2eac06d038206ec14980dd01ae14140108ba305422e022c5c0ed037606f40b6838b170a064c2b7c0b504750a2607681bb037a05b41c5819307be0fa4144828d127624b41ef862d0e5e2ed43838940851307040de83df07d202c4144885d0a5701840338b2501222e3a1d9c3b314be1c2453643b392561c0c38289f0871706ec0de816d01da0ecc5c78b9f0c4a0f941ef862d07d20f5c3978bb50e922e9c38a838b15660fb62d78b98871706ec0de816d01da2e7c38a83b3071618dc316852b0e120fb44fa452b837606f40b680ed173e1c541d9838b0c6e18b452f83ed8996205c03283ec876701cc2428489092a094c0dd81bd02da03b45cf8bb5102e2e9a1c5cb8f173e07040de848911de12440588a8911e22e1a0cac1950e0e1c1445c41958ade227a0c9c1bb037a05b40768bb5173e06440dd81bd02da03b45da862d07be1cbc31283d7116e22843848749117d053e14981c1037613440a741918e2a2e9a0a7c0dd01722c92076c14f02b603b20a7c0ed037606f40a7815110bd053e0ab80ed837606f40a7889f0322283407683b3075e17d4295896c81db06f40a788730376227c31b83e9032228343638193110a0e2c2ea867d037e212440a8a0f0b1a0d2443081c1103e03b40d881950bea17ec39f8805100e1d943db852105ba27ec349896c832b18dc1f486c70382207c0dd889f036214ac347896d13f60b742fc85210f69064e1ef862d0e5d06460df814f109220545078861037a21cc0e0881f0376227c0d883df0c5a162c175858d06920e2c0c8819503260f3c4e091e9116906461c585d50a5a0bac2c683490f6a186c0c888ab12ae05d4026486181da2b4a2c5c72f110900be8f489c10b1600ba40ac63307ca1bfa1a2c1bb074223dc44d42e7868a0b9c01683cf102a270443048f78c66492a295c63707d21a44363402f805e14ac09e886182ea03d20a7c14f10c1205601682e7102a04f2430c1bb037a05560aa88608f4b1eac3d2832681db18941eb874901d922d64ab81750271220e441814b116920fe0a585d5116d20ee0dd81bd037e20fc0a5883a81db06ec0de85f50c5a0f7c39788f701da06ec44f81bd029221ca47bc1bb037a1c24382818a81db06ec0de870301da2282478c1c1037a0f7c1f482890522019400880a891df2e3c57b8499173d23b601281f291d712c40088207090a1e84062840891d3041c0858e8691cf0bb414848cd919a3a3c2a98fb28633177418c48cd8aa215547404767919a1d9a471c431082d23860da81b90101237e1aa859d0289237615d81f091b70a9c34540a5814a19fa469c2f7020923462578484919f0b0c12848cd884e14c421448cb873a0bb414348c7890a14bc24348c18a661b2245ec28301be13041f5c67707d619e2454c44d1249227600191ac912b0de424a48918c1e1d22444c00b0f0d221e15f82af011911f623b847d0df121ee224840a90f300248794871845617fc24248698896194a431c263039121760e081bd001e02a2429c2bd0d352146095812f004e15ea419c01f01b120b621581f70ca9209e0e081bb103b008c27f80d8902f1c5433448158f162762408c2530399203e1fc811d0395202608d83f890070d3c0f947578a6a1d5a400c353069607ca3fbc395073219e23fac5590fe710fc1fc40df801e0a0c0ed40dd81ba001406f47f180d206843f6c96f0fd705a43f4c5dd08011f8e22a801d08490d5e32886530b3e0d5c37f428fa4f604ca145c28b07ba0a3a3f0c34b03b115a6175852d0ad11f6e2c9857a8f9f149c2e587ce8faf0d3417781e904611f5600c81328fa716642c884268f9b187431485148f8317742df427f850209ec046427984f209fc04647a38732147a3d0c06d09fe120a3cfc41b019a4b142ef8a968f33) (q (ReplayFast.packedGroup 6 0x1f821f6c4af10e10f9600491f8862f234c18b43c98a524afa117c02111b908b611783e304590ebe13986a4874f019c3b843a589ca17da1c5c06b07fd0d9e130823a82c306ec0b0436386f223ca052c39b01490d1603588ce867b01b441342e7878e22420f5c4130edd071e037841e8363165492541958a82071a0c5c5e503d505fe2d092b882fb00949164179867a192a0bbc489090505560f981f5041a082c3b1414b83ae000c12741498a6a040209ec0730909048635a865081eb14c420440f186da221a05bc52d01e2276c1c540b58b8a18742e1409b804a0ad40fa40918bb61cb203dc3930e5901e6007828303ad00be17783bd03d20b32016c0b5005a056c01680b502a202d401681bb037a055c42f402d837a00b443980b503760552016c0b5012219640dd81491076052c090817701360f241b38345075e163403c818b107e05fc3fc878b122a02d40a4814b03760704405883b024205dc04d83c9012219641b38079107e062c0bf87fd005e22943fd89d10746225c1d0889b005600b444787d70c76193454a83ec80f302d40a4883b029604840bb809b068a0ebc2c681bb037a0e9c2fa83a3112e0e8444d83630382202c1bf80910cb218940d88637027a0fb42968079016e19c4453807b0ba603d43f289c10f8a1d9407884a309c202cc23588ad0d2a145207ac1c10376202c296862507ae110c1c540798a5a01e4132879d22d227043ee80f50d6600ac016863b0fae223a09ec62507ae04f20bbc1c1037602d40a4814b101602440de87550ea20fb445b866b0cda229c058807b157d04860e081bb016a05240a5880b0c4a0f5c16e82eb112e0fb4090813d8d221d2a090c1c1037602d40a4814b10160bac1f68091037a0b8c05b866f114e01ec336883f031620ec32c83e507be06540bf8b1d0ffa0a0c3c483a5063e226204dc0b5029220ec04d858d102a0eba04dc1bb016a05240a5883b01360cec1a4889b11ee0eba04dc1c1037602d40a4814b10160dfc41d80910cb218cc0d881bd0c6e1ddc3db917d079e1f0c4e887ff22aa47a401788a502fa0b9c0bc809b0f6a20fc2e981770b9e048409e88af0cd600ac1fe83ed08d218ec1f7409b816a05240a581bb111e22940e0880b06fe024432c863707d2184427586af07da1934364809b03161c940ca868f0d221c9c456409b838206ec05a81490296202c41d80910cb206f4336866b016e229c03c809b10121292275c0b3037602d40a4814b0c4a06f431b83d70cfa13ac4568517083622c42f9874b0be905e60d8814906fe45f40be87b70ffe1ddc4e88ae3038206ec05a814b1016024432c8625037a0f5c0bc80f10c2201e403d80b7024219c4337818b07da1c941c58195088719f43a5417d838206ec05a81490296202c1bf80910cb206f4293852d02420fb4335866f031602dc03c817c82f31ddc3da8ae302f203c20a4c0b50376052444f43ef85d614b43af43ed837606f4440814b11650ebe05a83af141d062e05a81bb037a062a1d9c27304950ebe0dd81bd11050d0e28b847e85130004096416780ce1212076c25b039902d60dd81bd02da02d40768b80816b06ec0de816d012202d45c281670526092c128825304e600145be90f103e1059e04881bb037a05b405a8b85088618941eb8749140e2bdc5da83e5038218dc1f481bf05120af40ce869f14e6092c12886990a222e3c1398003000a19b433781f102ce0ecc119849306862e1a144c1bb037a05b459280b5170a2e8c14481bb037a05b45d6889317690a2626884e314ea2e3a076c1bb037a05b405a8b85038203b4592806b051213444194289837606f40b680b5170a01ac5da8bad119e2e8c128814f8526224a076c1bb037a05b45da80b301da2e3c1eb83e507be0fa41f681bb037a05b405980ed171e18941eb8749029e0a4c1548ba3032704ec34f414f837606f40b68091016a2e140a78b7d04e6093c001928e829f06ec0de816d016603b45c7862507ae1d24048819309a2138c5d186970d6a053a0c9c1bb037a05b405980ed08ea2e3a076c1bb037a05b40ee83d7012202d45c283e914ea29cc24a84d105260b5413984fd16fa03b45c5414f90362e6a076c1c1037e078c0fb81f9082a0fbc56d40b5837606f40b68193016a053c5da80910c6618941f283df0c5a0f5c3968ba7175a1d2437f819d17361bbc4b48ab0816b0f7c316872d0c4a0f5c05a874901d902d60a78193037606f40b68bb50c4a0f5c3a4867d051206ec0de816d174e0244560863307ca148405a8701033b1ad434c40b585ba06ec0d881bf075e0d941b0870710b622fc55d85ef016a14ac0ce43af85ba06ec0d881bf1146213450f8a1d0bde02d41d7819d0e3214ae1a491fc851306ec0de816d174e18cc1f287310e1217b4381816711420ec405a819d0f1e20143a086ff0a55053e0c981bb037a05b45da862507be18b41eb874b01da1cb40a7828902ce1c24290c1670e0e26b2144cba307ca0f7c1f483d7054e2c942ea83ed171d053e0dd81bd02da2e8c5d687331342053c1538475164a17545c74193837606f40b68bb507be18b40c980ed0e5a4504144852117461ccc5d6452187be18b40c9872d228206ec0de816d176a03b414487090e0a18cc1f285210dfe2aba290c67d07be18b40c9872d228206ec0de816d176a03b41448709037e1c1442a836106ca) (ReplayFast.packedGroup 6 0x9324d6c073049926ae3ea88df025d26864d080b49353009c357439b80de0e6c0b4452b8bae14ac2b149a7934a3fd47fd85551d2d26964d292811d3926962ac85532019268e8c085be934316fc2ec85aa933f0cac184499d84de093a2b0c20b0ac1263e1be898e93230c741b68308931f0cfc3d5498d86f201bc12442ff85fe04024c5c3730e91158613482ad0ac1203e0fc880f006d26261de82f301191bf62cf86fc930f02a429a80c7015d260e0138577028a04aa4c0c6b512ff19dc339897d873a147a4bcc5d70b2217f404c4973892611ca385c5af0e1525c630285148c57102c20485910c5525b6227926b0c9d25ae258840892d3406c1548fec92cb0a7c153900a911b15444464961852629ea4afc2531129256603380711ac122c664382a919e512d603184b48faf018c3eb433d8a620cf23aac07111610fbe3aa83ee854b006c152474180321d0248cc00d154d0e96037891887170e94010838a88c700942314957801203dc00b80588ffb008c07447d78ffa16e43eb4955817e254e2d2835f031e05c23fec7d70b6e1ff24a8c0670d5d253e158808c929b0bf4365441f80520e2c035841e9293122423f49479d06002c652494589fa10a24a1c53d24f91d4610d87508eb301943ac4941852613440a6493f844a002c0ec493d80e609cc12786770cea12cc03d40eb80da13fc01180ea927713fc2c44875804621d2478c8f1120124de35a864e926b09dc33c4901882a24040f1493384a619e2498c2a103c61904345492f88561bb432a492d842207ca494c539125124ae32a892985fa1b1a492c5050299248e313852a9243089403c491d8b66423248dc7330e15246613a891786e2093a48ac25321bd244e2448678922316c423a410385f6040a485c6070e8911a629f846892071ad4329490183ee4ada47ec55922fd23ee25b867891ef0a7c72648f3878e1d2a478c6a10d1504a609486b5113123be129867691d70a4c0a648dd89263612467c21103ad22fe139855e917309dc09b48b7850604da45ac5db0ce522ce153823e916313c427d8099096616dc24248af8e2619e2456c283106912062d8900488270f9c0ed40eb884a03ac214433d8c52188429b85bf09010a9620982a481d70cf427f80eb0f4122ae149835f14e5229e2d28480914b0a4c0f14183830602ba451c2a1250d18c613881da896b12d404c85b709010a9631882a5041e10f40f981d905da0ef4400808c9143142c3f14769a4d208440ec876903ad227e29b87949137200401948998a160b2434d441f8576107a44bc42b12b91d0619687408e6b1274131873491230aa405f488f84ba08ea446c5591d61221628484f90131220e2719092910348ec1fb45ef83f617ba41dc4e30d151c0e38185d2825321f428582c90bee1e04440883b0251220643e850b059217dc3c0812900a210923ebc4870fae121243ac4ff067a1bda439c2ff05fa0162438c2410d31218612382aa8deb156437a485f89a2211a42ec49d04c6021a42dc1fb1185215e12d90de90ab098c8cc4187830e0e441cdc39b049d21262a98848909f154c2a88f04909b154c2a88d5a909710c441448498aa23ae241fc3210bed17262ac83150b9103be24480ef082917be0e485ef103520ee17d883783e207d41a68232906707ec42245cf840a173a39ac73507ed20c621d8c88905f10cc24648298aa60fe2413c559218d143e30e86290a1d208e2198414904307ec1028ce4903f180c06c47358e6a199a40ec5510aa63b6a40ad19904a620d22f3c2bd03e9029e05380ab0bce0622405c801063d20262b585c0900f10ac26886388e0700a43f1821b259607cc0d88702900b10ac2b587b28fff02dc32447fd80ce12d404c84f109051fee0858dca8ff307e464747e186da0e5412747dd890e120c2fe85d90b7d1f5e27d84b48e0310c438047cf8a021d223e2c6a10cad1e7624185ff0b7d1e3e10c81ee8ef318a428b46718ce2393a3b8c395071a12523b7c3b5011912d625584b48ed70ed41db92be8ec718a43e687948ebf10cc4144389890e231c1c44587804a0cb42c381f28ea70edc0fa4751803607ca3a0c21703e51cfe6f68df309b637aa392c4db1c851c0e20d87030e491c9e17881028e4b106c32b85330d261b1a381c2f30cad0a1615e858084fb0a1413e808c8e0310cc64846f984a60d7c24a46f583960fe432186d88d670af40f846b1a326072a357c4fd090e1bd424146a78542206a34ac36921c51a4621983f88d1f0a84708467182123782336c02708a215dc213466b8212377a330c1091b99162e2eb85df090911be248846e8a53162c2948e4e8bab1754704463f8212378a31bc10b1be9162e2a8858a8c3738e42ac8dd48c2349b471845fb852624222fcc009225117d60fc920d03c617be12986b08bdb13443f145d58212373a2e9c01d08aa109a2b3c027084d15962b386270ac9173e0e586d10c9517261fd86db0cc207322e2c491239243b22e1c1091bad16362d790fe896b12d404c40eb81d6121a2c5c5591bb1155e26888c48a57187c2df45298aa2154c6f04521821637aa1f7c1b907dd13ae3a9877889cb019c47544c583721f3a180c37d0601129603986a6815b019405644a3876e18fa221c4470aad08e60398238883f131495f43ff8df2120a026c753009903d629780f4816f0bac05b43fd869a))) (q (ReplayFast.packedGroup 6 0x12bc2314aa7885600da3d9c6390f6614bc3cf4aa38fee076a547d2bb02650dde24e83fa86e301bc127824d06ee0dc45474a9f89221e4a3ebc66d0fad2a5620a812507ed2a462188a9081df03bc3c94a91887e3422547c2ad01192a3644087931eb52a2e0f180b900692a262dc81a502d52a1e8ab8e20950b0014258848481470c24051824e9507126440b411f8786182408f4a81890611fc038811a8a3b006490444ef8a3a13ba53cc3d107ba0b4a538c2f1020129be1e28748919719cc465867694db0f543a449db94264494434800106b647ac8f9499b881a266c20245698b2602621c9c393011903ce2b489db01e5249e1ad808c90870bf432686349083116c205411f87ca06ba08dc603035d046608c88410236249a08cc11f0232210a535c2eb1ac23c641308f2482db05a40b680710b7529a604c8885113b15e421445a3913a471229bc5370131027629d809c86bb168c1ae86fe89df17c427740f38a5a03ca532ca6914ca40941318d8894d33efc6ba82611f39299612e825b1b4d298e70489651fe1083e0fa83c307a220040f9812b0266165c18f820f028929861c683b701191d4e0ed81d906121d4c2614a5f802600a40f8876d136a075c52ec3bd0059296e35a869694b308ac46880c51429295e1308afb14ab1c1c11e441d883a14c42334a5389620ffa527c711047e1cc4149869e949b167c2988098949306840954a478b2a04c2522ce7d03fe3a22521c5790131290664e810919b528fe0fd8c9e9477042c6544a378c1215ea27bc4f7013102de14f82a1016d275e4eb81ae946b3a2c1308d46946723347d68fd90ab23a1a518c1fb1d6522360858e66909f223480b85551d55209e424901c8f1328c43c4884f104d28c6836907b0aaa3b1a3c4cec7109e3bc20bdc3cf0f1205ea517c1a102d128b67be825d1e910bae175826304b63d1a175cd6d04ba3592079c2eb01e528ae1de803282c30af41c5816104a209340f8877b0b0e130a514c5ff0851219e00f81a102591d2e00f8866878f183c1e3838b0e9517a6037806b0ec10e6e1b8839a842f1a8c34442138426085c04641898bd20e7c0c44a258a5e288e22b8408811300740048633044a0224510c455003a016250fc5910af5226e0848e7e805b00b444d494f805a253a315c02d0c5526260168988871300b41c44979805a25e21a5c02d069526a601689a893d700b44f547d7805a1f5a3b4c02d0ed11d560168754896b00b425a4759805a1d62442c02d1109254601689508d5f00b4357427d805a09f20aac02d02a9139601684e481e300b40784279805a09e213fc02d04fd0ebe01683ae910f00b4443447d805a11f23cfc02d0f3d1b5e01686d6877300b41dc44a5805a1292261c02d09851c6e016871a8d4b00b435244a3805a128a066c02d01991ce601687388e3f00b438f4443805a110a37bc02d0ded0f2601683c887ff00b41ff4039805a00e2019c02d0065067e016819e818b00b406240a3805a028a04cc02d01310236016808c943b129c50e8a1b8006120a201c02d08062874907914b000a286a50ec447094e102250dc979090d285e2578005000208ac8b98408940300b4257840d080a000c000844b0892111c1f686af11a202642ed86730cf20be431a44038006100c241456f80da15ba04ec09d11a527ee00981d7258a19bc32949f584f60bf40eb48db89d20a9c46d823b11df1a84477486f80d206a495a4867834223641a7c12d069e0512432c4af0456000c2044839801a03a23bfc4db12e918ce005886e8c5b01ec33a462584b608ea231c06d0efd0f7e1af8984838f1a4c33b41c184e6075a016c02d0382041c5b4402d838200b40e38b9487af07e40e541c1805a071c43241bf8002102a0dec00d14cd06ee2718910805b070401681bb037a0f7c1eb81bf000a27ea0dfc1c1005a06ec0df830702550fa612e8668838307040dd83e907ae118c3168625003e01b405089f501b118960df86330c4a06ec41c832110a120e641c8a0090cb04240858b4e9073118c41c81e7053e30140f3829f02122d6a316c6250c5a16ea41ccbe902122d5208ec865107204744334a15895e1022509c44b081528460fb8844941f07dc02e4a0d8932098440b4a0b89c628261538892940708440f74a019642042459d49fb82d60dea4fac505059d27c614f81e293df0bd411840e9802e03a24f6c5df0ac526de95689b68b9b083418d85cc93d727940fa83c301190bde009821d05ee01724f4c59f2495279e03680e093cb07cc17781f493c7009495549df85f604124ecc3d307a20c7a4ebc3bf0261274e1cc872c93a306bc4e7c01f0261272600c812a899314bc26384c90bca19d248ec9c91eb2247484449c9939242642da8f5a939316c42d78f6489df104427742ff8a820bfa124c06504e209223cdc269043a075a3b7c2f525850bde17b81d68a4b300c0848b5885cb178c2b1426585ca1e6c4e88265054214921a5c34b0edd2716000928e93871ae41f349c1858e1dea10ac2b5042a07ba4a7c2c1129d26fe4df89c10b6216cc83449c1a0ea16d483049bf9eae3d4c2d78f50937b15cc34c49bb93763ca479085af1e3d26ee7e885b50b663f1a4dcc07306e60ae412849b7804a04aa4dac01303b1120624090111e6616d48014481890216cc2d78f308903120479e49b18a661a4c96049af8006) (q (ReplayFast.packedGroup 6 0x2544557844300e2405c83690751b2a3d4c13085ea97fb13f4259919d0aee14da5fdc4b3095202625fccbf90e39110e0df84430c0e1f0a5fcca6f0e921a6c1ea928a9027039438a881297ef3b0c5fac1071ea52fbe661810719512fb64468eb097d741b40848ec697d3042c5f3c1091cd12f9680b8bdf82123aaa5eec10911192f6e0838ef097b304240858e7297ab042c5e9c1091cf12c8e3778b230f092f462ac83fa979f12cc29b4bcb821239da5e2c1f90e9d2efe0ff8648977b2b0c0464b2b961e34cc5958dfa8a6f21fc8ce85790a6d2eee11d826104ba35ca357c00300021aba5dcc4fd029a296c35a840394de13f45628601128a001424341bf89fa112c20181bf241d2ed601487bc9763462c14682f90d35100e27e8402975b0a7c8f240f381e6199a5d3c20b041a02325d2c44b0b112e8e42290d4974301b42578b0b11a210348c0856286a306c41a88abb084d201694a880517192e7e2488668948f1bfc1ae8a4693db102c4f68408924f0bd44934b9d86e602320d6c06d08c615bc28285d90a322ddc0d685be973715c44ea4b99a0a6042475f49af855e0afc0198a61132d21ce17c89af10e52e562748892972325646bb4b8f855a0db404642178e66085a5c5c60501b1173e21f85cf0fe52e1e2bc85ff23392e160fd89f0970316bc23a84d1004e10a42b5894a8eef04246a4452786da01ac1a0c03b01190b8e0f384d105261462132c43f040a078c01a8037241a28e4324864505c6149c1a0838304ca0ea43bb42df85be1cdc2144b7f8046466a5becdb716f704246aa4b79801227da1c9c3b707252dde00f80e096e70d540194b718a7603fa435c14d10d6049a5b7c4b708c5027604e80dc96db084c9654b698ae6460a5b2c6ef0dcd2d864638485096602625afc50301312d6e0ff83cc969f07cc0fa81f705262d3a5acc4b108c52d56280809890070d644014b4fa2f63cbc9104b2594f220da494c6551252193a495c92b0c9d25a64b48b251c0d25a64b4829f054e3fe241dc2a91075260e0138983026505e621d81ff02f12d2e69d825b1bfd29c6108876c94d300a400688a9915211345348a71084929a607a9210948b08140e5411d804629a208cc119023921be310886e832f008c0cb4987800a261a1f5c3eb15c9015e006805682530084094458386a6291209cc583027127d600989f4937b0ab44de496b802225aa3cdc00b0f3526761b6899c854b002c15245898a16162255ec5d9157923ce2ed807a8c1f183c4794b4984ba437a5a3c2ad00752d1629f805102052d0e3c88af8968300941998130967f098c9064b3b85a20bc40c682d4966f08cc116834d257d2cd61e183bd02552c3e587825b04ba34f2597c6050c0e1a7a595c25b04c63852392c7251cb12ca624e9256958b181430386968a8315045624b25964a389a593cec905423aaa592c2a11c152c860848d16963f16740984b1d9fb62c6e0848e909633450c7eb4a3583f20f321d0ca3504b609746ab430187420c02522c2f522ed17ce2f98af314892c5e17c86c88e371d3c67f81fb19c111762748a0880af117454b859d00ad033638f84a7095a1c6c0668a74962b00248804b1382123a2a587cd3104c23802585c4af230a2852584c06d00461aba582c2530c6503be21880ee8f73019c00780790f720e9a251ca0709462422580c43b08292bfe2cd884095fb0b0c035824d013a036a3e1c6210f852be601481f0841f0ccc4f2820f01191da6012876893f7089422f89fa93b7112c327859b13b528962258a2491b712bc46d4af78e121a3257ac26322b52bce0fc82051d3d28fe23f848300e216fa4ebd2291f591f0e280871c8e9f33547d781ff1f1d17ce6558a3f193916164eb812c87631d3c1d885f30f6903262e585850fa21f0c064484f83f207ec6784827909e209c81e4aef9b1636c412e8d7695db004c3b445958b26165449b4ae7862a45fa571c4a701312b86218848c95b7000400185ff0c06038250ec47f12f210a218cc4f1143902a605483190155284e0098a128a6314c429f80d895a713a420c4ad189ea120a512c427084a289453845e380ce17e2200c5a30bc60e462d1896f07221002567c1f71369294e0338a52959b007c89e44f78a0e13da1bdc37b06112b2e26e8512819714d40654ac99982124466341ed83e607640f881ed03ad2b1e218926e831302c433c918d03112b1629d86768c2f231425b8283074e141430b867690bf146442f88d89587087c0eb4ac1820e3ac255fc1071ee50f161e282e70e92181c48f45cd865217323d4c31b00651e3631791648183086c06043c78c060f1c2df80b500da03542ec8482878f180c95d436b80da1e32180c37d06021ea41b5433b8b42167431786270816131a09cc33b02710e361e3876086970e341a54abd8bfe14bc04c4abb8b3e1bfa538c6050c55130e00685d3240e1f2c3f185910bbe18145128098876b0ed40ed81d9069a130a060d2cb0036117c006812300b214ec50c80c1011629c255cc4c102452ad626e841482d705c40b583910cfd1c9e24e85a68197032c3934ab3832223142ff84b70022285407a840d0b32460404c4ab185de0b341e98230955f13f437b4aab89c623e252ec33106e60c220f6c1ed14b9290e03782730382093c12681db0cb60bbc530444990fe46742248a42809b00dc026864a9553) (ReplayFast.packedGroup 6 0x3176268851298b716bc0848513007a134424487e3193630e41eb920d06420c2c129830906be22bc3874c59821239ea62bd1cf00113156268842b10fd00260048f7098a7136c628c2a1047e2bdc23a4c4d89a23132004c0091e65225e4818897024d313e2688b76801300247908c4b9ed24484132cf6f062a39ba0c6c49122e102ae42c8cc4801309946108f21031a00247b58e6f0b923dba004cf5b189637bc26e917111f2208c2448d6b198609dc4848065001202ac0938b3a989701ac2fa8cc310f231167b78e6f0dce35aa546c49307f506366228027151a220424484931ad609dc4848127031a19dc36082d4951b01ac2fa8cc30fc621e426888f91ad517e603285f893f3019439146e789262f4217fc2ff00b9099661086e71e6609947908f431ed227e47b542658cb23c847a18b93172e3da40fd8b85118637bc6b5912103920994129801f198620d42448a8c91df124c3c946e7984223bc79986e71895313601190e88dcf0c847a190e10dce3db2477c8ef1e6525ee129886a91df3084477897b1897312c790497b9e423dcc7a18f5b18863db435a86e712f6277611d823f0e63094c1af83e706111b9e0f381e5052607dc0ce81210e621bb4373497b8526077c4bd886a91df3c846258f211ee63d0c7b788ef23ee37bc0118881092635ac737831507ae2c5466148ef804e220424488ef1eda049c12989dd047523be39982a10d5623bc3444c4b9ee63d0c7b58c4989220974623d0ff14ab29543344c45a4823daa621c2a109b6224a620c005247930fe0848e72987b2e0c7994c3b8856255a615c489185530ce0fb8c32987307e40f24c37857a30d259bc2bd005229a416f8af9137a2cda61ac19d0e6e0532619c42b12051a06095868102611ece3d992c4986312f42024c2f86661d42616c21b08aa240a615c253024d202657c876d05260c84449819909a22022614c571223127a648189e9024130866108f66984f205c38a84892541070638e81c104e619341f3405b801a016c612c14113d9308e31784ca88470064006844d24261f2c4f6857700ae1674211808b05ee04b40678148944315c48db4527804e2892061c0f106e6149a044c00b044a1f8c04492551442030c17f44c78bca131a610c1091cd9307e2198966905b105c41681e4953724dc52d86ed15352e362b88b8c983b13445fe47c7853e0d9a2bfc18f123d13be2bf84ee8ad317f42b447458c3e05122bac4db11f113be2f8841109de1f1c2ba460b8c161d1260dc273132d30661db82ce982f0de42014c158aa21b625b1cb63247d304e038822b07da03540b640a9802202a25aac4f316a93046299853d10c9230689188d1118219da5afc395063e0f8c14844f589ea2d7a607c6770ce623061ce80908d1f19f434746c591822194362468f94c60aa43474c0d8022019c52c4c098c3a187c2b1434f869e04ca521c013148523d600f88f4980b00342c742fb85f614ec04b80430209108e00e84228e5f008c885418b83161cbc1cc8ae4978b1c547274bb99dae3b7c38a8eda851b0e541464b91a1320da47ad4a19801a286257fd1f313be000457f4b63800247ca02dc01900b52c265718db904b63f52571c261180635e2568c2f516c52abe00889f694db003c4fb4a6b93720232223c6290c5e111a511c25d2385111e2b1844708161014000852f2421287686490cf0d4643024efc44b125512b62568ae2935301c43aa84828d7f1afc8f74195820a277c0ca83e32435257650084af063225e4468847f0006106c50a495180da2b4225cc4b908b244d2464d1c500d2146406c82f1119125163d085d906d520363bb8d828e9f122401e471d84e62b92357c4b9144513f62ac86da88070684034896f02d20c241cb87e8850f01c42db8486837f0a1c08584fd0d5e009c4a88aaf0e9e21fc201894d233a15e429e871d176226a40388a6b0fc62c2414382ff037e2574145842b08d625144068f2518122e42406c80d1ac64834638480d981237c46638f3701ca07e4406495d85161f8c0858cbd1e3637a46b38a6b01ca20340fc8f2d128b0ccc3b6471d8d9629b438e474f89fa46742bb857910fe100c29e8099135201c40138287096628745008be909fa46742bb857910fe100c29e8099096611fc2d289a900e20a1c2b5894b0e37042423dc10b1ced110e38d874f178a08147fb4287888613f41438487000a1094215895d08fd0a1e27e89a9000a01c4039847b084a2514215856b0bfa16fc2ed8287177219e41298c0518172b047a14c05980a17ac603c1071df130167b48f6f16463dc2143c2871352001427e842500e6019c357840317622536326894c9763075c3118bb0850f26a40388443000a13f4212842b00e6019c1438c05180e40e46048d8c980f301c60490c7104a3bc2602cc0507ed302624e83f6980f37046dc8d6b180617aa143c9a9000a019c038807308f625142fe85bf0bb6301c20186b9050e19e2603c9a900e200144a285fd0b7e176c23d8679135200144a285fd09fa01cc5848395071e0f741e88309066628fa602cfd5093a35e2601c26304ba36325ffd0410e2a40f23e1c6010f852ff68f28bff177d100e27e869b08061a5a51fc749059a1a7a221c4fd088611fc2418005128a17f451f85d700e22ff45fb4c01820e3b0a5fec6af0819110e27e919d17fa13f4013887f1352)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x122423140c5802212c41038167018a102253bc42b252928b66a988c31d61278e0838eee92f736ec42d903a92db00745bc494d83ee230a499c1071da5226603582c304992186430898e8fff07dc90c479188761e9a394c2050876451c01a87a711862ad43ff4219801a43d208ec2a9112500e612d86aa8013086408e8039001226cc19ac025066607d40f989e50d02200c119800d00a6309215dc029166e179a117c8030465086610c803900120474060802502fa0ccc0fa81f305722e3c34080a30612237c001884102890866004811d045e29dc10c806b05760cd41dc46df852643c496542658dda0c84374411d823a0994610800906662b9c36f84db09ba042473a85f71b951bf61c986b50ce9107e19985f684cb00247908f6f1cde2114116c1f713c504761168039001200a461088a9083e473c37e8bcb04ca316c084842b1ce2047464d4265999e39ec1328f7a8dfb00a490784d10dbf144c62c441f9e42319c0044265840a211212ac55522fd047637782050c9500e601c8009023a099412a8c21066626fc7ab90dd15963d542fb8de884ab00246108bd3081e4ac45cd8025066607d40f9829303ee072c185830906be08fc12a85e714ee37ca1c5c2bd21f509567a685af0df9047601c826515ce00e45f380390012308408e838b0b5e43fc61f411d823a00e40048c2104aa11ec20f8029066618544f2868105721e444018b8f011a0c2413a83e688f70af430a425597a609540148c5b021210ac4b3847a8603138c289425580522ecc5db8f4d1ef60ccc30a876d21be0a4c0fb8255047e3e240e583011009047601c8009023a1ca461086df07151cd60148589113225343c046df8666185436f8c5d0ed91ca620f8722823b3084004811d0e4700a40be866d066618543a881450d0104760148881091200a40be866d0666185437f876d13ca0b144b681f7011a04740e4872912650b6612990da84cb473c01cc00918420b647a98f211ed200e47b58a9f0e6a499c7ad8d6b198600a4620872280733da47a982651eb610c455a8def00723d0c39fc0250b4f0ccc2aecc6303e90996199876d03ee09940e54407854e22cc1d584e315ed0e2e4868f808073009415d806b0ef6160401c42d98012308479082d91ee23d4c7ad8f73080e3dac2488a2d0b4e45c47a18cc31bde0e2c2ae44079ee63d6c39f8f4318d23db4203838b16991cfe7ad897b1eda1ad439f49dd89a210ac54d473f804a0ccc0fa829313b9157610d855d045e0a4c39f88931be531a626d889311f2208c149855d121231c216ccf21001230840148f5305b248f47b5490d805248f216ccf731ee200a4633841f1bde24347b684e3112623e416c4c6798ca3d0a03dc07b0611319601483330c2a318e0f98c5d852607dc5d74c37824e04dc29bc4f70a6d2ebe11f8bab86be058a5a8c30b06112d368b88dee93b707dc44b497b89b6208c6178cc2921b30dc2f3490586420662416c35f1395204621589668f57004488047a5804628923bec06b21e91d3e2d785fa8dfb3d042fd8f488dbf16347a345fb92ce11d4208894a887310cc40744078912124c09382771ad50ea621887a6870708f4149897a861b0c2c40883e685b317ec6b540ab864220b2004cc3d01563e2c79380091f0e0b6462e8f7885b330847b882d9079e333216ccbaf175607e461c91d50752072c0e48311061a0b643d2422d97a63dc2086d2950856316a055c10d016a276c0048c2107061b7c21c8c590b5e02ac006916f03f600f42448bcb02124a54735842b0ae2470420340ab845a32fc66580ab198a15c40fd877d0f0910e601581f9045a10e437e471186be0c2237ecf6514423dea36fc9db07063084004810d0dbe31643d5844d003a316a36fc9db0706308408680b5005607e41168c590b5e30e419081cb0616009c1848c5b06be1bf438886df121910e62d78c39064224140e54383821a276c0048c210706318a1e7c74f02450e0e63281f918b230e40f18323064a48340e5838305b204242d78e7716a22d3473583cf0a2615c493784d309b2152421c854f0ec931962258c59004e316a631cc59021200f464d8c4b8912048a086c9db0012043462547ab998a332c4198c9a80b7117c02d410d98423dcc6318f6f1eb61eac7b58715021a330c22f92070246152c24486d50cc61bb4350864e8f573dbc0868cc3001a117c55c924700b635ac6f781f711863192086cb97172607e48ea8c39241a21140e583a906460b641c1810d0f5531963c38f42945b28b42394c638986330c7b781f9108a39ba4edd1cf1e4121a6434912513b648e2630c4db0a2531760fd88451cf122a6006801d1151315e21d92949707240c91b893694ab07e4461400980122f9c0048f52945b097452a400980122f4c0048a2d17052b2652d814d233a2b145374a2d801230845168ac918b12b9e0848e6a9593042473583f38b5e15c4937854907e600f2516cc57001202d46108a2d159216bc0848ae71936007462d842b12ce39da62dcc5d08492b9e01581f918720f5c1168321120b0c2c184835f0e221df636f86e3121a1df44824ac99f123dec2a88ae71cf528b66108c5918b630842d78c5f18c22b245164c61a1fe331a564c5af12e617d487f80651ad928b661085af145a2b242394a2d98720f5c9068321061628b4184894b06be1b8c3884c5f8fc6) (ReplayFast.packedGroup 6 0x3f6a8c7cc051bfe0a9c7ed84db11263f723ffc153230a1ffc8ba918f1f2944ce1299132a31f3f746218fda8fff1ffc8c6c8e900111ffe4db87fea317039405e5185a2f245d28c1c021233545e6084917798c23a4a4dbc333034223642c389b6a2eb054c7e38153227545be2b88198a2bf1c543324e3980e2234437a85b71822179458b83dd0e5a185a3ffcfd71fba3f6c22bc45d1bfd054e8b5815300e228643ff831f82fa0094199845703ea279453c82d3063e321e1ba830888af00840be833303424abc46c4153a2d6103c235884b1c72054c643896b08ae2b345578183013216e45424e3996322c748ab915f00e245bc73e82a1112613441158e38a2df45bc0848f94a2df01c4150916f045645ce2688892a2df042458486aa823b13a408e516d89d226623ffc7ff22d72ecc89ac10b239d1ffe58e913500e228643ff822b09a22c045204dfb82123f5a3ffc071143237ec3ff8025155d1ffe520843b24de3f5c5848fd50476488414987fe9f47024430b4dfb9f463e842b88ad31bf646dc41c8cd2a2cf0de45035165a282458e03788fea2bf3a4c0848fdca2b70c848de5135a26a3f4a8abc89b1f410d064a78340926b12dc49a499b895e23441f685bf0c4e18a42c5899a9097212c8a8ce8302123eea425c84b228b44ec7e34fdf980a409260ec43b1839212e4258af12289212e8a29151109649bc9148431226923ce479867890973ed4748884b1fbd45468a89156a2b301b487a51579636042474481790212373441c8c9ca2a3454489a51559fd60da47935151a2a2226c89f91f706be0c84184830b02123a4c7488e8f0ae24a443828784a2a304240398e9102f223fc64e51459fa645147ca514d80e623fa8a2d1451765307660e8414a28b01c48a280ef1f5945160388fdb02f223fc66d51418216308289dc1091d0944de0399128a26b042474451338912205a4a3c109128d44be0848e92a25b4acc47a512b912a29ec17682d50e7627648de512780e223fa892cfdb252a3f625d9c8e91e41038e0718bb2a22f01b427a8bfb09051076000800504562c2c20e8a14897f2bc47ca41838022018c25f81828e1f1b8436c408f811e1c3a5c3c96f03422e1c88b511d889e2e3a512c003000a289288dcfd5121235e2263c6b5098e049a88bc5bb0bba05a24aac4e312e914de29b81268e6b0eac27182a712aa22ca094c1290e69444e24991ca9d37042474d510f82123baa885c4990079441e249803ca20b096c905510384b608f287dc5890a1621f4215856b164543e648690baa1ef0a7c46b48dda4fe2372879c53b143543ae1f182cea1d316d488a50e784ba17aa872c31509f943764bf840c8c63003c31850db829a29bc52d490b84c21aaa305c90b0c1610a210ec21d227141fe1f086749f0b0d7c8024f818ab20dda7bdcf851ef645ec7c05079a0f2224c83b917b20f941e683c917b20fd430607280baa0f7007400592088ce719dc3398281012140960838c20898f131c33a501b820e3baa802d14110093fee79c8ff7804e48227e8c02714cd3ebe55d86509563462c558807e93df16d41b489ca923307644f781da8117007422687cb1232001c29d808b258d3e2e35a8868959f0c2c567476f83b21dbc0ed489189c622427c4c35f21c52e7e38a8b9e8fd70de40378363133a1faa592c3dd16492db604682b516d93df612d91089ef3124c403c471100e0fda7b3c4931101201601481f503e20c840fb88049eb30f9c7abc1f70d42191a7aac4d1149d3d4635a81271e9b19cc140872c9e9313444ba4c2d892622ea044c01d001602240034b8f803e23225a7c029169d1d4e2e687528d7f113c35f4b09846a2c22571c23515c52bfe3178afe918312bc4bf487385e621ca37ac4af11811b1618a86f48c6b0ae45c745e58c6a1b120c5c5e5031528a62fe8a28930f00044c34617895e19e2107c7b90c2d06d6012820e82f706d40bd48d390d2277c91183e30dfd1c0e2da8369130914f66168702832f042474140b783fe10fc93391e5016e2efa04ac1970a16162403582c300461a6c06d824d0a7a011404a88d29e8f32cc58a8d5c976f2edc6a64f3d820e002279bc5311191027e0d0839b02d2027c3f84f3186ba0482796c3a50fe13c9626d88f09e3f136c2a347ed87361fb2200cacd08013c664618d529d0304246524e6d8642217a464c1a1119139662b5832111b1390e0848ca08a8f11d42a384189c730e843554e1582123b02704cd0910f23692703c6bd052128de2ca8a369beb07dc61d4df1926600226f6c0111449373e2448db1829a0b640934da782160022057c19b098202ba6c5cd11157242ba6c4c29323a9361664084c31ba902be22b80ae9aef37544728c809ae704247594d6d8d2621fa6b2c4dd0d6a0a7c4804d6385aa0f0c6b0c7eb02e134f60848eac9a67042475d402f805e27a2698c1091d5d148e0fc88448193148c0644cff89d20aa44784cf3820e3b8266ac1071bb1330612d91c28aa7154c2a88ee89267042c4994c8788b625aa636c3e519dd31ae01c90bc93ef009c4fb4afd803e2bf2634c1091a89319e336875498c7134437b4c3f88762efa57ec50515fa118a612c43315292f4e2f18cda9797041c7434bb790f2328a054c0670962081c0b3913d018e02a205bc0b700692ece14980da969b098c6a54b3783f2208c2198a8a95ef)) (q (ReplayFast.packedGroup 6 0x3d6a147cb8b13c20bec036802102fa3c5c199875103ea291c00a838d067a24ac0c888c5078e140c147433d83660cf278bcb8b00421ebc41c833303ea285c28180d5051d38e612e9198971701b44f0833303422e2c4db4e039f5e194a5a6c3a1169a3ad217dc06d0a0a0b2417d84629bf3329476a8ead228e3b5a6e6c1091d79158e314862f0ac531562b8882a908f211c4334a1780da121c24185d90b7e180c50b4c1980da03641e3848685f7008406d82fb03e12de650b85be867b0cf42324a1780da188428192b491a71874313857b069d024e50b8bb3142e024c7e38fdd18323e545bc8dff0552234a5bcc67d16f1024e50b8c19012619f43cc8bb310ea44aa60cca170cfa1e64049899517652e5600e81bc942f23a433e8a17239d024e33e80928117022c2ce89ec942f024c50b81dd16f244ac6e6913a970f224c62a83f896f3024c03783790f3221d45c34a1795e2024c3cc899580de0de419986150eda085e15c80a2812726545d98995042e3e847ee8799012637fc7ed82a71126134443f842b08ad024e4ca8fa10f3228240498a0922a23e52049c0930f31085e4ca8bb3132a3e847ee8b791bfe0a9c10b8fc711a7138c5ca4217932a3e845bc8dff054e3f743cc8a171faa009c4698fdb042e3f4a5bcc9951f421e64011913d00d230145048f950542024c0d08f290e9615e45bc85bb0bba479c11f4b799f2a3e847c4896e932b226c5bc8c19132a37e489781090d2a398a6fccf9b1e2e37e4459c3691165265660c89951b9b44bc2d78109075637324cac89b16f230641688e03225e2bc40848799146615941508e910e66009c30589949c0744ec60c8b790f32285c08480271752380a50bca1712ba47cc71c4c19a26a226c60c846b0f322de45789151854208fc1af81a100d2008c4b7816914522aaa896c32106be100a794c6270c3e463a60cc79916f244ec049c4ff012630625bcc7991e462de42358da70f322826014919b136e0ccc0d08a090ed92de65bc87991e470ccc30a92bd0ed638164ec830896f31e64075913a9687006c5bc479982a6454217ec02916860bf43cc4e039cfe373473e8d470f8e3a2a6fec02711a5321601184ff06d628a44d04b9591263f6a59dc5ff0b752c66008820701ea145a555c5dd0b75234e18c91f311a6483a494c029241e0c6490b88d38cda2574469480ba25a14621c6c4ab12a10826008820882a72c640a9838d10163f1c26d8fdb125226ec23a492989b638147ee480b871a054c5d98fdd013e29ec7ed8dff05262e521c6d177071a24a408584e902a62aac4e3880a955724a408480b32309202e7008e031e46202c79449298cc2054c084810b013e398a405c89305260ee23ffc55106ed1dee0c88277096e242459d80ac8e9b04f453a88c70e9a145a1dcc17d00e61dec1dc92188fc3336c1f28d78871b2c641c68fad0fc23eac6308fb68fc30e340a987e11bfa13a47db87ff052629ec64247e1871a054c642809f80e643d41bc809f11290e364948aab1fba054c207919f05ae37fc1c691911f290e367e384db1fba3f6c39987e100de26ec05a920514fe15ac1c6891e8fc30ccc0128e87020e00248de87e11015467e0a9919f23192aae0a989291fba2aac7ca8fdb234204746ff51a19252054c8cf8bb2955726e401283331d0e041c7908895155629ea494c92922ef04248bb8e849253042c49481530212398c8c2919f86f21fb2494c1530216380c08489291d25465e8b588e69e4f29ec4738894925324a47318e0592c2224a701cf271c0326e41998a7b112a0094555c02d237924a62688aab1c01166e2cd89289c0301cc26884e90b5629d41158e051c0612242d286f91c014656313861f0b75463e2dd83909557007c566807311fe2aac55e5179878e03628b9c22b07da1bd46088516a2d701cc1e883dd05aa16023bcc5ff0ef216fa37cc9cb0df2205a55ec07314ea1f744d0861f0c060d3a555c5ab11ea129c18b47ed80de2b340d087ec93af010406b45bd803e01b400a800682a72c6455e81531765115e7d68a3307f1054e55e8fa102a63eb44eb84570b7a45ac6ff83e5155635e28b5c4db22d516f619987511fba3f4c21884071bfe16f49014457957a3e844eb8fc71fba45cc7ca82a11fb6115c03880192412103c5289174a2e73f7403880192412103c1998fdb22ea115a55ed1792276226c0a989d72452042c0848abd1cc6178c7488e93230a39f460c82a122e52af61998751231e3c8c2188abca31f0ccc00c840f241201c48ba8e911d2611746e6517583422e2e00c89c90faa05040208b8b0af5282602389c893af2c648ab89d7141245d48bc8cdaa2eb136c411516b88ea16944b7835f047e0a847ca85af1f35275e0a989d6990b48ac7d64a09941245aa55ed26f1e4d28268a28153190a45d455e8a09231e208c66d518f8212461673e8dcd1d2604747484a09957a0c7c8c28dff1fba28247ed51858212271c74451759f6e37f427482a70ffd32160a989b722ea024c2688c85104629028bad1c502a6005255ec4e9157932167c78fb705421ffa60cc01f0342279c47a82f1059e0dd41de8402957b37fc6428dcd086620a2049c01f238a068403889e711ea024c07c8c1902d11ffe4498fb48a7714ec55e88f482a7054c7eb914302a7054c8c28fa082a745d40a987ff22f2463c8c65191823a) (q (ReplayFast.packedGroup 6 0xbe0178c3486e3028c0b1810d06e2319480b437191060ccc3b681f702bb40f44228eb0821b028c08681bf0052487c19989c102fa1db404681f702ba0c241b78da6837700a490786150d2621a2086c163014606ec1b885570052185419982930eda07dc5d79019203e043480e45578aae220e014861506660a4c15a876d115221b6119880990021f7e43683088aaf34cc23dc1090052316c21583330eda07dc75c92951d650dc60b180a3037e0dc4199876d03ee41944228ec086e30dc40df8029021600245d48109037e00a41bdc33310ae35421b8c1bf1a6106ee0b180a303760ae60848ece837700a430a8333056a1db4454823310061a045d48dcd21be096c0848d5e82c711ec051c80902c6028c3ef88090376028c15c905901820094199817d03ea279453c82d313d62cd4956891e857320240b180a30aae0c0439f9020814720240b180a32132424c8448883212e224c1b884748147058c0dd880906f60a3c051830120a1028e0608025066605f40fa81f3057218d4051806f151d0ee6153920b1126096c12e84d11b4a231484841638772009419981f513ca07cc16981f7076e058a2abc73f20590ee60dd832980e626e40128333077205f489181f2837720242ab81bb20be4164828830120a506ee2ab8809065206ec3efd099212642248118a0b212d06ee0dd87df204e009419988571f1236a23efc30120420a9c88288d71e52368a0ddd02d2152423488281bb1b5a1f7c7b243298aae202419490992126422484b84e30756224c1b8c96112390ca62ab8329003600348dd8da6865320242ab88b306e216bc1808b8b0652426a522c10b061646f40044371a116341c194d109148a042c129830b001246f41948370916742a484683ab0f47169448e836306f201bc01283330346028c0f9455790121e8c82f905920a641744599013054e4414905825d112636442ab9056916738048c447a38f46429c84b91a720564414905825d1b56303485047a3968e1e8c00d800d241237e484c9093204622cc7ad4df9803600349048df9181a08b40858d6904b63d026fcc22d168629923d1cb470f46424c84790231a12081488289f31b4a303484847a3968e42746fc8c0d0c2e0ccc3d1909b1b52342c7be90268f471c4c257873312361c342d2835f11a20c2400187a3081937e60848df8a13b343c816909d2152081488289f31b5a30348514b4780e6469c50c815f1b4a423c6848b47040a218c84851a79c022b9e0858ae6968f01cc35c48098b0e2d1c78b88091e452d1e7918587045e20265a3907520de4184839880909c60eac0fb8893137e0724149825313192d1e4ca8da6855b00a41bc806f074a29ec1278b47057200b40468329237908be0148615132a0ccc15686810eda29a411745879e460f2601489b900e626541e486f709f64aec19985870eda448e31a80a28c2f448c60886169ec7208c64e49879ec6261a8d2cacb1b1d468e6d9916d1b6940ce819903522da40ba8d0d2471631467e6f28dd718c2377a17fc6530caa0d7417f4b199dc22c64775416180e605828c8c49922e14616006924695df096c5774c0398062c2481c4a5980e229628bbc0110982260420649e9918618940fb829313d207ba8bac4dd0a8d45ce03886b88937126c8a9478f8f1e02328a8cc8f228704246405135991e3094710427d82fa09f2895c5711332277493748379d723c2c0c4c06f03111ae68b98a5904561bd400086b90d6a1a4c41b4fe589d2208a7ebcd1d086641c25a2c4dd12e92c668b68ee6951f07d43408803028a187c2cb8a8e930f30d40fa47c1a492131a0c4c02502c1059e5a2818882bf019c258820714322abc3e08167130e17fc0af8b19057a29ca3e0c0670962081c50c8aaf02ce261c2ff87c09f5f098c24e80849f13042c5d480089ec71ad44654f498212374236fc6df047513de01291a684fb09f4093444989ee11223f7c54b0a8a1fbc20642e5843627a43a840af8022018c0cd84c1015e116c172840c9e531f7c0044f198926415a53bc1f714ed3c5e0149217241e25c622389709d1b06fc6f8c0931d19220e4418e30983342245d9c1091da12e2e1d58d0a962f1a6439b869a9273134449c47818b6a1e02560c25b1aa103e607c80a6955b136c552446d8bf6151c23692308c2f185c58b9122949f041c7b64a179dea28260838f6e9367024c7eb490581263f923d7c25d04791e067a48a4e8abb24142ae460ba0821ef46e042fb85f627822fbc1531f75143e2878b3a825317fc43740439366008402181290bee03ac30587af1df23ac47798ef71dc2282400480b50f011ebe02180eb14123cf23c0c5b506d21ccc4ba823f09a21a0c1498639155a210c57c45f7808603ac6d38a0900850b2604991428087010c16487af1be10b263d78043142e002456080430f5e285c0048b8b19e62ecc3c081f7059221e40838f18859317dc3c081f70592041c654872913e63bbc61a8ef09767301c3bf927697171ebc5d94a178086369c3d7c069004226dc199917523350dee0848ed8851f042476f422d845a0722021c04310f20a3c5c58333004207cc0fa89e504660b141ed880106f5011e11689f2808727843d780151716008419981f503e6010c0238c1901aa27223d7cb8b051e20e43d78021066607d40f989e50466285c06a85869257042c7b1433d9266) (ReplayFast.packedGroup 6 0x7c40c3800d0182006c109822d248e0996859833303e628447704213830e0034109822f248e42c485a845d216d08be923902e842707c40c3800d003630349048c0b11b61ef46dd41f183e2061c7088e4b04ba1b7a0f8c187001a006c0f8833303ea0a4c923902f111e42ba0f8c22f030f006c00691bb0426061c7268e531bde1dfc5338e3e830f084c00d800d2376061c00481072341011e03d810d03e20e2c2078047050a099471f8c8f1c221ca4724917713d234ea132c38b081e0a14132830722ee0094199898721be122412d91711b5d0c1e0128333013607cc0fa823305262022132d02f004a1374923847104ca00442448986850b0a14183437188ce30444bf4047821a07c41c583711c22011c725437180f604340f8838b06e20dec012833321be300c12e8011248e42ba1bdccef205e40e457a9247002236321b8c38b045d07c6086807b03e20dc439f8e1086e31cfc81d84e905690bae3c88e48856b410481f802506660a1e0a781f484cb33bc5809036845f00941998aaf180643c40f94215a40a29fc2b5860f123d07c60b181bd86660094547410d80f6043400d81bd042607c410a85a71e91085600d8da71752006c08482151d760ccc86f825b1ab90856084801b17360dec75741f1842a07c2116c33313820dc40fa4215801a2854215801b241249bc5ea41f18426006c11681f1042608b4085800900362ea408482151d760ccc5a690de842b2e6c7578aef0dbd084e060801b0bce1acc15e832f04260db41258275070e0a6439b862116d2214a0dec10d00f606f41178215056907c60858009175207c2117c21522ea042458c4215845e003400d9209042a2854215926f0c6d08be006801b241208b450a842b021604249378ebb11b63e0a116c00d003648240858b4305d608b20dec10d001a006c8dd8da7021a061e00d81bc821b04340c3873f1e91061e03d810d030e1cfc117828704ca44ac81a8acb209d09968ba826519d90a1e1178287206a411c26e810b154a00940048ba923490a1e5cd8d3084cb40d45109030845f103c1178265050a0852132c40f060e0852117c40f045e0314142841d0216042413280471e0d09962b8926f0856266426882651ce601c41438487090616942dc84a70a9202642a5884100020e845e6426584ba1ebc4f981cd06be07dc185830904ca195220ec10b02123aec4cc84d11cce01c424184891a9632845a69148845f103c1178307083a01c419484d11332011c6948b0121b1107608580471eea331c5108f7e845f103c085822f00e245cc19484d1133241145808cf68653121c24187c3094e2fe2142c0c50d72001414243078d7212bc001840d08122c2c23c88c0845f3d2c7a28a211975061e086807b030e08bc1838e5d1e3e391a183c30722ea042c004802506662ea40f9894d1b690c1e825903509d2151a117c22f056b04248cf422f856a08bc2b889d524de10ac0cd80250666215c8d142b5856a0c1c2b88419008e1c92183ce172562383a15ac22f0ae227545698047217108be2b889d52065061e086807b030e08bc70c8215181a350412d8025179908be0848ebb1e1a2b4c15384e9042f15ac2bf80be830f043403d840f0ae2061c08582150d7245cc0028df71bce15746f94215804a2abc0f8cb2b0459061e086807b081e061c10a84af0d72000c0028409081a230442186c103e607c419782d2842b0424937842b12d6009419981f303ee2d340e44187881e08540848186842b10742578617164a1ae439680030bc210320c3d16d195e3bec78191471d6d043603d840f021a0af40af8a7b1b4d0436086832902e904360868175821600240b1c37900de009419981f3042e07d2086c07b0212042c051810d1c0239e2086c57115a649bc640843b1bb5028e084810b1c0239d203dc07b01463874086873f1c190436718810d057a29ec290415f80e608540b1410d9c6e38ec71e810d1c1a009419988571a6e2abc5d48e2f0e0637aa086ce371c7a38ec718810d1c5e16bc4c2835f004a0ccc184830b0d61043671b8e3b1c7a1ccc039815f137234dc3a380251c020ca447f8deb133638cc6ea8187157a38d436181750d46222a051c07b014604340b0d2731c4104360dd810d0576394c7088bb51a76004430a84f70526235c6f7410d83760aec30a8333056a1db408688a904650436199802910020c241af8615052606fc11f8e1b1c3211ec70740a380f6028c710810d18ca382a086c10b132a37a2051c0a312523c5a051c22f1e4501ee051810d00f6414c0b0802506660e2c81190df1692094c12d9091024e13046d24161804a425c8478333071607cc81181f710ae425494a89f31b4a10ac0cd909080f70434051807b004a0ccc1c581f503e63174809407b82c20094199838b060e34f486f82530a7a1ad409383e70cea12f403d453d9f122992183c1f303ee03141428a6503910a162578986842b0af4142825106e60c1c10a878e82c30584012833303ea07cc14981f7175e34f21b8c025155e12bc4658c1107b2120c23f88651502000c8c08569123d058615e8a7b02c200146d38163857a09441b9855f050a29ec0af899b052215cc4de87cf10a5058615e8a7b02c2369a086c163021a028c1b881bb202e06fc830853d19fa00a4199866d21be2d242ab825320da30dc6ca4557a02e096c57a90df20da)))) (q (q (ReplayFast.packedGroup 6 0x1c450c80250666026c0f981f504660a4c44d83530fbd02d619a80c1037901ee023801b037629a415d807b1fb63f4c7d0833301361db41198fd906a63e14184407b80362c6c00d804703760aec03d8029175206fc0848e851d263a246a383330c2a16bc3b68473221607dc74784891d16191c35088ca80f7011c0df8da6808f006c4d9801b059100b631084ce8037006c03d802d1c7e00941998047016a39342f381f303ea317470840b59ca20ccc01284db050e394a023c02d00f639441998025003638fc0238e311ca604342f38e11040a02d448688811c9612240ba410d80f600b47298615052639440238e4d0a522e1a016c02d00f6006c08684dd004a0ccc0fa8293042e2752086c02504c902c685988451dc100b603d802d212e01ec016801b008e02c485a802907e20ccc30a838b0eda40fc48687bd21be43246df82531102028c24486770d6e1a4c43f84290f2a06cc2bc811f00a62142058c01b00f600b485a90cf21ae3c8c0b18955001100b603d801b008e071c0169099004a0ccc0589093071607d481190df212a096c12e8da52122053c1f2810d1da6423c2ac83f502e9053e14981568163426450583ab0f46408a016c14f0052011c00d807b038e0e2c0f783330c2a270404d8205005a24343de90df04a6220424480b502fa49240ba808d259236e40c080b0816b01ec023802906661db40fb8615005a220424490df04a61ef448683f10426085405a867707ca08b635b86930f2908566dc90f91de20f943fa8d18842736f486390bf07ca19dc68e86a124f100b6199876d03ee026c4e0861500520fc481e8213206e05f4046882706de0c2487683fb005a0e64489903884273de494a8d8d087e31b2102c6150526006c00488d700f6011c81e8723206e1b1475841ef8052410430590d5121a0ccc30a90cb0eda437c0fb8253014622048618489252a19dc21586930c71053e0a78f2282af235c004414f8052011c00d807b038e48f40a782ad008e006c03d81c70012055c2da83ab24ed055e86884e30c2a11d41498157017d053e86290cb0c2a138c0a741c7a11200a419986150eda0a4c0fb90b3038e0e2c81790df04a6096c12e8daf215e028c8568bab2009071e85b90b111262e1c26885c1039615ac368882a816b00a402387bd00f6006c1f88dbd016a49240178915098d02d60148db7100a1bbc403848911961a84349922e80f71cfc00d807b0216042400481631ba101ee03d9175016a006c88740b580f62e6c39f80b482eb00bc48a812680f71cfc03d40a3826e19b429b407b8036028c03d80b5021600240238175021227042a88ebd0b5e163423989731d6a12246a583e519421fcc13e8eb282eb042475c40b58036028c698407b8e7e006c03d80a3803605d203dcf23205a408418090268037028c02380b5038e01ec0f7801b16860ccc42b8dbe83df347c869882f1ded01ee0e380b500f6028c02381ef040a0b9400d8b430f7a36dc6de8431252a0ccc8c9420580362d0c11a8c03179907be02380a300f602d40e3823503de081401782050d6a0c34184835f047e0a4c0a6819d0a021c82102c0250f7a44c468c8db900ce30920f7c07b060e02d20e3c0b500f6028c0df80250666437c0fa825304b609746d29091118a12dc0e3410d9a122a441029295212902d6051807b016a043481f40b5808e028c03d80b5021a009419981f303ee40f40c390370ea233bc4178eb0830f10c494a410d80e60af42af8253021a43c40f7410d857a128205ac1bf0716408a03dc0a300f6161c7188047016a38441f880250f7a34ec0338b43226901ee39f807b0146043405a903a821b13a405a82b480f7028c0869097014601ec1e4903e821b028c0c38235021a3c8c849410d8146061c03d810c830f02d40518f23204504361dc909881471cfc08680a3008e061c4b38c1f08620e2c0848ca1185e3aca0c3c1090716042c733867d106d043639f80a3037e0e2c69e40a38e7e028c08581091ba238046e540a3821a04240518eb6821b04340858109030e2b4c0f8c5711d75061e7008ad30ae239e20bbc30b237904362c3810d004a0ccc0bb823513ca07d416983b71c0905de81581631255043639f8587021a409c0b18f5e821b011c0858333004a07d414980b5205a40a47a088930aa201c4268817707f502d60b18333004a07d40f98681100601cc4dc912280f708d4791404780f6011c08681f11c4202d483084dd004a0ccc1c581f3202e41d40fb8975118627cc23890df00123654836848904a60f940938306816b01ec02381f11c42043420782d720ea41cc837906109ba02d40b18186816b41bc83990750e6641844df80b5042907c6086804700f6084c70f822d03e2389a116cc611c59084e03d810d008e369c1098189004a0ccc0fa81f3052607dc1168acb175e4052116d17520d1084e03d8047021a084c8ba9066842745b48318acb21010436023810d004a0ccc0f981f720e22114761418788ba405a086c04700f60434715818703e30094199838b03ea07cc62e8e0a830f38b42b88e270332061c0858321004a382c6f488571a6a2d0c18f8c891442388a0c3c10b1c0237a2086c047021a0e2c084873f1d55043603d804702123b247678ecd09d2042c4498e6908ba0a4c755837914e5011e03d810d008e061c00d8e4f066607cc5088dd8830f) (q (ReplayFast.packedGroup 6 0xc2c1298c2684670a4c4e2421b83b6085e12991c2842b0fc446e41ef8c4e1d2a0dec62f0a75060e314818283732d64062417d80863e5200dc1c30035010e021803282af06e48b04047808e37fc0238660816b16bc7aa8512808f055c4d980471f7606fc0198f9503de3e840be8fad1d0e3f1c7ec8a33020e002492d83fb00de0de47ea8493016a093a0becfbb136606fc743817d1152336c0de88e904270a4c53d800882fb3f6c7ee8fd90e2a05f47e982058dde4a4408b86d482fb3f647ee8fbb037e289422588691ada05f20f7c1571fba055c0238fbb136606fc7e380331f2a0a7c7438bc717923f640f78fad14663f6c8fb823f03c6470c19c832506c20b848be925b07f645a4249826683df055c02389b300663e547dd81bf053e08fc8e18369004e22a40048ba919b62b8c0de41c789c631420decfd51f1647947e941578066055c57841818b3627b20b1c6b51591055e0b1804702ae44bc2d781811f5243fc889810b1f7e35d478e9167037906060b18157225e144c26885af146615242b5919c82af44bc164818102c6055c289810909a2467443f856b0856112c7488b231d1106f67e08fc51f3a3ea414f8551047e0d7c7e191f706420c241858c1525261b843838548837706fc500895d095e23045b185e50c2e0f7428f416382c644ea0beca7b04a226ec416416382ae04247464157808e065a0a7c15f02ad02d613b8d7880f7137423a4047806602d4023814f02fa058c0dd8f991f6a3f9c7f58fe31f4a01ec2a88377053e235c4ac41bb8ae226642689229030206264a585a5129248c20b1c40f08d6212c31d81530cfa3e547d68bc71fb23f747ed8fd51f42058c38a91f72386019c0dd8323064a095c12f84d109ae454c24184890cc505f60a78033081e011c235884b02a602d4017817d1f323ed47d2829f047e047c038915482fb054c35a912b1f2a06f47d0414f8066103c023846b109602d4039814f02fa062403dcfb51fce3f8c2a8837700f6178c6be41898ae206240c0841909a229d42d2894a83133ecc7db8fb102163c6c0c4899882fb3eb47ec8fdd1faa05f46bc81bb09a229d42d585a509121be20ddc82317a505f67ea8fad14660dda0a7c07302a6026c160815709a22c744cc814e82bf140435a81211206167c5268bfb116a2d820abca7521b6180452d414f82a6105421588e9126e240c790835b074a0d0208fc1e318662a52023c0b50066011c0dd8157023e053c2b88b9b24de26647c98fab17862f047cf8fcb085e10b427391c3129647dc12b825f2462171c8fa411f823e054c7ca8fad1f8e3e8426e8d65138e057a023c0b5008e05f47da8fcf031a3f8a0bec1c7029f3eb47e3818d1fa9011e05a804702fa02d40198153081e055c2b88b9b1f56212c20b8c1f085633645c1861f0f1a436a08fc1532256047a023c1531f5a3f1c26e8471138e124c0af80471af102d601984bf016a00cc0a9840f029e11ac42580c5021a058c0a9810d02122c4c6a387c71cfd058e7ea8fa115c6470a0a7c14f02c5071e5cd913a829f053c0ddcfdb02fb3f3c5658fea829f054c05a8033029e05f401786b503763e7c0dec29f04761cc489f41bb82a635945658fa682af055c7e6417d881e2e6c425414f82a63f1c7d08d65029d02d601984bf163a00cc20780b508d6212c0628153021a05f40c0810b021226647498e8b1cc606262688895226616aa0c0c1091d1d05f674381071e420de453d889505262d7c0f3817586420c2205ac0b502c7451426e81631fb6144c7f54163973613747ea8471248e12640088d78816b451458e8153029e45dc5cd8d79231a01bc53d88ff0526336c07280b4829f057c26e8b011736053a0afcfd315963f820abcfd915963fa2086c4af0d6a260437a8003081902d626e80bc813705340ce850107761d2203dcc2519b9011e35a8a0704ee22e4316403380f602d400d810d1f76011c30a838b05263f747d0803311ae3c82019c9c10666026c01281bf1f8e3eb430a8a3302ae05f4046836f061200cc0df8fc71ece48f46bc80a31fa9055e7e98f670fe61f82086c0b500363eb400d80b506663f647438ae1105e336c3a88fd2816b006c330801b163602d400d810d004a0ccc0f9811f043648a489d84dd02123d8a08fcb9b24de3eac2188fc8821b02d4023801b021a48a408f8189113627040ab8fb919ae3f147e085af0aa225cc23987f30b1a35d42448fbd04fa3efa0abd13b13820ccc01289e50212055c0be866d249202340a289831d260dbc5a086090b5e1634184809912e63a2c1ca81371a8d055e012833303ea0a4c0f989e510d9047e4e083330e821d445b6836f06120c2c46681091d1e45fc744410d9b4e02d603d801b016a15c4086922902120ccc3a888e31d1104360868071245204246128c9c821b48ac0858c29196d02d600d8047037e065a03dc01b00f637fc00d866080f7006c03d80b51f7604347e384dd1fba009419981f5052625d40048ba9023e053e8c28cda823f462c6bc410d803602d403d80471fba057c7d0802506662abc0fa8d79052608fc1b483671e423f5489382848183122492940b580f6006c05a819702123a145658e92816b006c023807b016a06240388a190d720304062828b0666270404d817d011a03f41b79157061204241cc8e93193a351c7458e8f0742204a060c01b0312) (ReplayFast.packedGroup 6 0x34c412b80cf00260424923810b0b3e3742067c257019e004c11786078d6e384212bc257019e181c0848013254e1adc6eb46078026181c08492a70d6e3792303c0130b5e4a9c08486b708e612240858409081a372c8c383e50305170e35b8c8084af033c0d2c1a50ede004c35b41a5917a069412b8ef91dea39bc4f78ef084af069400992a7020e2b346f741a58e3606945668dd8834b1c6c0a388bd0026166c1f281a5159a393c725825704cb004c2e186db0616099457245c38a960444553840a834b2b3464740cf819e178406781a50b472f74605434f820e3d0a0d2c0cf0026051c0d2834f1d7a167c247cacb1ba10d3e08481a5819e004c11791c51c21033e00980cf034a0d3c247801723364502247c0cf034a170c1a7c0131dc23f7c1ae41a58b46033c00981a5069e04240858e791cf615c42d787ef0a910d3e00981a5254e30140848de5052b16bc2398de315aa49ba0d2c013254e069477c8dd9002e466c145c6f51cdd0696009828b002e466c50480130516005c8cd89fb052a041c7b98b93172e3dc40d28f68852b370437a8d6a8517004c95389fb1ca634ec59e8b391c9e392472881a5840a1c5c38c81a504a608f411d87070e0a0a5423984750f0a2d9424784d9255106965728f592271033e06781a5228206940678013238a170a0d4c6b507162f5c1f341a5819e3b8481280cf1a22168c00981a5114642c20d2c40f0026077485a8179215a47143578e3f02b200bc10d85110f1a0694302819e819f168c009828b0352033c08492a7021639ec73a8dcb1936007c73c8a210a2639c4068c4d10599033e0d485a300260a2c95380d119523bcc6ec8ef702f23bbc35a81e121ea007c067434786d21e02068c01305164a9c0838cc31eda37bc87a801f1ee205e47b486b503c2033e16680d1019e2c5c09542cd94b6436c17386070c3e0d3a0d4c0130b460a2c38d87bd021207741a381a9190237946f18a210a260b346ed41a9802647120b5c06921b6296c30e81a90c0205ac7a847bd8b46004c145871b081e07748e28c8f1c9a39440bc8e4902b213443c684150f4710ac4f64775820e35aa38dc013254d168e2d1871b1842042c679471b8c321d1c5ec871b0ea328340858c588e8f1d1c3a88c068c331d040858c688b470e5c00980e70e62168c30c876f0b87004c95385c28edf004c1ae46198ede051c00987750c3204242f3461980264a9c30c878f8212379230cc013021218623bac013254e392c2cd8a0d1c9d1dbe009876f254e1c8a3b7c0130eab4a9c3054751a1d22f6a3a3cf731ede28347b547419b8236f46dc89ef1ad51cfe5728ad113690e5e009876f072e197239bc30506de2b9494f89b48e6346042dd40e79812039c206465d8cba19fc20647259a761c8e0848d2e877747941dd84748e23126452b84728d170a843454703866204ca082c27b1385037604681050596037236dc7150db51bd62da8473091217ac370c25307d5016600c80588dbf0bcc530421d811a09fc10e46c99ad2308488a8f5c8d87041c79f427980c2003c87a40f980c2003c13c80f90119186e361861b1c391b0e70e8e330fe6322a35ccedb17721b6a35bc06121e901664fd80588c47002c28e460ba38a34ea1a3cee7238a182a02cc00b044a18cc22f8623068e0162359cdcb035a39d2358d2a71b95077e0fb81df250a44e2351cc9b238a3202331d2a71bb119869538dd48c5b004c8ac4619a54e34bc5068ddc8c1f3b5c7688a0d1a9d182e14592a71bbd179e9538de0866b471473b42cd89a205660a68159066a0f8c16641bd8a0a118c2b781bd10150dc62578b0b021a28541b8840c8bcb14142b7892514b6180453741e183c224dc0bf81208bc334c481745c7800615fa2d3c4af07fd167e8e28e668b37394c8e28f728b0f06fc0758c928aff068401185890a163cda2b9c66d13521d545e745699d5a06fc75b455f90de436a29ec0710a7a120a29bc0710a6d15760858e7a8aaf3c4c8838ee885c70b8c411453d8952202a29dcc071ee514de24385b921b514d66128ca8879310c41e445219d6233bc417903c80ab075c311834700a9147e112838a8a031374271905889df37bc4ad8f6c89cf30947ad44d798f230946d244a1991e3094718447b80de478a0d5c887011a06ac18b447980de09bc48b444987ce10be36483c10c52274c36e431780d62ddc0508535062d107620e830703c51076708895b04cd0fd610d8e4e84cf099c81143dd9fca43320afc6b507ce073c0af827e879310cc678415f82be05621ddc293189d0ee606f8079061607dc2d78513254e30544b3894b079a079437084ee84cb094c132439585060e5406f439993860f9c35a9264872b1ad41f3435389a236c2063c35314da231406383a68717240c55d8120870f2a847a9437ba0c206fc837435da05e4a9c71f4353841e23141d387750321063672890b5031a432215bc29305960adc0f1808d03ee188a19ac27f15860b3218fc30b127d0c36072829f017b138c05e4307854223da180c27f17790b964a7869e85c319541ae805c85af2f1472542bd80ca17d215dc3e518410ad668c8c791a3a34845418d10855b0a4c42f428b89b62b62143d2a71c610a16013924f08921f4c43d427d844a016a13bc619061109960f282650479099e0df903a84cb0c84388425f92b6095e0fb81d903ae))) (q (ReplayFast.packedGroup 6 0x308434a90b0817b01d4055859f017a06546a98f670002008c33141958ab20fec1fc86190926124421580011b8236e4212810709a235ac6288dbb0b8e24dc481802f06b6291a05ec0751b2a3b0c055859f011233f45fa907503ba2834836860f032a388491980e5042e02f4837421780ea02ac71080012492085c26341958002000c83681dd0b8e41bc150866d03421d2c35f81e7032a0c8406b840313060dd4875460f811233f40ee828b16fe3884186821b20de0e2e35a838b15260f9a2cfc59f0c1e354c77c8eef0926191445d8ca91cde002c5bf86628c1f1564307800b0c330fe41fd842b09264a9c6e08d3b16fe16246b586951b75183e2ac83fb092636dc3f98c788b3f3b0c83581071ea6167c67e800b254e2dfc710459f975a2d6c710906f056f01a42bf40ab80ea02ac00782b720c242248598ee10ab220bc1fc8d11085610c4856822512ae0d7215bc59f1da63b0c77c8ef518a63bcc15b8eef072a3bc43af8b9f160a32a215bc00f00ee10c44e380b7156a13446548dd9221a0adc2f3c31b0441167e2cf9071212a43542f3860f044a18cc03c8253218e1244623460fa0e2179c0078d1d11461d7c8668395218d179e86a90bf18a610c486685e70f262a7c4e383f90912431c26e88ad0a51179e0ee8d1d0ebe16c6863807901be0414932459f834a15642cf85b1044a24fc03c830b0bce43b486545e780f2003c36d83f9254e30ec72545b18b6242644178d208b63003c5e88489092216c484882831146049c84945b197a212442448c53105e346c68c88b71ea1167e0d3800f17a2122424884cb15c242441418835050d132e00790bb05064a9c41a8e48834f15641fc8a9104ae345a0d2c00f254e1adc71040a781ae069c053416ba0a6077467e833523ca28e41498e6d246502ae03a80ab20c242248598ee1105e041c6888c210016033e8e2835c815701d40558ef920ea43543738dc08157069403a80ab1da6354c7618ef5141a124c77888bb18a611c41fd8e6f1de6134426e816b0a5102ae0d280750156089449f80cf20e242546de8493244e433426586b506ad132e6de84218e22431a067c63304a624fc18580cf0ab22f441fc86db0db21aac249842b0dda36e449b8dba819f3654506906d17ea002c145863304a64714710851f241641ba055c1a500ea132c03a81a50156000406784211b2a283483685b10b3e2fd22d8c0751b2a07747108a872466462a2cfd05320e60b342c7cc4320dd0b360f082cd10ce14342ca857a815702ac265d071212a36f468e8493141215d48b88471219a393c268875f02d6431a055c0cf084202ac5fa442197a220bc26540aba0a6365450680ab20d90a2e18d822303b102ae9538c531c4241bc0f0801f0342219c095856b036202aa0d2c07508420694005828b03ba033c2d881ff23ca0cd40f282930642167c829885f2465069603a8421034a0a2c2d8859f020e163c7a945b19b6e1b9c835458fa54e167c2c78e208b3f2f4457084cb8926369225ccd950e2241b20d2c075034a10867698d531d8623bc77741a580ea0a2c06781a5066b041c7ad882f1ea5069603a81a5051741c484a8dbd11de42fa0d2c1a5019d095e847882f20d5069695391c50c1620bc71040cf99fa1b9c63c407580ea178406788a9019e069403a801304ae22f429381091d723af46508eb31d6a16bc38a8a3913960c841af830906164a4475d4257819e069403a80130352042475e8ca11d6616bc0ff803d08ea042c244859f081237442158a8a819f069403a80cf1a79069603a80cf204606944548cee834b01d40679023034a3ac4117caa1069d069603a80cf2046004c0ee81a91b1a40dc60581ff23ca2dfc3478e112076039414280350c4e1e8a03ac1a500ea08bc009810902164a9c6108b7f1bad08be0d28075019e2eca0d2c075019e004c11791290846069435b81090cc1069600991290846042476f85af007a11d40d292a70216122426884b91baa39ac5c78408845f01d40678013045e149c013828b0d6e2a84084825708420cd42d885af1cf5108600985e6866b004c210428b845e004c084828b021639ec9538b7f1bc90a2e2d7822f0212004c12b828b0996356c08583351bc20c348e18f0b04a60a1425e83ea8997004c293810904ae009c2658b7f08434a9c6ed84211bc5132e0858e711cf210860ff92951e5e11d2145c01302161084953828a8843471419a86190ea239ca145cd2f2216377212bc013254e042c351422f8212004c0858e6b238a19820d4c44700261e942258a13247e27b460485df0e7a108426589370999069676f860f1db501d60d28074811733546f74075819e004c03a90891dc2149c1ae91c50e0901d60678075002644a40458423067901d6067822f0026095c03a8ed31df2149c37a828a80eb033c1178257002601d429381a91c624714383c1071eb506a66d2801304360c3418d81a9212501d6067822f04ae004c3058027000e1bd403a87058026041c4518f6f1eda3da487d8f708deb004c5bf802700264a9c7278e491ca2228c0ff92951c9a10ac92784250f3e159a305c287238a0cf212bc0131a424a9c37a8c8f238a330a045c013180a0a1c226808b242508be009822f19e630848e2876e845f004c11791c504ae4a9c72942578026471400992a70c161c44725422f8e8e1d02067c0cf04ae) (q (ReplayFast.packedGroup 6 0x69202bc07508d6022400580a7003a482402b8f5306f61a5483a4057803a002c18c844d1072484c4f680570b3a0bdc08040a78112029c77c8abf0016147403a40a78112002c03a80a71dea3b0c6a980d11742198a053c11101122fd4005807504fa029c50a84af174210ac20682870a5608a423f40a7801620e4053411180ea188c04440a7a54e393c72882d7040a3922044c075014e022477a8ec31aa6004c0dd80d08113022483a80131fee0442044c08917ea044600992a7020e1ff46f7408988d601c4044811103760dec15091e50ae641aa088c46b02223654836890b06f504460098ff6814f01d40538ef51d86354c00980d10b4e099407ec0710619034677c8ef1254e09846ec88170d5612242318ef2814f029c83a8abf0026051c953859a814f029c82980130c15029e03a80fd01a2085c14e8075042e029c5fa8a090a96004c1cb840d10820a2c0c58145020e04540888f6b0e2a20f2068c07500e203442d3907102d641ac839815f1c420c04000822f023a41ba180c28b04360c7418081df86ea068e0d18d6081a301d4038808901fa152c06881df20e236548368261102e1aac8e1848920de118c71041df80e2004c1cb840d10822a2425640fd80ea03f410b81df053b0a745fa830d8026043425786af17421034604852b06850a76132833520e109960098a15095e2c2c233840d0c52461a0efc0a70c761dd45048bf50026077a053c46b020e029c7b44217820e330a07ec07503ba01c404482170b4e15948388d9502d641ac83980fd0002057c710923301ca08bc83782d124162064129854101fd08be0f0802f026228dc095415f8a7a06f4268906f0542224a07ec0750b4e36542b281dd0516456471092330436039418e815f06020b441ea80fd1031085e03a80710112034410b80131b2a41b413091c30d5638840de906e842f01d40ee8755042e41c4863839704c245640fe8e4f2416433210bc0750eaa18ec0ef41fda2b201c439b83ff02de05a423b85b903462ec410f8a3e83bf4a9c45181df22b238820efd1591672392c16b82610db6099495286690cca0c3c18981fd06ca126a068c46b014e41ac0099159254e3922053c43b03fe47940bc91b7175a28e45ad8c3f082a192c01b8035053a14b42f8834909da0c9c3c187c8811333f468e8c790b4e3464130881723861aac2448c8f08c6346a03ac0890bc2029c044807501a2077c75c8ebd0216399c550874f1d59077e084807481a301d4053808902123ae475e80ab844a034203ac08900ea209c0538eb1207a02ac6c681df042e08bc81142178a420fe43198431206d077e141925b207102ae3738eb0814f022403a8be48113029c055800f220202240ef92a71bad0226055800f014e022410b910102120c346f0800f254d0c36084800f22022e04118d2a71bc9085e05580a7011201d4084800f254e44046e940ab814e022405582310aa6077c7748d511dda042c6108eeb06ee0fe477282171dc610fc8bf8ca70616002c10d830c842f3bac1fc842b004e109c1ad82171dcd0d6e4818937044647aa118c0ab04620222055c0a7011202ac08482250aae356a112c55107f2444c2158d5f0b5e144c05ec02724c6252a055c0a7011201d4084810b1cd202ac00591c5254e374a055c0271d9e16bc6a691151d8e328c0558ec5044a374c1d580bd08e908965bf85c7164e079c896823e815747942898293053e134428c8dd2814f022403a80ab001e029c1ad855303be3b4477483f913fa10ac2198ee3194e089495389571bad0d6e03a80890156029c70a423180ea3852053c00f06b604240538edb1dbe16bc87f83b91dad029e00781dd08da3c4c2d790ff1e0a01e406f828311460c7418d8f0b072a0414118808d1596029c6f0435b801e042475f8ecf159603e635b8dd2814f018407b80170596029a055c08900ea02ac07c855303be3b441fc810b08663084653800b254e0c368e28dd683bf042404440f980ea022470a80ab8156042407c91131ab503e606891131abd03462d789730e9e353a055c1091d7e3b2c6a68ecf141a3b1c0558ec501a2002c319825302161aac7348ec9238a35946e940d19d9e16bc75f807b1ba6007c0858e69059a318476440bd81a23b22055c5af1596144c6e984d1021639a4034851903420a4c1dd81e303ce077c65140898156022405e800f019f4a9c8808dd8817b01d40558089017a003c880835c817b02f406780f91542282207cc00f154215641fd849101f20e540cac10711463db20b1cd211a361a5466140cf819e007443b8a090ab2003c1fd84890922132c07c80df05064a9c185883511fa394207cc1071ed5033e0ee80f9217e347406791e509220a842d890cc81f3156407c87f3020e2a847b440f9801e07741fd84911a3201e406f92a724ca0c7418d8c8f07aa2dfc07c40bd9d86041c1c34089815601d405e90b31dea43540ca8a091b7a1084044800121a6058c86682a1112613442718425223a393a0b1d0711b7a124c57581628113022468e81dd05162dfc72783f5061a0e2c8664195a0e236f424980cf003a3d9a067d0bf20e2191468e40bd80ea02ac05e9061216e3b842ac8195215a3b846d783fb07f20ddc0838489085642bc61090b5019e049c858821785422e1a093c12703a2240a0cacee10ab21fcc1fc8d110856002c1ae8b7f0b12) (ReplayFast.packedGroup 6 0x405c1bb903901ba040e005851d069d03fe005828b0a3d037633e826703ba33bc21988230fe6105c26890370ad6296c2f2815903c20b9c144404f806201d47588013207e013c41c827d206e037452c834e81bb40f481c8bff0409013e0188075207e004c33e8267037e3ac40ee8cef06e20e5c0bc8107206e07f47a1403180ea00c4027800f13ed01f62a08102806301d40278067001e44a403a8031009e037408480c700fa003c95380ff1db2207435c83cd01130c2c04440ff8b8610cc1fc86b70a5101f60278075001e00c40848a5300f9037603a804f0062294c08480dd001e4a9c07f881d1baa2bdc1fd40ff80ce30942e140f981de309465540dd801e01f695380f880af07bc1c8404f80ea015c005804f037e007490480dd01d208c49538ddf0d2a372a027c05700ea0374027805500160452027c0dd009e015c005803100ea03a400580ff127e18cc145851f00fa0a3207fd2a71ba637546f089fd1bb5013e02b80dd001601d402792a7020a015600580e8809f015c06e803100ea013c00592a70216449c6e54051895e185c206897d07d5013e0058ba100da005c2b78505233614ac4d1840b0c060364028804f00a9015e018807500ae06fc06e812501fe3c4c6af8ecf196a3c3c2a8890b1e121fcc0858f010ae639ea07fc565037e0774093815f05a205b4150810b034603fc6ad8cb11cee242c8f28f050ae63bf207fc2a10aa2065487183cd0d560fe41fd84d109e20d941b0868b126203fc0f3865f10320ce41f741a3854235346518e6923ca3b142b9890b1d8d05b60df8ec91bbe3c2c6578d59053e1544072810b1652206473a8f0301fe2dc431789a882bf13fc0af810b02da06546ad8e77121614f478241958aa20fec2448a1a82db00040018e6910160684298842482bf13fc0df810b01f639d2093c7fd02163fdc358412580ea015c06e80130ffa08c403a803100ae03740dd80130ffa004c08581251fee39da092c01302023fdc739825f1b9504060df8ff71ce903ee40590f311e9015e0188057002603740af80dd00ae004c0008003006201d4093810101f63afc76e8ed9103a0a841fd8125112503ee07d810b02da32c47888f0b1cee1c9c1508f0508ba224c6f084d10a7905b62a8816d0ffe0fe41b28361086610b456b8cb3195e1ccc62a82a1079a062e275868881f707747668b271d92235c734845d03ce224c6e9832109a2068420189e701b2202c1ba80fb059d05b62a890e307f210cc65741278062037402b80750026040400081271d7e329476d881d0fe61ffc76a8ed702d608ba093c01302020004001816b02da03bc0938cb11dfa1c9c1178f04824f000c2a887ff07f60fe46128489085632ac0938cac82db3b346518dd314423b1411787c71d8d05ae0de856f08c606b42ec83c716f1057e7898ecf196a307c76f405780ae057c03a803101ba086c8ac8dd51bc2320460f8dd282bf015c03a89b502be285425782650c9a43720afc9b503ee1cfc13b41019ab635346a78c1f18dd015e01880570202042408ad2a7020b228c6ef4101a2b201d2067d181014f10248c3840c80af01d418d831d006203741828057020a023405380cf254e1fea02bc05700ea0374182831b063a00c408a810100fa0a34046815f03ad04562b784630a0a1fa42ec84cf0c4214e42df816d05ce1a5a02bc07501ba0c1418d831d006207741b88057022a01f4146808d00fe057e05381f713e21fea08ac3710cba19f40ee8ab1022a042c95386b2822b01c40b7847d0651015e18e865d063601b4282832903fa015a080d2a70c36378c6ed8ac71ba503760848030819f15bc23185050596176434f87430b7d029e03881a280fb1af410f835680af15bc23185051346129c5d88603043e0372018c05700ea01f4018408983ee076203ec00f00fa033c03e800f1542041c95391011bdd01f6007807d1da60454033853480fb003c03e8067225101f6007806700fa122404480a681a3424c4178d1a814f003c95388a30d6e3932044c463014d01f61f88bd107ee3f5c84a403180ea0224018800b003a482429d80750062002c044801d241206fc03e8ef30d2a39ba03ec075011200c4005801d24120342018c075011206fc02b80311df243546e08d2121a2156448587f32196430c08385731ee500c603a8089037e00c46a98ca91de60a84485869523ca3bc473785731ddd00c603a8089037e015c1f8856500fa06540188a0880fb0fc42b28ff7006206fc6de8d1d219a0a8448591e5218e15cc85f4031837e07742ac8bd107f2122450d84ff09e20b4418380ff03c620640188c7900fa08ea044c0750112002c080811581d2198a080c62301a3002c08380e9254e37ba044c05700ea022429d80d11cde04441b4806d047e0a7c6ec40d18e0e28244178216814f4a9c250408980ea015c0388111014e0fc40448101212a15645e881a707f212242158483090a049c268867301a2424a080c07500ae01c40888089014e00041f880ef0202045468e8fd702be08bc1ee8e4e82bf08a429e41158ab22f4441783f9091210ac2418485024e13443398d1b01a31a84345408981a2022408a8d1d0e4e431a08ac559105e0ddc68c41119952309476940a780ae01d403880a682030fc40d390be81a342546d28f812121029e95390f5094102266de882f18f1015e02b807514a6))))) (q (q (q (ReplayFast.packedGroup 6 0x9f400580dd0112039c018807d0bce1e6c06692bb2252090c572831d018e02341de87d481bb11343e5921313da177c61140cd8062002c073808900fa03340028423018e16140a089ed08561164930817f0a2201fc129869b01ba041448e810b0d910416937810520363082082cab50c6d037608280dd216642bc85b90b104be38fa06ecab50f4e3932066c00b225102260058787006101f63cd837900de1fac4ce8a7b049e0f0c3d48221011901d60b6807d00262fa403a407d82da00c43ac808900ea2fa40188073133a077439c826901ba00c439c81dd0236090403e899f123101f639c80cd06061ea41e1807c823700c439c826900e626745398373011a0c6c0ec83b506b21ce41348073133a023418d80cd22b20514097811b0c1a29d20b6c0310eb202240afc073133a1fac44a815994f609a41e1808d0f520cac8de408980ea02240188be9024b0de403787eb04a2093c14983c303ce1ea48ad408980621d640098031024a01fc572865b03ee0c74044821f011a22941b9824a8113049457281dd00fe49940448030828b004c1848245222243d401381af018e04ba093c109194d0496009803104de039c398865d01fe094c084810b1cf6351473b8c21150639ca08acc21007a333a07ec8df028a0cec20640c78fb6287c205407580621d640188075018e3b0c0838f5306f21fac44a8a7b05260f0c0f387a902e9031e0188073133a0774009873904d2031c06ec28b011a0dcc39d8a73129e03f418440c780621c7c244873904a6040c00981dd022a26d448c834d061200c4066871f09121ce41298103022a07740098919136a0d341ac81f704d24a2c06380dd004e444206ed0992122205c84a40c7a37a094c08180dd22b2031c4f184ee81bb46f457e812f0ec2037208ac0310e7209a4129871f091201cc4ce831b011a0dcc5398293135e47946db91491c91040e68e8d19102e348203ec9ab033e04bc2d0840a80eb00c403a907119fa41b483a807d02060a4c0f181f70f61040e1388249131a0d7c4df89ca80fb41d48308d95222a2a0c2d289bf04a60de43f5896f131a063c7108293218101d6018807500fa1d640098031035242248488da5020a4454129891d131a08cc8dd407d80621d6403a80130062077403e89b515ca2464129834d020a009c888830880fb00c40ee807d00fe4994044c2ef011101f6018801301ce1cc418e865d01fe040c18d807504a609a403e808d035607fc1b98331020a260c08a8027088e1454212842b09de2efc0838a1d252a3bd208ac94f04a2001436585e90d3104168449091212a3694541909881ff0de407f41039a2231e468c8d2121d2330a07fc06f02dd0226182824a80eb00c43ac801300ea0a2c0188089136a2b9410f826f011a0dcc0fb827681130c7400980e7011201d4145803103ba03f403f86a5043e46ec04681ab06e60cc412592bb166a4ab409940fd802609a45498357244a250c2044089802601d414580310eb2039c04489b515ca087c1378a5d01190226018840f03ba0c741818305129e0d141258251152600141ab86bb0a220b942f48a4702661f6c32a4075802600c40ee80750c6226d4572891901ce4a341e9834d01121d2406ec871061101d6018875900ea022203ec07d1b6d022604480c7215a36dc85e8aad2175031e21d81ff23ca28e461f91b7082a00dc190856b15161a0c09a89cf1c9902266888c791a362ab468c407586360c74207801300621d644a780e700ea0d141258253056a022460e807da15a01f485f40899b5e491c69d407da1862a0c85d407586360c744a7801306e6262c0468269049a01fc035928d0d3a03d4288403180ea031c033800f2252031c03a8031009f003c03e40318062037441380c7001e013c07e80ff1d723af475a8eb71ba21b6c044895a81fb09e406340dd80ea294c063c0c7009e00c403a80dd01fa209c081800b01fe042c28e8e66820704247558ca10fe60fe4759843302163ab42b98e6681fb06ec07e40dd8062037441380ff1a963aac1bb8eb481ff042406340dd818e0424009804f006201d475c8ebd1d6a3adc12f91591ba1031e03a80dd001e03fc3dc807d818e0e9c03c8283220201f207fc07501ba003c0278031207640f482081dd20722ffc07f8565104e405c36d830b0206408c880841d05a21a3c0fb899303aa0e743954103a07a3ac45708521127e40da07fd03d001e097c30340dd80623ac403a80dd204603fc81c81bb104e405c0838f4320f615cc67787f3206d03fe0188d8d01fe00c406e9023009e40ec81e904100ea004c12f87fd1c210376018804f20823ac403a840f01ba03f480b81030a4103f600985a701fa014206ecd8d2072037407fc82706ee405a06eceb1207640f481c81071e86004c12f9209003e3842027c03100ea19f4027800f00ce294c06e85691d5630948948ca081bb04240188075009e083c52988270cfa4104133903d202e40e41fc84310db6148418f9036809f01d433e8031009e041400580e901ba3ae46a58569022a3ad475d80ff0ae23acc09288e31d55049652c888c822b1ffc75591271119041602780750cfa00c408280dd1d7215a460f8ca0820b00c40828bdf009d04160278075037e19f401881dd00260dc41cb80dd0ad2328475d8a211d66042c0fe8e6681bb0424027c07500623ac46c6804f104e) (q (ReplayFast.packedGroup 6 0x5e4018804703fa3b4c5c28a231daa3b5c55c810b015e39aa0fec0110062011c084833d07ca060c51190910982029a0bcc1791982353a0bcc1091982369208dc0c90062011c0bc811b053e2e1451181fd0442042c0848e7b1e023c241f280ae83fb2e140fe81091982357a0fed0b7218613748ef8471189634820bcc031008e05e414f8b85144607f4110810b001204240f18acb03f20f9465342218062011c00881e3248e07e46c590ac83fb07f4084821fa3862b2c56041fd853e470c0f1825b03f236bc8c28c7882f305e400881bd1bb20a546eb41bd8062011c08381091bde393c1f287f9108905e601880470e4a096c42d920d192a04bc6ec8ddb079e375a097c109104a393a08dc78f1ca503260bc81bd0192046c82c82a10072364443c91d519f5046e064811b20be14142319159035a0a4c46b8f4f11ea025c3128d908237032482f823503ba007c08d905905421a5411f8f4f06be01a40d0896f145e143c2ee88f50a3216ec17885fd0e060b3a08dc0c920a6414408d905f0b5e11d401e84d1091204bc82b8db120aa206c1498519231104be82f825d0f5e043c906835f1e9e04bc67d411b8192417c82990511b22216c08d905483c31ad40f0411b8b5e00f423a848906a6046a064c0c903fa087c110887924be0f340fc921c8443088401c925e8443367c6d08d9b0ae249bc150873310560f34353842b0d121bb40fb87c51b2d087e036856f0a0a118c10f801f22b206b404b88f522f1087e0fe81ad02d60a4c015862502122eda0fec21f20de0a8401c81fc843f06b4149862503fb365443c91d519f907862ca8ac50af505660fc8c3903c2078a064c1fd1c2a07f410f80c90442056492f42218442420401c8da081930ae443c80310446144c08584d104521464149851309b215c42d7803d24de03242a4422980620022064cbbb0c4a2c1c58180c88447367c42d90770a2600f438884d1091236c483e422198c2497a10fc1fd057200c4289810b09a2002428c8d892439085e6b38d990abe365a0fed07520c207f4839858f10f233f410b91d5046e483210bccfd03f227cc836872920d60e0c8ea41fd9b2a096c0fe86ab20dd07f683a90610972365442d906b04b607f410b84030bd63d4a10bc321147a30d20fecd9504b61e5a0dec03102f23eb4018922882f305e456681fd042e06f210dcca5146a3b6210bc839042e04240b5803914aa32ba10bc839021231bc0fc89f31aae12bc23183cd1ab106f641c81bd195207e44f9821715523bc20dec839037a086c0b58a4e84370f340fc8bee837b20e410d81bd040a20941e681f91a39086e63c81f913e636e42578463079a36ea0fec1fd043630140e0421b83fa00c40948da683fb07f46028a1704363be46a98e6f043b0da4881421b820e20946b541fd846a00c4094800917de041c0fc8a2c8253007c0d0812882f32b340bc41c18062369a094c8d3072204a42dd417980621e640bc883902d7007c0b5417982f230141074179806205e40fe801f0f32087447481090012327416681c083fb00c458d4179803e00c43cc8fdb1f76336c0fe821b02f200241668fd2843b00c40848e8f1d263a146a38e8b07422a0a10dc0311795085e1e68ef2841f00c4004803111d108168668ef3104a36ea0fecfdd1fb23f547e38a0d1af107be6ce8d4d1066365a0f0c321055907060188e8302f23a220d5c3150db506a601885bc821f16d41b4810f1175069615886fc8347002c513419f8046142c070417f852621ac183415989b60a840ac417585c6396488c416f83420c5a0b6c35903a9059e0078079050613040b3819a82b310546fa81e2828b0424718412f81ee25bc49c88f4824b04246d2411b89323c62027c7b9009d04566c68493205d034686680d11de5037606e8d16820b21e46eb40fd8212039e0858c9a81bb42fc12b8eee818f33cc61040ab82123b1203ac15900f900c6018807504e60ebc03e80e7015601cc4d68495133a031c06e81d5094a0d641a6868081bb0c6c36f83e6818f01cc4ce8273135a2bf4157888706360754111893d00960f044a840ab806201d4073827300fa128c06e80ab018e311461040e784e6002c3cd85e70c66076c18e83e7043a10bc1b982c10765037603a80dd01ce042c03a80dd01ce00c4139807d09460ebc0ee8be700261c7407e810481cf00c4139807d01ce04545fb803104e601f425183af00261c7407ec65b038203f44f6840b0c3e16442c2411583ba3004082c2730e3a01fc1f389f524c9039e13981dd184237bc7a9871d00fe0f9c35089f51076499435a8f6c81bb00c403a827300d6306c12680c305260c6c87e81d481072fa45fb407d86f21b3203ac03100ea002c041913700f9020e3ac803080eb01d4018875901ba039c0af80830216042473b8e730ffe3512041c105020e3bd46a98ef919523bc46ec80e5093a020c0a886f8820b35ac7378f6b1f023dba073c03101ba01cc03a80e7190a041464280730212042c64d8c251cd504160828107022104162738cc281cf00c404f80dd80621d6403ec07500fa00c43ac8125006101f603e80ab8212042c73d8e7701563082066cc21022a124c638407d80fa031e08380899dc2354c6168ef880fb30847378f6b24b63dba03ac075001600c489b80310eb201d4018807d011226fc03e8be91b2a418488a906c8113) (ReplayFast.packedGroup 6 0x2e1469d40e38b12038c450844d1b2a216c83540e381c61624215850b03f22ff44618d95174a36da071c1bf006232a408380e281a3016c06880fd037e044207ec031037e26ca068c0d101fa044601882c8820700c448240fd81a200c4023805b0b1210ac07e83f1119a0fe207ec05b01a203f40188047021600245bf8011245103f6018804701f3042c071c2b70011034601889b300b600c402385890856115c02d8031008e1624215844b089a3f4c66d81ff224a3f4a02dc0d1010a016c07c80fd0212042c40e8e6b07ca32940fc89f301c63b5a07ec10901f903ce24e80f31f5d03f640e8d4f07f20ddc42d88c3007210ac76b8ed503ee240c76c40f9810a034407c90951da60cf418a83e507ae342207cd0951b4a209476940e387f6122461c8a350fe60f5c90683210616094c184867906de1cb476a81371db1034604280311f7603260188196815f07e42198380814302848e1825b1ad643dc6e040a19a7637bc10e8e528117323c6608c78810b016c06480af010a0284045806701a2038c0778c2501f9038e18381e303f2178c0b140d180ce30942f180f917dd022e071808b01a206e467f820481c704240858d451982372a068c0310116470c0dc89f104a6276c58440a180e202840778c25152a10b407180d101fb178c0ac914319fe45b469240d1860e079c2f180d081c701c461280ef01c6178c07ccc252286470c51189f10212094c0fb80f9112e32b2071c0710bc60fc464780dd053e288c08f8d18814301c405080fd01c6081494b825b0212470c6ef40fd80e22a5421580ef020603f412d88c30212470c0fb82ff1bb503f603880ef020600c4391829f238603f40dc41038206096c8e1812f1bb1040e0188d3b1b6e0a7c8e180fd823e046a050c071028e0fc40188015184a02840848c6f19821a8a050c11109ae209468e408580b6032405780a1010a01b443c8103184a03f40b14159821232ba042c0a100da056400b8085030a038e07190e0830b46bc10240a180da028443c8103184a0e340c2806d0642007c0d088d91492234c2cb83890b720262068cd2119522ba468e80d11a3e17244229199062a156436c82a10e660c9412c818a830b438465781091a35040e03683f108c62dbc612848907f61e2412e83e902060734369810919610286036815901d2028419081a113922364020856b120e23d2071c0ef054200e40c083fb0912120c26884190d1a23c43718dc48143079c14981a10a3202842688041108d0216036850508c612241fd818104b60214071823a8303213458841759bde235c729415980620fc42de40c9806202bc02d8153008e118c24483f114660fea057c0af00b603240ac81750aa61a44084810b0576329a0bac1091dda354410f825b220608ec0858dd706be0a4c610806903421fc40b4896f0a32061459d4159815e016c0648ee10872041c6888c2102b20f946d74159904a42ca082c105194d048e68985c91a29044e6dd88971b6d04365118c491ca502be02d80c9015e044c086812322ea37943a78de082473be46ec8c53170a3bcc6b28eee821b00c408481070012048c086825b238604ba091c1bd00c60a7c26e807b017e254c89f4113815e044c09180772226216c01c88f90c4a3bbc4a08204824700c409181590216002443c817508da32c20accef918a63bcc1a388791cde056465441239ab6354c3a78d5e822702bc0848123021a096c249808702260732091c0af0872041c08483f1006200241f28d211a3a007c62981a7059a346a086cdbd1b822b848cc8bd118a608146158db6815f0fc40c08109021a048c624818d1c961e2486391f713aa02bc3874181830231242e28ef882470fc4084810d18921e2486383fb0d222094244812283033bc478483f31e0d048e08490c71a3220546dc410da196496c86a40c98062451402d8031021a0fc45198a8d0191043601883f11466043443c8046821b0fe42198a40819335ec2368d78815f0a7c8e181c503c5016e02d8b99019202bc02d8031008e04340918b8501560a7c041818101060a7c0f191c303f2096c67f8d9b07ca340a0c0c6b50a6e134448040ab815641aa091ca2317d504360188047046a07747168e1d1c42043471281231c4638ac0c089691c4e224c26888c5007234d20c0ce2b0ae2042c6f489070a6d048e0868e250062011c42d8d35118a134420a85e310610436018804704ba00c40238dd3233238a202dc0af00620324023805b03022e1411084af03fa048c08682230212086a111d093146a3422110ca231dae042484841fda11e042476a41818062011c0c081fd156612bc1108123053e470c0f1825b03f233fc63d422183fa2acc01881b9008d07f601891c3018a046a0c0c181021a060455981b9970a470c12d8b7c830300c40dc91c302370e840848b0880b7016c08d80c50062011c0c084af024607f412d920d192906060188047161e483464a800d0246117c0c0920683fb2acc392405b8062011c08d81b9021a2c3c0e4920d03ee016c64a411b823605e69388e48823700c402381fb10b627cc3928ab3037a3772057c0c9015e046c70a9060823700c402381610236414c08d905f170a41542d78a2320ae11d401e84d11b9e140208dc11b057241d208dcb851446046c565906c82372b2c83590731aca117483740af8192046c01880470c22))) (q (ReplayFast.packedGroup 6 0x42fa068c031019b3a5c0848ff48197042480640c5a4ba3ffa05bc109200d02d68bf91e1252902b624287730905028e3ce8484814300443be80c4811f0424754408b921224d425b8191118a176c056877b01ee032a031c109193d01860a68e070d35016e2618cb280730344030805b011e022c0318039053e288c5c291c323ee44fc085810923aa094c12d832106be0c24050896d019a32b2050c1bf1abe35640508d711ade15445c340a19aaa15cc6ab403980c606fc01c80a1146a19aa050c96d228500e603181bf02121c9401c8dde80c700c4050829f14462e148e1810b02124754129825b001202d403188e5194e018c4728735016e34b469380a31a5502de03188e5170232c205ac0b51abe354462f8b811b8502d663f8c77170231f2050c031014202d400e88771b4d02d605a8109190228d472f8e451702396a05ac109190207e490681e3046e379405a8dd68143028408491131bad02866a18d39170234fa045c08f01a2016c04581bf060e02dc5118b85238647dc89f91d504a6096c190835f061202844b68d19019b12dc0c888fb0fee0242050c0a11b7215cc6db40b7837e393451a8039191e25b469d408b811e0344030805b011600c405b8307047e03348ea80e3003a21dc00488d702b642dc1d590d081c734446908d1b1416347a066c3071c9a05d451a806311ca323a05bc08b006202dc14f8a23170a470c0f191d504a607dc066801d10ee002446b90cb112e430a066cd17112e346205bc08b00ee00c47298e3f021a392c1a3800900c62394647920d016e4754129817f1c91022e018808b060e08ec12d8b4b1b8236bc0e38dba81170444045801d006219f4066829f170a470c0f1825304b62c240fb8112819b34ec7b38e3e811f0344030805b019a038c43c9101011e06fc27f8977032a042465881f9146a27cc781408f90f2008c0478105146a04247878ee701fa3c2a082c879020a042465a410590f2023c03b80b3020a04246578ca7195a1aac01e85af1e8e094c24488af1235041632c8c4902460412047c58908560fe41fb8967021232c40fc8c39241a0f5c0f185451e262dd411b808e81c7016c06680d100c2038c0df897710f204dc0fc8a3513e6431209bcca9025f34642e48d1c81c7016c06680d100c22c5407181019df234840fc8ba281c7038c08082a1146a32a468f8d1d0ab22e1a080cef3219a148c68d40e38062162421583f907ee12240718d11101e3b82071c58910fa164c28583f118921e246d8834708d223d400440cd80b6034403080cd01c604040df810909fe03a43f181951ab6216c01c8efa82030334080885b007204248898ee711423b8a080c1091aa208946ad40e380b6034403080cd01c606fc27f87e30202216c635410181a236dc6a99121062a36f2071c0d100c2016c066802301c6216c01c8f67215a228485840e380b6034403080cd004636bc080825301c62202080c6ab039236ec0fd88a11b6d038e6e08daf189236e424486791b7a1c4c8728d52819b0fc401880cd002a1ff2066c0e30216008c01880cd03f228d4461800916fe171c6e48dc71b6603f64088c5a819b0fc4066801516fd038e01180b301fa31e407180390b0d03f60fc8a3518720f5c46181e31b760c84185829310fa142c597869f0e420c22071cc791ece3442030c0d100b6038c07e810100c2007443b8be880c3040403081091ba6477c65140618202018411a81090106328c0d081f903c60a4c0cf8b26820322a43d580110212040401881dd0a4e17ca080c1090216078c1e681c9053e08dc0808de51bae02d46ef40fd81c6034402d813701fa04bc0a3825b0072216c8e18e271c4638b40df8c5f1c3d051e07e812f0212353209bc05b01a2038c07e812f026e00e4085810901d608a4034857f1d9104de07e812f1b4207bc3f18c5f09fe364a097c12f098604dc12d885b238649c209bc12f09862dec5c28724825f003441c811b96fe070207ec0fd023604bc12d8a5523863222097cc7523be34d208dc0fd023607e409788c3146a366a097c0fd023607e446185890856142c07e811b03f2008c08589f317fa085a08dc023006207746828c7504b600e4461823d1a06110c1b485890a1649245c78cbc81fb046c07e81f9146a230c94b40fd81fa00e40ac411b823604bc09b81f91186078c14f8724826f04246408cc118dd04be5d2811f174a07e44618b7a823f0424655411b8236216c5c287228237142c0df80310236479408582930a32002208dc85b01fb042463740e380b6034407180fd003a046c43b88a920ea41bc34a8f528237038c08d906f0072365208dc0e30986051c635811e81fb016c06880e3023603f409b830710364754008812e81fb038c07e4147846a07ec1e6897a8237016c06880e3023604de8378a3519f9046e02d802301a244f407ec0fd03f228d44618dba81fb31e401c8d1a81c703f40718b15006206fc00e8877001222a483a90f71c4103f607181dd01fa046c09b8cfd2466475209bc011025e07e44f981e3053e392c8bb8e48825f149c68b411b81fa07ec5c28dd9108a393a07ec0e30a1603f43d58cfd20d607e44f981e311d641b207ec0e30b1221f42c9850b0c7607ec3d58469114a1cba071c11b01c603f408f825b1152470c710411f9b2a130c6db411b81c6022c088c1f9118627c469d40fd90b6) (q (ReplayFast.packedGroup 6 0x23d4212853f119108b60848225980a327a0a6d1750299082e1e883bf13d507be0348a2e82e300140b841cfa1fe3a742d78ea882d73a9c7548e9d0ae21064268926f0856073c74d807112d605ac4328ea31d4245b4399916f0e2a1754896870c82d7352464f81ef1d42120c243816b091216942ea86f924a63a520e7c40f08d645d40e741ef9d3a3a9c7548571021639940f78c9f236e106493789dd1d3d07be60291270baa2b2c74d41b789121b820bcc013248d05960c6849302f2128c6c140d980d206dc53a82af02ca1bcc06c409d813a26b20f6c1bf1bf907a689e8d4883b31ba437586d10e1215220e8cacd180a0c6427f880a839f05d42ea40cb81963a920dacd8302fa06d480484af1d3a209408391991fe23ccc129813d074a3e8a0dac8551d39017e2a58a9708560c2c368805e83472b342ea417982f2400a0cfc1531f2105e6248900882c334f4811414b9fea3ffc218900680f3402c80788932021013601881a319c900ce01982a500f21844026803302c20cbc01289c1125a19c40a58e4b1ca2323c7248e4d087648020b0c33300f218440198025125a19c40a58e51191e39246ec843b236e20bc94a856b1c4207dc5a0807f136a2dcc90c414b8c7e15c40848c81236e376a03cc0330b9a01e406fc31d036901e61998079006600a43b681d10ea501e6019804d054a00a42e681d5041608443658333257e0c241e2876b0c6a4af4046869706de141c95d898280a30ccc5a7404d8ce2067c01980df0026013403c816100a2052c6468e3f1c8210ec9378e46829701e40268161033e052c335817918c21e4464c417998c2395a0b0c0330496037a0a5ce4d05d6323a06fc033054a013403c80df02c201340a58251191d052e019896708561c04219848b19321bb462a8c9681bf39346498c1f1c4d013603c80330c22037c17e804d03de052c0bc86770cea0f8453c861482f300cc13d81d103d22be20a5c0330c2201e406f82fd005207b4106841304fe0cbc3088029006607b40e78752809b013403c861101be0bf401982a502961d8c11281d902f23d340ed41d995f21db40eb81d907fa28aa112c033009a1844152807905fa052c3b1822515f2074433b422580661d6c53c872d0cf609ec0e881e985a60cbc3b6417993a6160c33d414b8052098426686050c3e1d9a026c6110066297c0fb87b3085601e4009802915da01440b382a502f24a5472e8e61192e39446a08e470c9200f408485130d52125c26f804c81bf00a40198211029629c49348351077a090a03cc0790c2207a401980df042207dc15282251caa325c21d86490d4227fc20a422580660a948a882250ce2037c0fb8c570066037c10886711bb620bc7118013138208ca112c03301be084433881f7054a160c1f386a1044a191c7244225861619c401980df04220a941128c9104aa3202112c03301be0844510927083d300cc06f820d058e089410882a500f207a410581f704fe2b94338822d04b2191c350867507260c2212cce331922388c4178dda845b38ec6f18e5515c238aa112c03301be0b1c18e8ba681bf00cc06f8281063a075206fc223006501e60198225006601e411680df04b20c0c95f422d8c2a00cc03c82a504be0994116867684cb06fc13086930991098644f863884bf00cc090c281044501e60df802904222bb49249269024201e426382c70eba09fa112c013050a12f4112425980f20a0c06f82a5058e2e9c3fb83e709760f643ca42578f6629dc52f4251905e3762125c0130ed106ae2aa81aa84930c640df844b142a0612079c26301e5090e16986c10ca1052e108856104e6052c309834b03a908de1978c86846707640ed8281174d08c61db82ef05a9024e0498dfa845f1a043a281ae844b088c1408aa2807701cc539803b173905b627d889c826704ac09992ad06aa05b2111c02522ba2704046832d13822e9c0f941b380e208ac25788d114b213cc2db800116aa06cc2028979163d05be161816e84430ccc1b7821f863a0c2210dc0430ac201cc4ce85cd14d5085e0c7839a840b0f4c00c832b027e04c431e812a83ff094c03e41238246093c1288275129d07f6047901083df158403988bf04e626b424a86d703de0e4c106844903a907be13983cb0db906964d683d90ce9053e607813c813701cc04d81a5044e053a0d2c2c100e60d0413a81a50929071e0848f6c81eb03d405641c580de29ec1bc807d074a281c0dec26d1ac503c61bc8f3c818703c40618275110e29ca078c9ad01e212520dcc10b197105060498f9680a705045c180531e6106b67218cee833f0a940194197802627820cac2a50085063674d90028317042c088417f9fe2040e0848e948203010c7c640998202112c0818ef9088e06ec336856710fe3e2c2bc85150132042c6188e7b0bae1002081c10302124352081c17f0896148c081417f8986042469041018896040c2618101088e05fc0c2c86913be1b1c1f186ff23d62bfa0bfc44b020600e40df8869098600c4013887f1bda042c4d8800914f6363c67c8b3f2091040e01881030b12011a042c031010a39fa0bacacd0251058e0858e6482b70424753405f80be26d20acc1071e65053626e92471602003467241478072407a09bc1090ad1048e1b683730681044e7998111820e3a72086c2c3035904160858f3a81ef01cc2f740e38212) (ReplayFast.packedGroup 6 0x29600380311be2055403985f503ba225453d837905da056405281511969056644a8a7b05da001c0188df100e617d40ee8151196502961768293000e01cc0ee889309a216ac052816907861eb20aac007006237c40a6807303ba17d4657810b1cea225453d82ed02a3027c2fc916b038a0a420a6cef7000e00c46f88ef91de6016c77080fd1dde0564654814d1bb20aa408e88930bda3b4a0a6cef902b232a4399807316d62d9c0758ed3013e39bc00f821913f23b0c6a99243152a053421685a50b5a05442d48a7510ba1d9426887e511261f64343405b81fa001c0188df108d6016c7778ef31df23bdc0aa8ed309b6224c14982a90efe376473785190342143c1b1415581323b0c0ac8ca9003a27e40aa4159800e07e44ad8dd900d617d204cc007098628940ac405b80b6001c07e816f006237c40ba809918c211ac0cf81cf9d7e3b541e78ca4833f001c06cc03103f230e40e583211489016e0b78007006237c407e80990b5e0eac0ba840f01b2016c6e98ddb144a17d46c2405b800e01ac2fa805b0e66261448d835f132e094c0e6830b0d9e4914184405b9d9a016c77f40d9813216bc1d58671000e02640ba846b0062008c085800918b603642258eca81b33b1456680d8813305d40038f011e2a3b3c04c92b11dbd05d60ba8f1525623b7c0cf8cb5003a27e47b38d5e833f001c88982bd1abd05d600385af075625cc0ba8de31aba01ac43c85f5196505d62d78973075631844c2835f02ea067c6a78d5518be31ba0cfc0651aee281c43c8ca5195a1244626846e82eb001c4c2835f18720f5c1908b5082df001c0188df101fa3bec78785af02de3b640ba8ec912e6317c6ac82bd195d05d6003803102de3b6407e8efb08d6112c013856710fe042c104800901b225c20b7cf0d000e00c4787846b081e2b2c6ef806b07e63b2410c810b02cb05d400441598bea32a20aacf671aa505360398007152a09ec48d84d1082216ac0cc882b09120c8c2ad83fa8223098c24e8377039a1b4c33440fd800e00c46f881fb03c60a4c0e48253135a072c1858859064246f400485ef00d6042c6ec8007006207ec42c881b0396256c0e4832105260c2c12991bd1de626b46d34007800e009407e83331322055207ec043000f001c07e8112800f032c07e800702fa3a7403ac1ff2331001e07e80071fea05640b28270800f044407e8159031a1d646c1800700ea05bc8048499090211ca03ac01301fa01d40ac818d04fa1e1c803814d0ba9001e07e87591b06004c0ac818d00de290c00386a504a607f48048a830195044607e807502b2063480581111e66067c7fa8a430eb240245568d82833f03f403a900b02b206340b292268223044407ec0fd171105be13981ce81fb086c07e81e902de004c52181090efa175403a8159031a4644750416f80ee01d4207819f008e30140b7421b82123a5c0ac818d019611b403a41e9821203f46a487591cf903f606581c300ea05640c681fd0b5e03f43a7810900f6042c2ea80090a8e00ac26881e900ee05640f7c01f101621bc314918e83d305640c6807509b6134400f851903d20b0c7fc40fd82b206340fe80cb00ea03f456585d481fb05640c685af00ea042c78f85fb038607bc07e8f3883df05641a28379001103f608482251d2d01d6062802702b201d407e8009021607ba07ec075018a03f4142804681fb03140f78159031a07f410d80cd01fa032a10dc1fd03de05640c68243043600f2121c2090eee07ba10dc06f000e00341048159031a07bc24c8a9d03de0de403780c5074a01f453d80631ac209b41e18109011a1fb419582d5237a3e2c1858af3039507be03a817d03160a0479940d986f2090c4b781ef0a122aaa03ac0c5038601d410d80d91d39086e062801300ea3a74085847b1cc901d60848075001e086a03ac10903163ccc23c80750fd5086e0c5847b1e65085e43c8d8682bf309464f4159842e086c74e8159042e086c74e815f1b061d64150817c82bf085c10d8e9d00ee085c145817d042e086c0c5815f1e650a2e10b821b020e0a84799428185423a7209ec13d00e623cc12742178436042410b837902c5085e5c4829d01961544140828b013e175404f849514e60bb4149825307f60734244830b0b56297418484d105aa0cac05f8217129d0a7690a807305020a2c14e81bb02123a842728d4911fe07b42f98862855b06ec0df807d14f621d42729196853b0a7492e42a180fa094c14fd19901950a7608581091cca449c14ac16b01950a063ac8280851b004c8f1428b808e04340a04085881e021204ec09d0b5506ce55481b282db009c0b6420b87a6082a143c031031908560598046839f2b941cc807e8347491c0d140d9819a073c0118215050e2224877828b031a125427f87a101b23212145c02321de1ddc144c493011f00f40474287819a0a140e74215839e025410a8140850b02540a0421584e6008c8778875031a0854138c9a507f5073e023828504e609c408581091cca3a840af81cf1d350a16085810900fa3992140c15f171109ee44988ab130909e67dd80311ffd099613285f684ef03541e38a7484df011c3cc810d1f3909a630686090b810996086804684c332a45e88d1c84bf133c051425580e6095212cc013139909563a68779005b16ac4d085d90059088e111804284a3094c90542438046)))) (q (q (ReplayFast.packedGroup 6 0x134412980a5135a3aac0d086c282570154018806319c903f60368043004227843df800b01fa32a46848cfd15c2347207ec0430016070c4a380e3158e487205bc0b701fa0466086802c81fb3acc0849036816f00e48ac80fd016e3a7a07ec04300162c8465540f583160f9473240e3821232ca05eceb11d563ae44248ebd0b5e1d3c1fc8ead085602f423a40e19d563ac474a804310923af42d7910721fe352c75a800f0506233c21e8eb30fe6328206bc2291e550356010892c8037006c2ea40d3842e33a2061c06d01dd02b60fd8186810b021473e40a58006000407040a38006275a04ec4e91602340468182a722f5024e50182d90c25024615982c50119022e01090ee80bb075c7ab8412809701bc79e4049833a381c34c40458bf2328a01dc007075201f453d82530526466479280e2805b016c003803101260076048802d003a030c1ed800700b6077404580730076121453a84b307c219fc27a80450286012412989ad034a1d5c230822700b901268cc81430aca07340e4830b03ee07ec08c866f01c611840b740458352001a01dc01d008a29ec01d89a115b6180c3c3809c8077001c0228a7b12460244016801d01860f6c1e9887503ba022c01885030af61df400a813f0076273a022c05b005a001c0ee808b003a21d40488045018601cc01880a3009216ac4a8814f01a61d5c0258a6702ee0052051c091005a007406183db07a6001c0ee808b06f209dc01d812a8093001c24a82530cde466402481c903f6038a024c3db07a6194c493864e808b030c1ed87e9000e00c40518045002a007c5334045892a094c8cc8a73085601cc022816901aa16ac24483f72106416c9379070808b1e1c0248045002e29cc0398277014a18743ed812c8147030c1ed83d300e60de4051892308ca005c3c380450092029430e84b30fb604f412080d700762742052c9230b7e13d440f4091805a007406183db000e016c0ee808b00e623441f684af0fd2024409e861704a64664052840508b6445c2db810702123dba052c07311a2162c2958379182629ea051c6290952028a00ec007003a029402d8107021202b419e8f731bde04747b8403b865600ec046898905da03d200ec00703ba45ac016801d135a12541b982d505e603d683f813c803b001c0ee916b005a03f401d826d04a606ec045803101ea01cc00381dd0116007437b84f109f605240d5804b029e2fec2298143141e07220d5c45502ef089c17040fd805a09b4003803103ba090416a873b1c09029600381dd22d600b40458073112a0de40de8a7a805b001c01881dd014a21d48b58047014a21d4003803103ba00b444a8a7b02ee3c9a016c02d00b602b608381c6805b029407e896d000e00c40ee887522d63c9c02d814d035612541b9800703ba029407e896d10ea016c0a6916b00623c9c0d589ad05aa0f8c05681550c524b0424a8231052600b426881b1038900b60168a74838b3dec44990791efe17247c341b1803a174c22a86570362291a0d5c03104a60a4417c919903920f8c17a81fb1c063dda07ec05b014a001c0a6807303ba21d407e85f5028a225453d817782ee09ac39d82d4828b042466140fd800e02b401880f5802a3f42056c0070062077415684e5172a01cc00385f501fa31c2052c05b020e029405680f5013e3d7207ac0f5014a001c0188799015a016c0a2809f1ec1051600381ab108a07e442a8e0881eb001c0188799015a016c8518f6501ea051485540a5800e00c43cc80ad00b6029485190ab029a3d9407a81458b92417a052c0ad014a4294056909f000e00c43cc805b0356424a052c00700b602b40a2911f064205dc083800700621e64056805b1eba029442a8f6082ef001c0ee916b0062225453d8f27237a09ac4ec82d4814b001c0188799015a016c7ae8d691ec202942e48f4e82b301cc097c5f5000d02b6003803102a602b4073c89501b729ec129829303ce0c840bb81cc815b036c09780e700b6001c0188153081e01cc0ac80ad091217d42f1817502120982097c0db01ce001c018815300e6016c43c85f502ea04240974175a43a33f20b7c6fb0cad056631484ab0145045e1318377022e07320a6c10700b5036e07380070062103c0a6809f02a20554313862902b226b411c829124fa0f8c17a89ad04a6016c003803102a601cc37f85ef2332007c06d84d1082a10ac32b80e282b305440038293110e09dc528812a82ab01cc051825f0a5e00b4463412b800e00c43be801f025604fc00a415180e6001c3b8836d0b02292c184414d800e00c40ee916b1e4e0952073c05b01ea041c07340f5814203d2073c0e7015202846b540e7800e00c40a9807701ea016c05480e681fb332c42a8cc681cf041c07340f5800e00c40ee83791e4e1fb48b540e79ed621547b740a98212016a052c0730962081c00880a901e9016e003805b014a3b9c0a680311be23bb407e8ee3033e329c77580070062039c76887e309a2042c109889281cf001c018811d021645bc6eb8009064217e460b40a5829a03f4052810b1ce20de404f8158814b001c0188df1029a01cc0aa85f5014a1574073810b1cf2326c6e5873302a21f8c15484d10d190566003803103ba125453982ed05aa276452e40e7800e01cc2fa855d01d6039c085815180e639e4735857122de106419084d114ea1f744d086030fa9) (q (ReplayFast.packedGroup 6 0x1a476a81dd1da2018400380d900d1018e034800700c6021c76f83f1006218ec04f8ed1039e04bc052c06f1b4d027e043806300e604bc47f8ca4810f0424034c00700c6077413c8ed300d207e4684810722c63d6a034c0071da6077413c88452129018e034800703ba09e40318065025e17e4684406980c617e4740800700c60324032812e80c72e64031928315ce01a404380e7000d021e0038031013e011a034d1131765018e0319089000e077413c80e70679018e6d28b99092611ac0039099006230b423980090b4a03fc0b981ff010d018600b925d007200c4023810903f6078c1498ead08d629ec0e040599186440c31280ed0402080c1af830b06fa0c240fe83210196144c01e81d916ca135424b856d0761005e05980170076001c020805500b2010c0c680612002338c7f78be117c63e4443c8d8104b6230c0e6823d04021894185835f07460c244c781fd0642032c123851316ca1a14155406180c2015402c8043002e00ec0c6804100c6034c085800911de30147fe4063814a010c563921480c300ec02c804300aa01046748061158e3382030c017007601640218041021608b4004405980aa010401d801700b206340318061019601a405b8c05020902de00389fd025901a6563810902163a5c6028e6480c7005c01d8059031a01046718879016e30145ab4059808201640ca8e8080b3010400b8059032a26dc8a040598082065402c810b136e333202cc0410216010402a8195256201644db8ac71979016601080132336332c664883f1719015602a819500aa01a443c80410076001c0318c0500b22a62031c0170076063402a88790082018c05bcd8105123fca034c05510f200ec003804300d23fbc6c08f9104b60a7c74c406980aa005c0208069014b30146d34069808600ec00b818d0082018e065846d24290156020803b00aa010c0314055808200ec00b8055031a338c030c06119c2007c3df80690371018623680ca80ab0104010810b136e0ccc4968cc4808300ec00b804119ca34246888055083e346a02ac4db08ea26dc66185b51a41010643c8041032a06346c18ff509263fd44d383fa8083301443c800700820a940c68ff11b063ccc0fe90e9117617ac0db90088083001c021817d00123fc46c1821d03f900ee00b80310072010401d903f204633bc7d088790092405c6028f3d17d901266c6902f07e2045447c8575017a1e4c1fb84d12076045c81b842b08222a6c81c403b8082005c01d80a5009233f46548031020e0592024c06b006221e410c8d9520a6012424c906d1d8601541278275020e1fc40044055806203c2024c03100d6086483a804906f222ec0044049868a489c837403b814a00c401d8d09213221e46d28493185a11cc00485a512c500ee05280310076336c2fb8879009235e44778fd2809322641a282c3071e0184024850d131500ee0188055020e00241bc8345016e00ec68d88791b7502de46a897280ab32a4059887900aa00246a988f90aea23bc61686f109a203cc86190d721a210ac2088a9b2195029603580311a223f1c43c821920c23b84051cdaf022e031c85783791e59010600b80410062042c004810900ab0de41a2805a808300e40208d3100720fc408480bc808300e4721803903ba042c06b8c0517bd005e0528017008200e402a8039023234ca02ac119207d0106020900f185e347a020c04100aa038a020c04302b5005e05b80a5002e010405180d5008615c403680cb0d5a122420c894b09a2229a06ac04101aa4564084800b193d03562b882fb03d603541908109195e066465a40a381d2028c67240e9800e21e4074800b008605f47f88d8301fa3a72020c0411ffe30bc68440418082338c051c04306660352020c0e90016010c92e40178072005c02081191a79010608c9022802f00e4086811919de41040748eb1020e3d0c02080e9002e13442828419207615ac449886703420a4c051410d823200e408680e90ae210642688bdd0083068428c88f5052601040f383211391043601c8e42816f01b405b8039021a086408c81ac821b02dc01c810d0232405a086c11900722f7a05bc007016e20e443c80e90016010c7c78e971fda03f46bf40b782ea001c05b8cdf0c5a33448ac8011193e31cc07ec25b053d02de0cb8042814b02dc07e812b014a043409e8ce90072046467b413d88d6212c09e803903f6050c09f811919dd050e08c8cea827f15c40f18419052613440e48253135a042c28c8cba827b338c6708ce50ae2001c66f8add15be49bc20c842b086a10dc268886519ce09744f981cd0402080c32086430cce199437486e5070a17441d6410d814a02dc07e806d027a04346718ac719c9043603680b7014a04f401c810d19d633bc1e4926e821b01b405b80fd014a11ac095884b027a04340778d08821b04340fd8ac71a1e342c04f81c9197e094c2d983df092904f60778d0c814b02dc07e846b0256212c41c80e90232029409e813f201e00e481f413f816e03f4235812b109620e407480a5023204f409f8431028620a47534143807220a475d413fa00200e4815413d827a00e409f8ac71a7904fe01c8eb120462b8481e413d827a3ffc74e8ae1019504f6563925c814b0464096813d00723fcc0528ff4827b046480980a5202d04b60a38ffc814b15c490a803903f6206c20c81c90526) (ReplayFast.packedGroup 6 0x446a5810b1cce00ac02c807900ba023c6e8805700ce15dc20d84f9110a30c44bc8400811f3aec0e18043003607e45ae852507563adc7c58c3903c6072c23a84731d723acc19b83250536146c54584e1092e0c4422087b480f33abc75e840f0252123a008c109021601e47338ebd00223abc0408acd175237440138acb00b9020605e8eae802300ac0408eab159a00442588183014d020642487f30d223acc3eb805c80f304240858e6702120f9465040698212328408480598386010c00d8d4b167e3ad200ac1c30086006c1f88bdd0212328400a8d4b167e471475a884900b1018608485e31a963ad44248376807f2f7403883fb091212142d2803f0a9101661fd848917ba01c424285a50a9201a402e81bf00b20182034c6910ae233da030c1bf00c201a42b9904280d3256c2b98e1280c315cc42740598fe622c440d403f80362f746e881f100ba04dc2b98a3112b5006e0fe8059003604240348e97007e063402c91071a91006e030805d00b200fc0c68acb003601a408480971d2d01b60c68007010101a601f818d00c2017402c81c3021600240fe85131596134400d8067980a2b340f7403f80b2042401f8e9700c2017402c80670ae23a9a033c06100ba016420c84d10312032a01fc059021200fc750806100b20174033810b1cca23fc14a406780c2017402c800300e22854085842b24de3cea030c06100b21ddc03c805900ce25dc46285d509a201a40368079037e3a8c153868d1d4e1ccc0fe407980f2070c02c8061021604240048a051a91020608480e080f301640848059031a07f40658b811d2d015e3a5919500ad0186030806d800e01a474a4067807e2a72030c061031a096c02c81c300ce01b411e835f01da08ec1858293061207f41b4800903260b9c14c82df0c0205c2036c05900c2019c036862500c2063423a801b004601e45f88bf304b608f446183a305b62184076407989a201840c680590d0a03b406581fd08521c2c2b586d30a9101b602c806100ce06343128475054e2fcc14b82a304b6016405c8069047a230c239810b092e0204076837f067e05ea034c10900b1019e0c685af03f9018603080eb003501860df910524b201660038ff100ce360c12d8059031a01840df823b01d6298a033c00700c200fc8048059031a25dc46284d1037e298c03c406180da3fd402c818d007e4024065808f00ce01846c1406780ba12dc462819100ce303c2ff8c250a6601a428b408f80ba01b47fa80cb007e402402c818d00c2360c25b819100ce303c07786b5200d01b60658059031a00fc8048ab3038606d202cc0cb00da017402c8ff500c2360c00881a280c3001c0308ff080db403c01380591fea001c7f880cb011e37b4036408f807e40240038ff1200e017c0cd806d9b06018612d809280bf10ac2268821252901660658e9d0ab2211418a86c5091a07dc36c892f200d00fe02c803f01990166030865900be063404f806d016e031402c801b227a203424c808e818b01742238184816f01b404f805f00c201740e180b700b2006c89e80f8816f032c030805d00c6097443481fd0d42457a02cc0cb00c609748cc8e9f228e01b402f818d00c6327c5a98ea700b203d46a4406d80da018a04fc061004e017202fc0cb013e1754030805d037e018c12e805f2416402a02fc06100ba07b4084806100ba06fc031825d1d3e017c751409f80c20174031825d03fa439c0e891991cc9024e8cc8e9c80c3018456685d50022491c0c68aaf0962033c542406180c6097406591991a92018c12e81fd0196457c35090e7102e1c548cc914f03862384461823b22062bec076849f03ee0cfc174835f07460df40c6830b02f61edc18480810fce0cac70180610baa482c05c8a7d0829018641c85f2807f001c0bf806d021200fc0b1806c807f01b4030877704ba07f4624818d00e227cc01f805d012603d40af409790f2327c6148ea681270424036403f853e06fc4b681c30be63a8c905801b0046440449d84ff11ea11442278097096a28a401f406d819638e474e406990f23392031c00702fd018608880ca80bf2ccc90584890f42006a020c05d00da3094020405d80c200e402e80430189017602e80691a9e01a4092805d80be017403180932112124c1528d090c8a021c847409380be0424768828f220e017601880c501262e64043805d051e0174152803d09124b1458685990ac6119a02ec09f0066004c0309097212a423c84c8a0d080e4244849812100b9027e009806100be460c48e809f172242647ad9115047a22ec0db9090813f004c8c18ae68127017c60c406980c60a940318093001e01a427b8f5a80d3027c049909500be4224030806920a6059c848810f2131027e045806281270424031800f021613dc73540638062031202fc093212a018c848809f212e426438a80b7211e1bbc94886d50ab2017c82940b78062021c7ff4063812642544998f5b00e2169c829809f00623ffc0318087034d027e7698093806249740848ae700e20964049809f1d7e018c65287f31da9027e0848edb15ce01c408482590aa23afa049c03124ba021e0128333125901a61f880311ffe0ccc7698093034d0186030816080c7018403181950189018e01c816080c301a40038031046a0184023826f0f320d141bc8da680c3001c04380631daa03dc003808700c6))) (q (ReplayFast.packedGroup 6 0x4402e8015001a0064235802920ea2a1c7108b4500f600742d28363031e258405f40298022001c00a800d00ba00642358031004e011c01480351c5a2cc459685af1c5615c4289810b24de152426984d9003a15342a787d100de17bc3dd812f088900d600a8acb1736421a014c6711596421200cc019021200440038027001a006408380150062011c83090711ea6257c8cc4019803200540068ec08033006400880070062009c0238015001a01cc0978044803300440038031004e011c0068073025e05440088073000e00c40138047002a016c7618ca30bde042c7628e6901363c9a006c011004e00a4006801900b600d4039803f007623fc51d403f82a2001c018889514f6028414988e714a206ca01dc8ff193500d665391651dc100660038031008e006401a919904a601f48124035800e00c40238073003223fc083919904a622540a24019803245340848d1c80330424859400d88d600a400880070062009c023805d001a006401a80088033006426e8b4512223be200cc10b1bb1003623580070062011c00686712332094c03e8107003100360038031008e11ac26e8107003201f4923854704a60034016d1991a3900a60088027005a017423580070062011c014846b000e00c4023812f000601bc923803f1bb100b60038031008e00b4014812f014a3b82016c007006205640234029800e00c4025812e804f01740088017000e00c4013837914f60d1414991d502a5009e01380070232083a013c06b025d007600880198452001a00ac011002a001c0188019008e005c0038031008e025405489b28033006400e8007006200ec6d3803b000e00c400481070bf2022200cc01d00e6001c0188119008e00ac02e815107e200ec54a842b023201cc00380310bf20064102802d0246253c0aa89ad14e61874148898b10e61a6200ec0070062007466d803b17de00760148041004e00740299167024e042465a858d1959014e0848053222631ba029c0290082049c00ec0070062011c0df801c804f0104014810b000e00c46418ccd199e009c0048007037e33241548c631125010600380310052011c085803b199a017400380310ae2266426880090312332a01dc007006b036c03e40298052025405440298076001a00ac011000e005402e80310082011c011802906f201f453d8293057e079c190830916e62922014c035000e07040144041806a067c014403f8382001a01bc06f025d00d600a802b00b900a600a805d005200ae0df802c8053001c01481f9016200ac00a805d000e00a40fc83f1187204bc0e58321000a01940358c4106160c247b38d3b048a36e44ad87c11b7500ae014801500ba04bc00280651ece36f42e78db68053005402e80070062011c04a89b2802b001c018840f086600540148265008e054c7e382c307ee124c248911a8053208c2688433000e005434883f7091216ac2e5851b03f2105c59b8037006a47540f2856b0afa17c409a82dd064200a40ab84c500ee124c3c58e3f014604e2014c9cf1679005621983f90866150c20b4011802200c4020802900ba00ac01f801500aa014c4b34055805201740208cf5002a10cc01f926f2099014e1e484330ed2337a008c02900ba0054020801119a610cc01f926f1f490106014805d007e0044020804302120212020c031054a00ac01f801507e2042c795851d00d900a60208053005200ac90485a280a7014c018806280a700ac01f80110202011c3fe811a805700fc008889b0056021c018817e805700fc008802b007e35cc0088101001600541f88827002a1fcc0d64041807e00541f88109010100fe00a83f100223e840188ff1010e0a9481b8cef104e1fca00ac015008200fc81b4041802a00447d080311fe2092c80b403f802a00447d080311fe240fc80b903d007e33bc377825700ba10ec8db864b0ad607dc48f921900fe26d41e187a8807f00540088fa100620a947f8401597be010401f803100a600542ea4053807e012600985cd004a0ccc06f8752808300fc009803102122f748c18e94807f004444d402f8666087a015c0311135005600882150062040a008c0110029007e27f80fb0ff9005675880151c22007c01f8016803f007c75880151c22410401f8cef001a301441c844d1e8640bc55b88ba803f0054708801f0056363480b802f00ba3d9c075902e805f070c021801b202e0054708802b081e00bc81f8055009202bc8ac402fa02e0054708840f00561e4c0208114802b005480b80b3207e00bc02e80270386010c80b9041005636347b3902f04ce1a3c4138b86805f40fc0e18043003602cc820802b1b1a103c08e8b37207633bc81e8111207200bc0569036805f00640f0802f00a604c200ac1c300863ac400d81071e8600fc677800d224e44a4817924700ba289481b81fb002900fe0e18043003607e400a402b802200ac6778eb1020e0f947a1402b8386010c00d81f902b90056422903c80230044084810b1cce3af400a805900d2328402b8071037608ac75d805d09a2266200ac1c30086006c08480111d56020400a802b00c201e401d8849007d01e608481c30086006c04080610216399c2078573026e3acc0fd895b01d63742030c1091d560044040806100290166084810b1cce449c75785af180a3744565805d089a04ec43f405782123af40408eaf0b5e) (q (ReplayFast.packedGroup 5 0x2c2188433023e0372005c05d07f2105c20a854309d23bcc0d390cc8013001c00180110666173400492bf0526024418e87de8013000c008800106660084496808b054a017400b843307f2060420b86f10a86037406190b315c23b82000c011000600040038087054a002433e80ab17d6020c028805d013a26dc0194009801241bc1118221010500260848be91d92088411140018022000c0418009000208dc00480010b9a09fc0ea8221174d00062e6800103a60c74005808d06662792005c32f03e500260048237046500262e680de8007000c068801080070044001803103f9000e008801900620054143802300163394007800300121754612805d06d605b400f89450b7d00260048007006200748058e9d1b0602cc07281071e66009c1af900f14c6482c39983670176094c3449009031e1a846b08169073e19d2013c007047e259400ec1bf0039008e0188113002a0a1c0388031134e032c74e8bd107f21224011830b06360c7427e86db0e264024027867903be09fa011d20900e200c40118ce5009a24fc0a54023800e00c4417805d037e49440ed825120150076612805c8033004400a828700620064085801d021239941fc803101ea2a840118c9e803b042c00e40238866017200ec03102120fe41fd8e651a92122424e80710c463a8464f87f30866120c74f8c6700b900660088031134900560188015134a042401891070b5e042c73285131a9215241fc8aa10822017200ac031022600c44d380cb1d3a43b480486e71b062a8402e882f07f23394490814a8023010c25f800d8072001a004c235000f008c00880070062003400e8095008e06fc00c80150212042c004806f00fa3b047678253025e243c6518c5f1d89008e00c801520e200440038031001a007404a8047003200547618075010500760068011004e008c0358019003a001c01880151f5a41c40978cfd13f2016c8cc884504a607dc0fd906b049a11543f1875705c1009e008800d003200740038031002a3eb483790751c420aa44ad91d503f633f4835802b0fc6174c83087cd0c0a22444aa85bb031e0d8c004401d8152004200cc011003202a400688a90022003400c801d14f6111c013844b10d21a4c907914b000218ac30f89ec804f025400e8a7b052601f412980070062011c0ee803703c6206c2f991991a45007600380310056369a00cc011001a001c015803100320024454801d012a011c03e8253006e00b4654401d800e00c44d9805b115201bc03e8253233204bc68e40198022001c006803103ba053404a8047020e3bd47708ef911523bdc654812f1176026400184891dde017c204400d804e) (ReplayFast.packedGroup 4 0x34001801b0001000e02181c3000300340038005001201740008003037e0502003c0050002000c7cd804702fa063428984d100ce369a002c00900ba00040018031002600143fe80cb0492002c003900702163fdc79a4007800e00c400185d50026482c1298ae500fe0c2c0fb80b502b6403a005c1bf2016042c7fd40058002000c004805d002600c40658005258a2c3491f842b0a96003c0188003201e002c803400f961a152c962842b00ba004c91f80310006032c0848e9f1d4e002e8bf8acf252900160008009000a0a3402e400589120004001828715d60004004805d0912002c0028425085610a42b58a25091200c400180cb050e11cc0fe85af201e2c8c803400b800600c41438013001611cc2ea8b7f0901002e0018287006207f4238803d09c6402a004c001002200c4001818b187a004c01880030196002408491c50baa07f456582870c4605aa004c0070062000c00991c50baa05e41438623001601c4672900914a600241ff400b97422962004c0c11b05000e02480428003000c19980090002004400182a511da0094106800b001e260a005c007002a23b410882a5047a002c1af802f0445005615288ed0422009410682530266003c00589c1044607d4110822e801f09a410589eb044206ba005c05d0066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41519 : (runProg 6 (evenMask 217) (s41519,get4 s41519 0) p41519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [15] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 12] [15] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h53 h74 h75 h89 h105 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u57 := (R u121 Z2893 121)
  have u122 := (R u121 (R u113 (R u89 Z2928 89) 113) 121)
  have u123 := (R u121 (R u113 (R u89 Z2934 89) 113) 121)
  have u125 := (R u121 (R u113 (R u89 Z2937 89) 113) 121)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u172 := (R Z3725 u194 194)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s41519 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R Z7603 u123 123),(R u65 Z19 65)⟩,⟨Z1002,Z5733,Z1002,Z1002⟩,⟨Z1753,Z6464,Z1753,Z1753⟩,⟨(R u112 Z2430 112),Z7090,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5183,(R Z7765 u125 125),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1139,Z5832,Z1139,Z1139⟩,⟨(R Z1919 u97 97),(R Z6731 u74 74),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2796,(R Z7205 u74 74),Z2796,Z2796⟩⟩,⟨⟨Z403,Z5396,Z403,Z403⟩,⟨(R u89 Z1281 89),Z6056,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2017,Z6843,Z2017,Z2017⟩,⟨(R Z3103 u123 123),(R (R Z7282 u74 74) u125 125),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z705,Z5557,Z705,Z705⟩,⟨(R u32 Z1523 32),Z6298,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2248 48),Z6962,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3439,(R Z7482 u125 125),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4857,Z7652,(R u65 Z126 65)⟩,⟨Z1029,Z5757,Z1029,Z1029⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6560 u122 122),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2474 112),(R Z7130 u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z291,Z5266,(R Z7789 u123 123),Z291⟩,⟨Z1161,Z5859,Z1161,Z1161⟩,⟨Z1946,(R Z6752 u74 74),Z1946,Z1946⟩,⟨Z2840,(R Z7222 u74 74),Z2840,Z2840⟩⟩,⟨⟨(R u75 Z544 75),Z5427,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1360,(R Z6102 u74 74),Z1360,Z1360⟩,⟨(R u48 Z2039 48),(R (R Z6868 u105 105) u125 125),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3176,(R Z7404 u105 105),Z3176,Z3176⟩⟩,⟨⟨(R u75 Z761 75),Z5580,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1573 32),Z6332,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2286 112),(R Z7000 u125 125),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3564,(R Z7505 u105 105),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z178,Z4953,(R (R Z7672 u105 105) u125 125),Z178⟩,⟨Z1070,Z5780,Z1070,Z1070⟩,⟨Z1838,(R Z6624 u123 123),Z1838,Z1838⟩,⟨Z2647,Z7146,Z2647,Z2647⟩⟩,⟨⟨Z329,Z5323,(R (R Z7821 u105 105) u123 123),Z329⟩,⟨Z1189,Z5895,Z1189,Z1189⟩,⟨Z1969,Z6785,Z1969,Z1969⟩,⟨Z2879,(R Z7249 u74 74),Z2879,Z2879⟩⟩,⟨⟨(R u75 Z600 75),Z5479,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1425 32),Z6148,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2076 112),(R Z6899 u123 123),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3236,Z7425,Z3236,Z3236⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5649,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1605 96),Z6369,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2345 u125 125),(R (R Z7021 u105 105) u125 125),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3672,(R Z7536 u122 122),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5068,(R Z7741 u105 105),(R u65 Z221 65)⟩,⟨Z1105,Z5810,Z1105,Z1105⟩,⟨Z1864,(R Z6688 u125 125),Z1864,Z1864⟩,⟨Z2754,(R (R Z7172 u123 123) u125 125),Z2754,Z2754⟩⟩,⟨⟨Z352,Z5369,Z352,Z352⟩,⟨(R u32 Z1212 32),Z5984,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1992,Z6808,Z1992,Z1992⟩,⟨Z3009,(R (R Z7265 u74 74) u105 105),Z3009,Z3009⟩⟩,⟨⟨Z658,Z5520,Z658,Z658⟩,⟨Z1475,(R Z6196 u74 74),Z1475,Z1475⟩,⟨(R (R Z2184 u74 74) u105 105),Z6932,(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3333,(R Z7458 u122 122),Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5704,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1651 96),Z6413,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2386 112),(R (R Z7050 u74 74) u122 122),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3829,(R Z7556 u125 125),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4767,(R Z7613 u105 105),(R u65 Z62 65)⟩,⟨Z1015,Z5741,Z1015,Z1015⟩,⟨(R (R Z1761 u97 97) u114 114),Z6472,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u112 Z2434 112),(R Z7100 u105 105),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z276,Z5188,(R Z7769 u105 105),Z276⟩,⟨Z1143,Z5837,Z1143,Z1143⟩,⟨Z1924,Z6738,Z1924,Z1924⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7209 u74 74),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5405,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6064,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2021,(R Z6849 u105 105),Z2021,Z2021⟩,⟨Z3121,(R (R Z7286 u74 74) u125 125),Z3121,Z3121⟩⟩,⟨⟨(R Z720 u74 74),Z5562,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1534 32),Z6312,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2259 48),Z6973,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3456,(R (R Z7487 u122 122) u125 125),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4875,(R Z7657 u122 122),(R u65 Z130 65)⟩,⟨Z1036,Z5764,Z1036,Z1036⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z6576 u105 105),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u112 Z2478 112),(R Z7134 u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z295,Z5283,(R Z7793 u125 125),Z295⟩,⟨Z1167,Z5863,Z1167,Z1167⟩,⟨Z1953,(R (R Z6757 u74 74) u105 105),Z1953,Z1953⟩,⟨Z2846,(R (R Z7226 u74 74) u125 125),Z2846,Z2846⟩⟩,⟨⟨(R u75 Z557 75),Z5452,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u89 Z1388 89),Z6120,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2047 48),(R Z6876 u123 123),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3204,(R Z7410 u125 125),Z3204,Z3204⟩⟩,⟨⟨Z765,Z5584,Z765,Z765⟩,⟨(R u32 Z1577 32),(R Z6340 u122 122),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2305,Z7005,Z2305,Z2305⟩,⟨Z3591,Z7522,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z182,Z5007,(R Z7681 u125 125),Z182⟩,⟨(R Z1089 u81 81),Z5784,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1846,(R Z6640 u105 105),Z1846,Z1846⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z7152 u105 105),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z334,Z5335,(R (R Z7825 u105 105) u123 123),Z334⟩,⟨Z1193,Z5930,Z1193,Z1193⟩,⟨Z1973,Z6789,Z1973,Z1973⟩,⟨Z2891,(R Z7253 u74 74),Z2891,Z2891⟩⟩,⟨⟨(R u9 Z619 9),Z5486,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1432 32),(R Z6164 u123 123),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R (R Z2104 u33 33) u57 57) u169 169),(R Z6904 u74 74),(R (R (R Z2104 u33 33) u57 57) u169 169),(R (R (R Z2104 u33 33) u57 57) u169 169)⟩,⟨(R (R Z3260 u123 123) u125 125),(R Z7431 u122 122),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5668,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1628 32),(R Z6375 u105 105),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2352 48),(R Z7033 u125 125),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3688,Z7540,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5101,(R Z7747 u125 125),(R u65 Z231 65)⟩,⟨Z1122,Z5814,Z1122,Z1122⟩,⟨Z1870,(R (R Z6704 u122 122) u123 123),Z1870,Z1870⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z7192 u74 74),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z357,Z5373,Z357,Z357⟩,⟨(R u32 Z1219 32),(R Z6001 u105 105),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1996,(R Z6816 u123 123),Z1996,Z1996⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R Z7269 u74 74) u122 122),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z665 u73 73),Z5532,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1486,(R (R Z6206 u74 74) u105 105),Z1486,Z1486⟩,⟨(R (R Z2188 u74 74) u122 122),Z6937,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z3341,(R Z7468 u105 105),Z3341,Z3341⟩⟩,⟨⟨Z967,Z5713,Z967,Z967⟩,⟨(R u96 Z1655 96),(R Z6422 u105 105),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2390 112),Z7072,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3859,(R (R Z7565 u122 122) u125 125),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4804,(R (R Z7617 u105 105) u125 125),(R u65 Z68 65)⟩,⟨Z1019,Z5745,Z1019,Z1019⟩,⟨Z1770,(R Z6488 u123 123),Z1770,Z1770⟩,⟨(R u48 Z2456 48),(R Z7111 u105 105),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z283,Z5211,(R Z7777 u105 105),Z283⟩,⟨Z1147,Z5848,Z1147,Z1147⟩,⟨Z1930,Z6742,Z1930,Z1930⟩,⟨Z2822,(R (R Z7213 u74 74) u123 123),Z2822,Z2822⟩⟩,⟨⟨(R u9 Z463 9),Z5411,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨Z1325,(R Z6076 u105 105),Z1325,Z1325⟩,⟨Z2025,(R Z6856 u105 105),Z2025,Z2025⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z7290 u74 74) u122 122) u123 123),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z738,Z5569,Z738,Z738⟩,⟨(R u96 Z1548 96),Z6320,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2269 112),Z6992,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3467,Z7492,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z160,Z4897,Z7661,Z160⟩,⟨Z1040,Z5771,Z1040,Z1040⟩,⟨Z1821,(R Z6592 u122 122),Z1821,Z1821⟩,⟨(R u112 Z2482 112),(R Z7138 u105 105),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z299,Z5298,(R Z7799 u105 105),Z299⟩,⟨Z1178,Z5867,Z1178,Z1178⟩,⟨Z1957,(R (R Z6761 u74 74) u122 122),Z1957,Z1957⟩,⟨Z2865,(R (R Z7231 u74 74) u105 105),Z2865,Z2865⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z5462,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u89 (R u75 Z1398 75) 89),Z6131,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u112 Z2061 112),Z6887,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3211,Z7415,Z3211,Z3211⟩⟩,⟨⟨Z777,Z5608,Z777,Z777⟩,⟨(R u32 Z1581 32),(R Z6344 u123 123),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2313,Z7011,Z2313,Z2313⟩,⟨Z3617,Z7526,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z186,Z5035,Z7733,Z186⟩,⟨(R (R Z1094 u81 81) u117 117),Z5788,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1852,Z6656,Z1852,Z1852⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z7156 u105 105) u123 123),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z342,Z5339,(R (R Z7829 u105 105) u125 125),Z342⟩,⟨Z1197,(R Z5946 u123 123),Z1197,Z1197⟩,⟨Z1977,Z6793,Z1977,Z1977⟩,⟨Z2962,(R Z7257 u74 74),Z2962,Z2962⟩⟩,⟨⟨(R u9 Z625 9),Z5499,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1446 96),(R Z6175 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2144,(R Z6909 u74 74),Z2144,Z2144⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7445,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z921,Z5679,Z921,Z921⟩,⟨(R u96 Z1643 96),Z6388,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2362 48),(R Z7041 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3759,(R Z7545 u125 125),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5139,(R (R Z7751 u105 105) u122 122),(R u65 Z238 65)⟩,⟨Z1127,Z5824,Z1127,Z1127⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6716,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2780,(R Z7196 u74 74),Z2780,Z2780⟩⟩,⟨⟨Z377,Z5378,Z377,Z377⟩,⟨(R u96 Z1235 96),(R Z6020 u122 122),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2004,Z6823,Z2004,Z2004⟩,⟨Z3066,(R (R Z7273 u74 74) u105 105),Z3066,Z3066⟩⟩,⟨⟨(R Z670 u73 73),Z5540,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1500,(R Z6216 u74 74),Z1500,Z1500⟩,⟨Z2203,(R Z6944 u123 123),Z2203,Z2203⟩,⟨Z3395,(R (R Z7472 u105 105) u123 123),Z3395,Z3395⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5720,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1712,Z6433,Z1712,Z1712⟩,⟨(R u48 Z2406 48),Z7077,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3863,(R Z7571 u105 105),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4819,Z7646,(R u75 (R u65 Z116 65) 75)⟩,⟨Z1024,Z5749,Z1024,Z1024⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z6544 u105 105),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2465 48),(R Z7116 u123 123),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z287,Z5242,(R (R Z7781 u105 105) u125 125),Z287⟩,⟨Z1152,Z5855,Z1152,Z1152⟩,⟨Z1934,(R Z6747 u125 125),Z1934,Z1934⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7218 u74 74),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z471,Z5416,Z471,Z471⟩,⟨Z1333,(R Z6092 u122 122),Z1333,Z1333⟩,⟨Z2029,(R Z6864 u105 105),Z2029,Z2029⟩,⟨Z3165,Z7399,Z3165,Z3165⟩⟩,⟨⟨(R Z746 u11 11),Z5576,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1558 96),(R Z6324 u105 105),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2279 112),Z6996,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3528,(R Z7499 u123 123),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z173,Z4906,(R Z7668 u105 105),Z173⟩,⟨(R (R (R Z1064 u17 17) u53 53) u149 149),Z5776,(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨Z1827,Z6608,Z1827,Z1827⟩,⟨(R u112 Z2487 112),(R Z7142 u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z310,Z5306,Z7808,Z310⟩,⟨Z1185,Z5871,Z1185,Z1185⟩,⟨Z1962,Z6780,Z1962,Z1962⟩,⟨Z2870,(R (R Z7235 u74 74) u122 122),Z2870,Z2870⟩⟩,⟨⟨(R Z588 u11 11),Z5473,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1418 32),(R Z6141 u105 105),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2070 112),Z6893,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3225,Z7419,Z3225,Z3225⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5636,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1601 96),(R Z6348 u125 125),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2336,(R Z7017 u105 105),Z2336,Z2336⟩,⟨Z3654,Z7531,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z190,Z5053,Z7737,Z190⟩,⟨Z1100,Z5801,Z1100,Z1100⟩,⟨Z1857,(R Z6672 u125 125),Z1857,Z1857⟩,⟨Z2734,Z7163,Z2734,Z2734⟩⟩,⟨⟨Z348,Z5360,(R Z7835 u123 123),Z348⟩,⟨(R u32 Z1203 32),(R Z5964 u74 74),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1988,Z6798,Z1988,Z1988⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7261 u74 74),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z634,Z5506,Z634,Z634⟩,⟨(R u96 Z1456 96),(R Z6185 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2156,(R Z6913 u74 74),Z2156,Z2156⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7453,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5692,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1647 96),(R Z6400 u125 125),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2376 112),(R (R Z7046 u74 74) u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3763,(R (R Z7549 u105 105) u122 122),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z261,Z5154,(R Z7758 u125 125),Z261⟩,⟨Z1133,Z5828,Z1133,Z1133⟩,⟨Z1901,(R Z6724 u105 105),Z1901,Z1901⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z7200 u74 74) u123 123),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z382,Z5389,Z382,Z382⟩,⟨(R u96 Z1242 96),Z6044,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2010,(R Z6828 u125 125),Z2010,Z2010⟩,⟨Z3078,(R (R (R Z7277 u74 74) u105 105) u125 125),Z3078,Z3078⟩⟩,⟨⟨Z680,Z5548,Z680,Z680⟩,⟨(R u89 Z1509 89),(R (R Z6228 u74 74) u123 123),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u75 Z2233 75),(R Z6952 u105 105),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3433,(R Z7477 u123 123),Z3433,Z3433⟩⟩,⟨⟨Z992,Z5726,Z992,Z992⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z6444 u123 123),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2410 48),Z7082,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3876,Z7593,Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R Z7605 u105 105),(R u65 Z20 65)⟩,⟨Z1004,Z5737,Z1004,Z1004⟩,⟨Z1756,(R Z6465 u105 105),Z1756,Z1756⟩,⟨(R u112 Z2431 112),(R Z7092 u122 122),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5184,(R (R Z7766 u122 122) u123 123),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1140,Z5833,Z1140,Z1140⟩,⟨(R (R Z1920 u97 97) u117 117),Z6733,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2797,(R Z7206 u74 74),Z2797,Z2797⟩⟩,⟨⟨Z404,Z5402,Z404,Z404⟩,⟨(R u121 (R u89 Z1284 89) 121),Z6061,(R u121 (R u89 Z1284 89) 121),(R u121 (R u89 Z1284 89) 121)⟩,⟨Z2018,Z6844,Z2018,Z2018⟩,⟨Z3108,(R Z7283 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z706,Z5559,Z706,Z706⟩,⟨(R u32 Z1530 32),Z6300,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2249 48),(R Z6964 u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3451,(R Z7484 u123 123),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4858,(R Z7653 u105 105),(R u65 Z127 65)⟩,⟨Z1030,Z5758,Z1030,Z1030⟩,⟨(R Z1813 u97 97),(R Z6564 u123 123),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2475 112),Z7131,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z292,Z5267,(R Z7790 u125 125),Z292⟩,⟨Z1162,Z5860,Z1162,Z1162⟩,⟨Z1948,(R Z6754 u74 74),Z1948,Z1948⟩,⟨Z2841,(R Z7223 u74 74),Z2841,Z2841⟩⟩,⟨⟨(R u75 Z545 75),Z5429,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1369,(R Z6104 u74 74),Z1369,Z1369⟩,⟨(R u48 Z2041 48),(R Z6871 u122 122),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3180,Z7405,Z3180,Z3180⟩⟩,⟨⟨(R u75 Z762 75),Z5581,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u32 Z1574 32),Z6334,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2287 112),Z7001,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3566,Z7508,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z179,Z4959,Z7674,Z179⟩,⟨Z1071,Z5781,Z1071,Z1071⟩,⟨Z1843,(R Z6628 u125 125),Z1843,Z1843⟩,⟨Z2648,Z7147,Z2648,Z2648⟩⟩,⟨⟨Z330,Z5330,(R (R Z7822 u105 105) u125 125),Z330⟩,⟨Z1190,Z5906,Z1190,Z1190⟩,⟨Z1970,(R Z6786 u105 105),Z1970,Z1970⟩,⟨Z2887,(R (R Z7250 u74 74) u105 105),Z2887,Z2887⟩⟩,⟨⟨Z611,Z5480,Z611,Z611⟩,⟨(R u32 Z1426 32),Z6152,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u9 Z2087 9),(R Z6900 u125 125),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z3257,(R Z7427 u105 105),Z3257,Z3257⟩⟩,⟨⟨Z883,Z5652,Z883,Z883⟩,⟨(R u96 Z1606 96),Z6371,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R Z2346 u105 105) u125 125),(R Z7024 u122 122),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨Z3675,(R Z7537 u123 123),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5072,Z7744,(R u65 Z225 65)⟩,⟨Z1114,Z5811,Z1114,Z1114⟩,⟨Z1865,(R Z6692 u122 122),Z1865,Z1865⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R Z7188 u74 74),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z353,Z5370,Z353,Z353⟩,⟨(R u32 Z1215 32),Z5992,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1993,Z6809,Z1993,Z1993⟩,⟨Z3018,(R Z7266 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z659,Z5526,Z659,Z659⟩,⟨Z1480,(R Z6200 u74 74),Z1480,Z1480⟩,⟨(R (R (R Z2185 u74 74) u105 105) u122 122),Z6933,(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z2185 u74 74) u105 105) u122 122)⟩,⟨Z3335,(R Z7459 u123 123),Z3335,Z3335⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5706,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1652 96),Z6415,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2387 112),(R (R Z7051 u74 74) u123 123),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3830,(R Z7559 u123 123),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4779,(R Z7614 u105 105),(R u65 Z64 65)⟩,⟨Z1016,Z5742,Z1016,Z1016⟩,⟨(R (R Z1762 u97 97) u114 114),Z6476,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u112 Z2435 112),Z7108,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z277,Z5189,Z7770,Z277⟩,⟨Z1144,Z5843,Z1144,Z1144⟩,⟨Z1925,Z6739,Z1925,Z1925⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7210 u74 74),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5408,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1307,Z6068,Z1307,Z1307⟩,⟨Z2022,Z6852,Z2022,Z2022⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R Z7287 u74 74) u122 122),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z721,Z5563,Z721,Z721⟩,⟨(R u32 Z1535 32),Z6314,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2260 48),Z6974,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3460,(R (R Z7488 u123 123) u125 125),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z4882,(R Z7658 u123 123),Z141⟩,⟨Z1037,Z5765,Z1037,Z1037⟩,⟨Z1818,Z6580,Z1818,Z1818⟩,⟨(R u112 Z2479 112),(R Z7135 u123 123),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z296,Z5284,(R (R Z7795 u122 122) u125 125),Z296⟩,⟨Z1173,Z5864,Z1173,Z1173⟩,⟨Z1954,(R Z6758 u74 74),Z1954,Z1954⟩,⟨Z2847,(R Z7228 u74 74),Z2847,Z2847⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z5453,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u89 (R u75 Z1389 75) 89),Z6124,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u48 Z2048 48),(R Z6877 u125 125),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3206 u122 122) u125 125),Z7411,(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨(R u75 Z767 75),Z5585,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u32 Z1578 32),(R Z6341 u123 123),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2309,(R Z7007 u123 123),Z2309,Z2309⟩,⟨Z3614,Z7523,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z183,Z5010,(R Z7683 u123 123),Z183⟩,⟨(R (R Z1090 u81 81) u117 117),Z5785,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1847,(R (R Z6644 u105 105) u122 122),Z1847,Z1847⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7153 u105 105),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z336,Z5336,(R (R Z7826 u105 105) u125 125),Z336⟩,⟨Z1194,Z5934,Z1194,Z1194⟩,⟨Z1974,(R Z6790 u122 122),Z1974,Z1974⟩,⟨Z2892,(R (R Z7254 u74 74) u122 122),Z2892,Z2892⟩⟩,⟨⟨Z621,Z5487,Z621,Z621⟩,⟨(R u96 Z1440 96),(R Z6168 u125 125),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2136,(R Z6905 u74 74),Z2136,Z2136⟩,⟨(R Z3261 u125 125),(R Z7432 u123 123),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5669,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1629 32),(R Z6376 u105 105),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2359 48),(R Z7038 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3708,Z7541,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5111,(R Z7748 u105 105),(R u65 Z232 65)⟩,⟨Z1124,Z5815,Z1124,Z1124⟩,⟨Z1871,(R (R Z6708 u122 122) u125 125),Z1871,Z1871⟩,⟨Z2774,(R Z7193 u74 74),Z2774,Z2774⟩⟩,⟨⟨Z359,Z5374,Z359,Z359⟩,⟨(R u32 Z1221 32),Z6008,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1997,Z6820,Z1997,Z1997⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R Z7270 u74 74) u123 123),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z666 u73 73),Z5534,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R Z1489 u25 25),(R (R Z6207 u74 74) u105 105),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2189,(R Z6939 u105 105),Z2189,Z2189⟩,⟨Z3392,(R Z7469 u105 105),Z3392,Z3392⟩⟩,⟨⟨Z968,Z5714,Z968,Z968⟩,⟨(R u96 Z1656 96),(R Z6424 u105 105),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2402 48),Z7073,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3860,(R (R Z7566 u123 123) u125 125),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4811,Z7643,(R u65 Z71 65)⟩,⟨Z1021,Z5746,Z1021,Z1021⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z6492 u125 125),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2457 48),Z7112,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z284,Z5213,(R Z7778 u105 105),Z284⟩,⟨Z1148,Z5849,Z1148,Z1148⟩,⟨Z1931,Z6744,Z1931,Z1931⟩,⟨Z2823,(R (R Z7214 u74 74) u125 125),Z2823,Z2823⟩⟩,⟨⟨(R u9 Z465 9),Z5413,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨Z1326,Z6080,Z1326,Z1326⟩,⟨Z2026,Z6858,Z2026,Z2026⟩,⟨Z3158,(R (R (R Z7291 u74 74) u122 122) u125 125),Z3158,Z3158⟩⟩,⟨⟨Z739,Z5570,Z739,Z739⟩,⟨(R u96 Z1549 96),(R Z6321 u105 105),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2273 112),Z6993,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3514,Z7493,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z161,Z4900,Z7663,Z161⟩,⟨Z1041,Z5772,Z1041,Z1041⟩,⟨Z1822,(R Z6596 u123 123),Z1822,Z1822⟩,⟨(R u112 Z2483 112),Z7139,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z300,Z5303,(R (R Z7800 u105 105) u122 122),Z300⟩,⟨Z1180,Z5868,Z1180,Z1180⟩,⟨Z1958,(R (R Z6762 u74 74) u123 123),Z1958,Z1958⟩,⟨Z2866,(R Z7232 u74 74),Z2866,Z2866⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z5463,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u89 (R u75 Z1400 75) 89),Z6132,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨(R u112 Z2064 112),Z6889,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3222,(R Z7416 u105 105),Z3222,Z3222⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5624,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1582 32),(R Z6345 u125 125),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2314,Z7012,Z2314,Z2314⟩,⟨Z3618,(R Z7528 u122 122),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z187,Z5041,(R Z7734 u105 105),Z187⟩,⟨Z1095,Z5792,Z1095,Z1095⟩,⟨Z1853,Z6660,Z1853,Z1853⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z7157 u105 105) u125 125),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z345,Z5351,(R (R (R Z7830 u105 105) u122 122) u123 123),Z345⟩,⟨Z1198,(R Z5951 u125 125),Z1198,Z1198⟩,⟨Z1978,Z6794,Z1978,Z1978⟩,⟨Z2965,(R (R Z7258 u74 74) u105 105),Z2965,Z2965⟩⟩,⟨⟨Z628,Z5501,Z628,Z628⟩,⟨(R u96 Z1450 96),(R Z6181 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2145,(R (R Z6910 u74 74) u105 105),Z2145,Z2145⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7446 u105 105),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z923,Z5681,Z923,Z923⟩,⟨(R u96 Z1644 96),(R Z6392 u122 122),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2363 48),(R Z7043 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3760,(R Z7546 u105 105),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5143,(R (R Z7752 u105 105) u123 123),(R u65 Z239 65)⟩,⟨Z1128,Z5825,Z1128,Z1128⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6718,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7197 u74 74),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z378,Z5380,Z378,Z378⟩,⟨(R u96 Z1236 96),(R Z6028 u125 125),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2006,Z6825,Z2006,Z2006⟩,⟨Z3067,(R (R Z7274 u74 74) u105 105),Z3067,Z3067⟩⟩,⟨⟨Z671,Z5541,Z671,Z671⟩,⟨(R u89 Z1503 89),(R Z6220 u74 74),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2206,Z6949,Z2206,Z2206⟩,⟨Z3397,(R (R Z7473 u105 105) u125 125),Z3397,Z3397⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5721,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1723,Z6435,Z1723,Z1723⟩,⟨(R u48 Z2407 48),Z7078,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3864,Z7588,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4848,Z7648,(R u65 Z117 65)⟩,⟨Z1025,Z5750,Z1025,Z1025⟩,⟨Z1796,Z6548,Z1796,Z1796⟩,⟨(R u48 Z2471 48),(R Z7117 u125 125),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z288,Z5253,Z7783,Z288⟩,⟨Z1154,Z5856,Z1154,Z1154⟩,⟨Z1940,(R Z6749 u74 74),Z1940,Z1940⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7219 u74 74),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z472,Z5417,Z472,Z472⟩,⟨(R u89 Z1335 89),(R Z6096 u123 123),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2032 48),(R Z6865 u105 105),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3166,Z7401,Z3166,Z3166⟩⟩,⟨⟨(R Z747 u11 11),Z5577,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1559 96),Z6326,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2280 112),Z6997,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3531,(R Z7500 u125 125),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z174,Z4916,(R Z7669 u105 105),Z174⟩,⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5777,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1828,Z6612,Z1828,Z1828⟩,⟨Z2628,(R Z7143 u123 123),Z2628,Z2628⟩⟩,⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5308,(R Z7818 u105 105),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1186,Z5872,Z1186,Z1186⟩,⟨Z1966,Z6781,Z1966,Z1966⟩,⟨Z2872,(R (R Z7236 u74 74) u123 123),Z2872,Z2872⟩⟩,⟨⟨(R Z590 u11 11),Z5476,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1419 32),(R Z6142 u105 105),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2071 112),(R Z6894 u105 105),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3226,(R Z7421 u123 123),Z3226,Z3226⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5637,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1602 96),Z6356,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R Z2342 u105 105) u125 125),(R Z7018 u105 105),(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,⟨Z3656,(R Z7532 u105 105),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z191,Z5056,(R Z7738 u122 122),Z191⟩,⟨Z1101,Z5805,Z1101,Z1101⟩,⟨Z1858,Z6676,Z1858,Z1858⟩,⟨Z2748,(R Z7167 u122 122),Z2748,Z2748⟩⟩,⟨⟨Z349,Z5362,Z349,Z349⟩,⟨(R u32 Z1206 32),Z5970,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1989,(R Z6799 u105 105),Z1989,Z1989⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R Z7262 u74 74) u122 122),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u9 Z637 9),Z5508,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1457 96),(R Z6186 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2159,(R (R Z6914 u74 74) u122 122),Z2159,Z2159⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7454 u105 105),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5697,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1648 96),Z6402,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2377 112),(R Z7047 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3764,(R (R Z7550 u105 105) u123 123),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z262,Z5160,(R Z7760 u122 122),Z262⟩,⟨Z1134,Z5829,Z1134,Z1134⟩,⟨Z1906,Z6727,Z1906,Z1906⟩,⟨(R Z2786 u114 114),(R (R Z7201 u74 74) u125 125),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z389,Z5391,Z389,Z389⟩,⟨(R u96 Z1244 96),Z6046,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2014,Z6839,Z2014,Z2014⟩,⟨Z3098,(R Z7279 u74 74),Z3098,Z3098⟩⟩,⟨⟨Z694,Z5550,Z694,Z694⟩,⟨(R Z1516 u125 125),(R (R Z6232 u74 74) u125 125),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R (R Z2236 u105 105) u123 123),(R Z6956 u122 122),(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,⟨Z3434,(R Z7478 u125 125),Z3434,Z3434⟩⟩,⟨⟨Z993,Z5727,Z993,Z993⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z6448 u125 125),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2411 48),Z7083,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3877,(R Z7594 u122 122),Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R Z7611 u125 125),(R u65 Z24 65)⟩,⟨Z1005,Z5738,Z1005,Z1005⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6466 u105 105),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2432 112),(R Z7094 u125 125),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5185,(R (R Z7767 u122 122) u125 125),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1141,Z5834,Z1141,Z1141⟩,⟨(R (R Z1922 u97 97) u117 117),Z6734,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2807,(R Z7207 u74 74),Z2807,Z2807⟩⟩,⟨⟨Z405,Z5403,Z405,Z405⟩,⟨(R u121 (R u89 Z1287 89) 121),Z6062,(R u121 (R u89 Z1287 89) 121),(R u121 (R u89 Z1287 89) 121)⟩,⟨Z2019,(R Z6847 u125 125),Z2019,Z2019⟩,⟨Z3109,(R (R Z7284 u74 74) u122 122),Z3109,Z3109⟩⟩,⟨⟨Z707,Z5560,Z707,Z707⟩,⟨(R u32 Z1532 32),Z6302,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2253 48),Z6966,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3452,(R Z7485 u125 125),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4860,Z7655,(R u75 (R u65 Z128 65) 75)⟩,⟨Z1031,Z5759,Z1031,Z1031⟩,⟨(R (R Z1814 u97 97) u115 115),(R Z6568 u125 125),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u112 Z2476 112),Z7132,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z293,Z5272,(R Z7791 u122 122),Z293⟩,⟨Z1163,Z5861,Z1163,Z1163⟩,⟨Z1950,(R Z6755 u74 74),Z1950,Z1950⟩,⟨Z2843,(R (R Z7224 u74 74) u122 122),Z2843,Z2843⟩⟩,⟨⟨(R u75 Z547 75),Z5430,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨Z1378,Z6110,Z1378,Z1378⟩,⟨(R u48 Z2044 48),(R Z6872 u123 123),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3182,Z7406,Z3182,Z3182⟩⟩,⟨⟨(R u75 Z763 75),Z5582,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u32 Z1575 32),Z6336,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2295,(R Z7002 u105 105),Z2295,Z2295⟩,⟨Z3572,(R Z7510 u123 123),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z180,Z4971,(R Z7676 u123 123),Z180⟩,⟨Z1076,Z5782,Z1076,Z1076⟩,⟨Z1844,(R Z6632 u105 105),Z1844,Z1844⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7148,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z332,Z5331,(R Z7823 u105 105),Z332⟩,⟨Z1191,Z5914,Z1191,Z1191⟩,⟨Z1971,Z6787,Z1971,Z1971⟩,⟨Z2888,(R Z7251 u74 74),Z2888,Z2888⟩⟩,⟨⟨(R Z617 u74 74),Z5482,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1430 32),Z6156,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u9 Z2090 9),(R Z6902 u74 74),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R (R Z3258 u123 123) u125 125),Z7428,(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨Z894,Z5658,Z894,Z894⟩,⟨(R u96 Z1607 96),Z6372,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R Z2347 u105 105) u125 125),(R Z7025 u123 123),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3677,(R Z7538 u125 125),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5089,(R Z7745 u122 122),(R u65 Z226 65)⟩,⟨Z1119,Z5812,Z1119,Z1119⟩,⟨Z1866,(R Z6696 u123 123),Z1866,Z1866⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z7189 u74 74),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z354,Z5371,Z354,Z354⟩,⟨(R u32 Z1216 32),Z5996,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1994,(R Z6811 u105 105),Z1994,Z1994⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7267 u74 74),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z660,Z5529,Z660,Z660⟩,⟨Z1481,(R Z6204 u74 74),Z1481,Z1481⟩,⟨(R (R (R Z2186 u74 74) u105 105) u122 122),Z6934,(R (R (R Z2186 u74 74) u105 105) u122 122),(R (R (R Z2186 u74 74) u105 105) u122 122)⟩,⟨Z3337,(R Z7460 u125 125),Z3337,Z3337⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5707,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1653 96),Z6416,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2388 112),(R (R Z7052 u74 74) u125 125),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3831,(R Z7563 u125 125),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4784,(R (R Z7615 u105 105) u122 122),(R u65 Z65 65)⟩,⟨Z1017,Z5743,Z1017,Z1017⟩,⟨(R (R Z1763 u97 97) u114 114),Z6480,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u112 Z2436 112),Z7109,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z281,Z5192,(R Z7775 u125 125),Z281⟩,⟨Z1145,Z5845,Z1145,Z1145⟩,⟨Z1927,Z6740,Z1927,Z1927⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7211 u74 74),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R (R u9 Z429 9) u11 11) u25 25),Z5409,(R (R (R u9 Z429 9) u11 11) u25 25),(R (R (R u9 Z429 9) u11 11) u25 25)⟩,⟨Z1322,Z6072,Z1322,Z1322⟩,⟨Z2023,(R Z6854 u123 123),Z2023,Z2023⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R Z7288 u74 74) u123 123),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z723 u74 74),Z5564,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1546 96),Z6316,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2261 48),(R Z6975 u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3462,Z7489,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z158,Z4888,(R Z7659 u125 125),Z158⟩,⟨Z1038,Z5767,Z1038,Z1038⟩,⟨Z1819,Z6584,Z1819,Z1819⟩,⟨(R u112 Z2480 112),(R Z7136 u125 125),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z297,Z5287,(R Z7797 u105 105),Z297⟩,⟨Z1175,Z5865,Z1175,Z1175⟩,⟨Z1955,(R Z6759 u74 74),Z1955,Z1955⟩,⟨Z2862,(R Z7229 u74 74),Z2862,Z2862⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z5455,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u75 Z1394 75),Z6129,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u48 Z2050 48),(R Z6880 u125 125),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3207 u122 122) u125 125),Z7413,(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨(R u75 Z768 75),Z5586,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u32 Z1579 32),(R Z6342 u123 123),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2311,(R Z7008 u125 125),Z2311,Z2311⟩,⟨Z3615,(R Z7524 u105 105),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z184,Z5011,(R (R Z7685 u122 122) u123 123),Z184⟩,⟨(R (R Z1091 u81 81) u117 117),Z5786,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1848,(R (R Z6648 u105 105) u123 123),Z1848,Z1848⟩,⟨Z2673,(R Z7154 u105 105),Z2673,Z2673⟩⟩,⟨⟨Z340,Z5337,(R (R Z7827 u105 105) u122 122),Z340⟩,⟨Z1195,Z5938,Z1195,Z1195⟩,⟨Z1975,(R Z6791 u123 123),Z1975,Z1975⟩,⟨Z2958,(R (R Z7255 u74 74) u123 123),Z2958,Z2958⟩⟩,⟨⟨Z622,Z5489,Z622,Z622⟩,⟨(R u96 Z1444 96),(R Z6173 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2139,(R Z6907 u74 74),Z2139,Z2139⟩,⟨Z3264,(R Z7433 u125 125),Z3264,Z3264⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5671,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1636 32),Z6380,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2360 48),(R Z7039 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3721,(R Z7543 u122 122),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5114,(R Z7749 u105 105),(R u65 Z233 65)⟩,⟨Z1125,Z5816,Z1125,Z1125⟩,⟨Z1873,(R (R Z6712 u123 123) u125 125),Z1873,Z1873⟩,⟨Z2775,(R Z7194 u74 74),Z2775,Z2775⟩⟩,⟨⟨Z374,Z5376,Z374,Z374⟩,⟨(R u96 Z1229 96),Z6012,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2001,Z6821,Z2001,Z2001⟩,⟨Z3052,(R (R Z7271 u74 74) u125 125),Z3052,Z3052⟩⟩,⟨⟨(R Z667 u73 73),Z5537,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u89 Z1497 89),(R (R Z6208 u74 74) u105 105),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2192,Z6941,Z2192,Z2192⟩,⟨Z3393,(R Z7470 u105 105),Z3393,Z3393⟩⟩,⟨⟨Z979,Z5715,Z979,Z979⟩,⟨(R u96 Z1657 96),Z6428,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2404 48),Z7074,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3861,Z7568,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4812,Z7644,(R Z87 u74 74)⟩,⟨Z1022,Z5747,Z1022,Z1022⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z6536,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2461 48),Z7113,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z285,Z5217,(R (R Z7779 u105 105) u122 122),Z285⟩,⟨Z1149,Z5852,Z1149,Z1149⟩,⟨Z1932,(R Z6745 u122 122),Z1932,Z1932⟩,⟨Z2833,(R Z7215 u74 74),Z2833,Z2833⟩⟩,⟨⟨(R u9 Z466 9),Z5414,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨Z1327,Z6084,Z1327,Z1327⟩,⟨Z2027,(R Z6860 u122 122),Z2027,Z2027⟩,⟨Z3163,(R (R (R Z7292 u74 74) u123 123) u125 125),Z3163,Z3163⟩⟩,⟨⟨Z740,Z5571,Z740,Z740⟩,⟨(R u96 Z1556 96),(R Z6322 u105 105),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2274 112),(R Z6994 u105 105),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3515,(R Z7494 u105 105),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z4902,(R Z7665 u123 123),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1042,Z5774,Z1042,Z1042⟩,⟨Z1824,(R Z6600 u125 125),Z1824,Z1824⟩,⟨(R u112 Z2484 112),Z7140,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z308,Z5304,(R (R Z7801 u105 105) u123 123),Z308⟩,⟨Z1181,Z5869,Z1181,Z1181⟩,⟨Z1959,(R (R Z6763 u74 74) u125 125),Z1959,Z1959⟩,⟨Z2867,(R Z7233 u74 74),Z2867,Z2867⟩⟩,⟨⟨Z565,Z5464,Z565,Z565⟩,⟨(R u75 Z1403 75),Z6136,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2065 112),Z6891,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3223,Z7417,Z3223,Z3223⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5628,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1599 96),(R Z6346 u125 125),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2315,(R Z7014 u123 123),Z2315,Z2315⟩,⟨Z3619,(R Z7529 u123 123),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z188,Z5049,Z7735,Z188⟩,⟨Z1096,Z5794,Z1096,Z1096⟩,⟨Z1854,(R Z6664 u122 122),Z1854,Z1854⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z7161 u123 123),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z346,Z5353,(R (R (R Z7831 u105 105) u122 122) u125 125),Z346⟩,⟨Z1199,Z5956,Z1199,Z1199⟩,⟨Z1981,Z6796,Z1981,Z1981⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7259 u74 74),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u9 Z630 9),Z5504,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1451 96),(R Z6182 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2146,(R Z6911 u74 74),Z2146,Z2146⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7449,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5684,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1645 96),(R Z6396 u123 123),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2364 48),(R Z7044 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3761,(R Z7547 u105 105),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z244,Z5146,(R (R Z7753 u105 105) u125 125),Z244⟩,⟨Z1130,Z5826,Z1130,Z1130⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6721,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7198 u74 74),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z379,Z5381,Z379,Z379⟩,⟨(R u96 Z1238 96),(R Z6036 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2007,(R Z6826 u122 122),Z2007,Z2007⟩,⟨Z3075,(R (R (R Z7275 u74 74) u105 105) u122 122),Z3075,Z3075⟩⟩,⟨⟨Z676,Z5543,Z676,Z676⟩,⟨(R u89 Z1504 89),(R (R Z6221 u74 74) u122 122),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R Z2214 u11 11),Z6950,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3399,Z7474,Z3399,Z3399⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5723,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6436,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2408 48),(R Z7080 u123 123),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3874,(R Z7590 u105 105),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4850,(R Z7649 u122 122),(R u65 Z118 65)⟩,⟨Z1027,Z5751,Z1027,Z1027⟩,⟨Z1798,Z6552,Z1798,Z1798⟩,⟨(R u112 Z2472 112),Z7128,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z289,Z5257,(R Z7786 u125 125),Z289⟩,⟨Z1159,Z5857,Z1159,Z1159⟩,⟨Z1943,(R Z6750 u74 74),Z1943,Z1943⟩,⟨(R Z2838 u115 115),(R (R Z7220 u74 74) u105 105),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z475,Z5422,Z475,Z475⟩,⟨(R u89 Z1338 89),(R Z6098 u125 125),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2035 48),(R (R Z6866 u105 105) u122 122),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3167,Z7402,Z3167,Z3167⟩⟩,⟨⟨Z748,Z5578,Z748,Z748⟩,⟨(R u96 Z1560 96),Z6328,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2281 112),(R Z6998 u122 122),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3533,Z7503,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z175,Z4919,(R (R Z7670 u105 105) u122 122),Z175⟩,⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5778,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1832,Z6616,Z1832,Z1832⟩,⟨Z2645,(R Z7144 u125 125),Z2645,Z2645⟩⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5309,(R Z7819 u105 105),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1187,Z5874,Z1187,Z1187⟩,⟨Z1967,Z6783,Z1967,Z1967⟩,⟨Z2873,(R (R Z7237 u74 74) u125 125),Z2873,Z2873⟩⟩,⟨⟨Z591,Z5477,Z591,Z591⟩,⟨(R u32 Z1420 32),(R Z6143 u105 105),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2073 112),Z6896,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3232,(R Z7422 u125 125),Z3232,Z3232⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5645,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1603 96),Z6364,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2343 u105 105),(R (R Z7019 u105 105) u122 122),(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3658,Z7533,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z192,Z5058,(R Z7739 u123 123),Z192⟩,⟨Z1102,Z5807,Z1102,Z1102⟩,⟨Z1859,(R Z6680 u122 122),Z1859,Z1859⟩,⟨Z2749,(R Z7168 u123 123),Z2749,Z2749⟩⟩,⟨⟨Z350,Z5363,Z350,Z350⟩,⟨(R u32 Z1209 32),Z5977,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1990,(R Z6804 u123 123),Z1990,Z1990⟩,⟨Z3005,(R (R Z7263 u74 74) u123 123),Z3005,Z3005⟩⟩,⟨⟨Z647,Z5514,Z647,Z647⟩,⟨(R u96 Z1458 96),(R Z6187 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2162,(R (R Z6915 u74 74) u123 123),Z2162,Z2162⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7456,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z936,Z5700,Z936,Z936⟩,⟨(R u96 Z1649 96),Z6404,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2378 112),(R Z7048 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3827,(R (R Z7551 u105 105) u125 125),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z263,Z5164,(R Z7761 u123 123),Z263⟩,⟨Z1137,Z5830,Z1137,Z1137⟩,⟨Z1912,(R Z6728 u122 122),Z1912,Z1912⟩,⟨Z2787,(R Z7202 u74 74),Z2787,Z2787⟩⟩,⟨⟨Z400,Z5393,Z400,Z400⟩,⟨(R u96 Z1245 96),Z6048,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2015,(R Z6841 u105 105),Z2015,Z2015⟩,⟨(R (R Z3099 u122 122) u123 123),(R (R Z7280 u74 74) u122 122),(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨Z695,Z5553,Z695,Z695⟩,⟨(R u32 Z1520 32),Z6294,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2243 48),(R Z6957 u123 123),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3436,(R Z7480 u122 122),Z3436,Z3436⟩⟩,⟨⟨Z995,Z5730,Z995,Z995⟩,⟨Z1749,Z6456,Z1749,Z1749⟩,⟨(R u112 Z2428 112),Z7085,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3878,(R Z7595 u123 123),Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3886,(R Z7612 u105 105),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z1014,Z5740,Z1014,Z1014⟩,⟨(R Z1760 u97 97),(R Z6468 u105 105),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2433 112),Z7097,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5186,(R (R Z7768 u123 123) u125 125),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1142,Z5836,Z1142,Z1142⟩,⟨(R (R Z1923 u97 97) u117 117),Z6736,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R Z7208 u74 74) u105 105),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5404,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u121 (R u89 Z1293 89) 121),Z6063,(R u121 (R u89 Z1293 89) 121),(R u121 (R u89 Z1293 89) 121)⟩,⟨Z2020,Z6848,Z2020,Z2020⟩,⟨Z3115,(R (R Z7285 u74 74) u123 123),Z3115,Z3115⟩⟩,⟨⟨(R Z718 u74 74),Z5561,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1533 32),Z6310,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2254 48),(R Z6969 u123 123),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3454,(R (R Z7486 u122 122) u123 123),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4865,Z7656,(R u75 (R u65 Z129 65) 75)⟩,⟨Z1035,Z5760,Z1035,Z1035⟩,⟨(R (R Z1815 u97 97) u115 115),Z6572,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u112 Z2477 112),Z7133,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z294,Z5280,(R Z7792 u123 123),Z294⟩,⟨Z1164,Z5862,Z1164,Z1164⟩,⟨Z1951,(R Z6756 u74 74),Z1951,Z1951⟩,⟨Z2844,(R (R Z7225 u74 74) u123 123),Z2844,Z2844⟩⟩,⟨⟨(R u75 Z548 75),Z5436,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R (R Z1383 u11 11) u25 25),Z6112,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u48 Z2045 48),(R Z6873 u125 125),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3184,(R Z7409 u123 123),Z3184,Z3184⟩⟩,⟨⟨Z764,Z5583,Z764,Z764⟩,⟨(R u32 Z1576 32),(R Z6338 u122 122),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2303,Z7004,Z2303,Z2303⟩,⟨Z3579,(R Z7511 u125 125),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z181,Z5001,(R Z7680 u123 123),Z181⟩,⟨Z1082,Z5783,Z1082,Z1082⟩,⟨Z1845,(R Z6636 u105 105),Z1845,Z1845⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z7150 u123 123),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z333,Z5332,(R (R Z7824 u105 105) u122 122),Z333⟩,⟨Z1192,Z5922,Z1192,Z1192⟩,⟨Z1972,Z6788,Z1972,Z1972⟩,⟨Z2890,(R Z7252 u74 74),Z2890,Z2890⟩⟩,⟨⟨Z618,Z5484,Z618,Z618⟩,⟨(R u32 Z1431 32),(R Z6160 u122 122),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u9 Z2096 9),(R Z6903 u74 74),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R (R Z3259 u123 123) u125 125),Z7429,(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5661,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1608 96),(R Z6373 u105 105),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2350 48),(R Z7031 u122 122),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3684,(R Z7539 u105 105),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5095,(R Z7746 u123 123),(R u65 Z227 65)⟩,⟨Z1121,Z5813,Z1121,Z1121⟩,⟨Z1869,(R Z6700 u125 125),Z1869,Z1869⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z7190 u74 74),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z356,Z5372,Z356,Z356⟩,⟨(R u32 Z1218 32),Z6000,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1995,Z6813,Z1995,Z1995⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7268 u74 74),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z664,Z5531,Z664,Z664⟩,⟨Z1482,(R (R Z6205 u74 74) u105 105),Z1482,Z1482⟩,⟨(R (R (R Z2187 u74 74) u105 105) u122 122),Z6936,(R (R (R Z2187 u74 74) u105 105) u122 122),(R (R (R Z2187 u74 74) u105 105) u122 122)⟩,⟨Z3339,(R Z7461 u105 105),Z3339,Z3339⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5712,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1654 96),Z6420,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2389 112),Z7070,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3832,(R (R Z7564 u122 122) u123 123),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4785,(R (R Z7616 u105 105) u123 123),(R u65 Z67 65)⟩,⟨Z1018,Z5744,Z1018,Z1018⟩,⟨Z1765,(R Z6484 u122 122),Z1765,Z1765⟩,⟨(R u112 Z2437 112),Z7110,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z282,Z5203,(R Z7776 u105 105),Z282⟩,⟨Z1146,Z5846,Z1146,Z1146⟩,⟨Z1928,(R Z6741 u105 105),Z1928,Z1928⟩,⟨Z2821,(R (R Z7212 u74 74) u122 122),Z2821,Z2821⟩⟩,⟨⟨(R u9 Z460 9),Z5410,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨Z1323,(R Z6074 u105 105),Z1323,Z1323⟩,⟨Z2024,(R Z6855 u125 125),Z2024,Z2024⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R Z7289 u74 74) u125 125),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z724,Z5565,Z724,Z724⟩,⟨(R u96 Z1547 96),Z6318,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2266 u172 172),(R Z6981 u125 125),(R Z2266 u172 172),(R Z2266 u172 172)⟩,⟨Z3465,Z7491,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z159,Z4896,(R Z7660 u105 105),Z159⟩,⟨Z1039,Z5770,Z1039,Z1039⟩,⟨Z1820,Z6588,Z1820,Z1820⟩,⟨(R u112 Z2481 112),Z7137,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z298,Z5293,(R Z7798 u105 105),Z298⟩,⟨Z1177,Z5866,Z1177,Z1177⟩,⟨Z1956,(R Z6760 u74 74),Z1956,Z1956⟩,⟨Z2864,(R Z7230 u74 74),Z2864,Z2864⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5459,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u89 Z1397 89),Z6130,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2058 112),(R Z6884 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3208 u125 125),Z7414,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z774,Z5597,Z774,Z774⟩,⟨(R u32 Z1580 32),(R Z6343 u123 123),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2312,(R Z7009 u105 105),Z2312,Z2312⟩,⟨Z3616,Z7525,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z185,Z5028,(R (R Z7687 u123 123) u125 125),Z185⟩,⟨(R (R Z1093 u81 81) u117 117),Z5787,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1850,(R (R Z6652 u105 105) u125 125),Z1850,Z1850⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z7155 u105 105) u122 122),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z341,Z5338,(R (R Z7828 u105 105) u123 123),Z341⟩,⟨Z1196,(R Z5942 u122 122),Z1196,Z1196⟩,⟨Z1976,(R Z6792 u125 125),Z1976,Z1976⟩,⟨Z2959,(R (R Z7256 u74 74) u125 125),Z2959,Z2959⟩⟩,⟨⟨(R u9 Z624 9),Z5493,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1445 96),(R Z6174 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2142,(R Z6908 u74 74),Z2142,Z2142⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7444,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z920,Z5678,Z920,Z920⟩,⟨(R u32 Z1642 32),Z6384,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2361 48),(R Z7040 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3758,(R Z7544 u123 123),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5137,(R Z7750 u105 105),(R u65 Z237 65)⟩,⟨Z1126,Z5823,Z1126,Z1126⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z6714 u74 74),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨Z2776,(R (R Z7195 u74 74) u105 105),Z2776,Z2776⟩⟩,⟨⟨Z375,Z5377,Z375,Z375⟩,⟨(R u96 Z1232 96),Z6016,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2002,(R Z6822 u105 105),Z2002,Z2002⟩,⟨Z3054,(R (R Z7272 u74 74) u105 105),Z3054,Z3054⟩⟩,⟨⟨(R Z669 u73 73),Z5538,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u89 Z1498 89),(R Z6212 u74 74),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2197,(R Z6943 u122 122),Z2197,Z2197⟩,⟨Z3394,(R (R Z7471 u105 105) u122 122),Z3394,Z3394⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5716,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1658 96),Z6432,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2405 48),(R Z7075 u105 105),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3862,Z7569,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4818,(R Z7645 u105 105),(R u65 Z115 65)⟩,⟨Z1023,Z5748,Z1023,Z1023⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z6540,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2462 48),Z7114,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z286,Z5230,(R (R Z7780 u105 105) u123 123),Z286⟩,⟨Z1151,Z5854,Z1151,Z1151⟩,⟨Z1933,(R Z6746 u123 123),Z1933,Z1933⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7217 u74 74),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨(R u9 Z469 9),Z5415,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R Z1329 u25 25),Z6088,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2028,(R Z6863 u105 105),Z2028,Z2028⟩,⟨Z3164,Z7398,Z3164,Z3164⟩⟩,⟨⟨(R Z745 u11 11),Z5574,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1557 96),(R Z6323 u105 105),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2275 112),Z6995,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3527,Z7497,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z4903,(R Z7667 u105 105),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1044,Z5775,Z1044,Z1044⟩,⟨Z1826,(R Z6604 u105 105),Z1826,Z1826⟩,⟨(R u112 Z2485 112),Z7141,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z309,Z5305,(R (R Z7802 u105 105) u125 125),Z309⟩,⟨Z1184,Z5870,Z1184,Z1184⟩,⟨Z1960,Z6779,Z1960,Z1960⟩,⟨Z2869,(R Z7234 u74 74),Z2869,Z2869⟩⟩,⟨⟨Z580,Z5470,Z580,Z580⟩,⟨(R u32 Z1414 32),Z6140,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2067 112),Z6892,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3224,Z7418,Z3224,Z3224⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5631,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1600 96),(R Z6347 u125 125),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2330,(R Z7016 u105 105),Z2330,Z2330⟩,⟨Z3620,(R Z7530 u125 125),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z189,Z5050,Z7736,Z189⟩,⟨Z1099,Z5797,Z1099,Z1099⟩,⟨Z1856,(R Z6668 u123 123),Z1856,Z1856⟩,⟨(R Z2680 u114 114),(R Z7162 u125 125),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z347,Z5359,(R (R (R Z7832 u105 105) u123 123) u125 125),Z347⟩,⟨Z1200,(R Z5961 u74 74),Z1200,Z1200⟩,⟨Z1984,Z6797,Z1984,Z1984⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z7260 u74 74),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u9 Z631 9),Z5505,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1452 96),(R Z6184 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2153,(R Z6912 u74 74),Z2153,Z2153⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7452 u125 125),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5686,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1646 96),(R Z6398 u125 125),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2375 112),(R Z7045 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3762,(R Z7548 u105 105),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z247,Z5147,(R Z7757 u123 123),Z247⟩,⟨Z1131,Z5827,Z1131,Z1131⟩,⟨Z1899,Z6723,Z1899,Z1899⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z7199 u74 74) u122 122),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z380,Z5388,Z380,Z380⟩,⟨(R u96 Z1241 96),Z6042,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2009,(R Z6827 u123 123),Z2009,Z2009⟩,⟨Z3077,(R (R (R Z7276 u74 74) u105 105) u123 123),Z3077,Z3077⟩⟩,⟨⟨Z678,Z5547,Z678,Z678⟩,⟨Z1506,(R (R Z6224 u74 74) u122 122),Z1506,Z1506⟩,⟨(R u75 Z2224 75),Z6951,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3401,(R Z7476 u122 122),Z3401,Z3401⟩⟩,⟨⟨Z989,Z5724,Z989,Z989⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z6440 u122 122),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2409 48),(R Z7081 u125 125),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3875,Z7591,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4854,(R Z7650 u123 123),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1028,Z5752,Z1028,Z1028⟩,⟨Z1800,Z6556,Z1800,Z1800⟩,⟨(R u112 Z2473 112),Z7129,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z290,Z5263,Z7787,Z290⟩,⟨Z1160,Z5858,Z1160,Z1160⟩,⟨Z1944,(R Z6751 u74 74),Z1944,Z1944⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7221 u74 74),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z478,Z5423,Z478,Z478⟩,⟨(R (R Z1359 u74 74) u122 122),(R Z6100 u125 125),(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R u48 Z2038 48),(R (R Z6867 u105 105) u123 123),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3175,Z7403,Z3175,Z3175⟩⟩,⟨⟨(R Z749 u11 11),Z5579,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1561 96),Z6330,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2285 112),(R Z6999 u123 123),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3536,Z7504,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z177,Z4932,(R (R Z7671 u105 105) u123 123),Z177⟩,⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5779,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1834,(R Z6620 u122 122),Z1834,Z1834⟩,⟨Z2646,(R Z7145 u105 105),Z2646,Z2646⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5312,(R (R Z7820 u105 105) u122 122),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1188,Z5879,Z1188,Z1188⟩,⟨Z1968,Z6784,Z1968,Z1968⟩,⟨Z2878,(R Z7248 u74 74),Z2878,Z2878⟩⟩,⟨⟨(R u75 Z599 75),Z5478,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1424 32),(R Z6144 u105 105),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2074 112),(R Z6898 u122 122),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3235,Z7424,Z3235,Z3235⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5648,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1604 96),Z6368,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R Z2344 u105 105) u125 125),(R (R Z7020 u105 105) u123 123),(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,⟨Z3660,Z7534,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z193,Z5062,(R Z7740 u125 125),Z193⟩,⟨Z1104,Z5809,Z1104,Z1104⟩,⟨Z1860,(R Z6684 u123 123),Z1860,Z1860⟩,⟨Z2750,(R Z7169 u125 125),Z2750,Z2750⟩⟩,⟨⟨Z351,Z5368,Z351,Z351⟩,⟨(R u32 Z1210 32),Z5979,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1991,Z6806,Z1991,Z1991⟩,⟨Z3006,(R (R Z7264 u74 74) u125 125),Z3006,Z3006⟩⟩,⟨⟨Z654,Z5519,Z654,Z654⟩,⟨Z1466,(R Z6188 u74 74),Z1466,Z1466⟩,⟨(R (R Z2183 u105 105) u122 122),(R (R Z6916 u74 74) u125 125),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨Z3331,Z7457,Z3331,Z3331⟩⟩,⟨⟨Z941,Z5702,Z941,Z941⟩,⟨(R u96 Z1650 96),Z6412,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2385 112),(R Z7049 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3828,(R Z7555 u123 123),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z267,Z5171,(R Z7762 u125 125),Z267⟩,⟨Z1138,Z5831,Z1138,Z1138⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6730 u125 125),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2795,(R Z7203 u74 74),Z2795,Z2795⟩⟩,⟨⟨Z401,Z5394,Z401,Z401⟩,⟨(R u96 Z1247 96),Z6052,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2016,Z6842,Z2016,Z2016⟩,⟨(R (R Z3101 u122 122) u123 123),(R (R Z7281 u74 74) u123 123),(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨Z697,Z5554,Z697,Z697⟩,⟨(R u32 Z1522 32),Z6296,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2247 48),Z6961,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3437,(R Z7481 u123 123),Z3437,Z3437⟩⟩,⟨⟨Z999,Z5731,Z999,Z999⟩,⟨Z1751,Z6460,Z1751,Z1751⟩,⟨(R u112 Z2429 112),(R Z7088 u105 105),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3879,(R Z7598 u105 105),Z3879,Z3879⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41519 ok41519)
