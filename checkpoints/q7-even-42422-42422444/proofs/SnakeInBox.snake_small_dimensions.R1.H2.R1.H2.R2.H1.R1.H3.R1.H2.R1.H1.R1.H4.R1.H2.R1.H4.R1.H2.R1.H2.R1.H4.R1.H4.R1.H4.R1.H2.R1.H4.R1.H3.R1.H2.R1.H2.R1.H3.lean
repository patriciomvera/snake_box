import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s20347 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 1157555957258895398) (lf 1171593) (lf 1171593)) (node (lf 105015911276699) (lf 891820488694218820) (lf 105015911276699) (lf 105015911276699)) (lf 14966972575) (lf 3408249)) (node (node (lf 47832447049751) (lf 738668413341433864) (lf 47832447049751) (lf 47832447049751)) (node (lf 14430052551) (lf 9003083054849314373668) (lf 14430052551) (lf 14430052551)) (lf 62129856700463) (lf 9372026947921477763116)) (node (node (lf 11544101029) (lf 135249326424172) (lf 11544101029) (lf 11544101029)) (node (lf 5436448785) (lf 1098986069003436100) (lf 5436448785) (lf 5436448785)) (lf 13872528070710259286072) (lf 9150666026733141884986)) (node (node (lf 168229171789875) (lf 1108019658282156148) (lf 168229171789875) (lf 168229171789875)) (lf 9076798002144061571222) (lf 3490065) (lf 135250735890550))) (node (node (node (lf 10268844169) (lf 107762944933956) (lf 10268844169) (lf 10268844169)) (node (lf 12685058205) (lf 135250265948268) (lf 12685058205) (lf 12685058205)) (lf 1777825) (lf 9372080975723843518480)) (node (node (lf 84628054252200188107210760) (lf 882780301003620360) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 119310502109321) (lf 9002902911963730853926) (lf 119310502109321) (lf 119310502109321)) (lf 16175194321) (lf 8855401021365870575662)) (node (node (lf 101716168335525) (lf 115459056844882) (lf 101716168335525) (lf 101716168335525)) (node (lf 185823505580115) (lf 9076870049835984470086) (lf 185823505580115) (lf 185823505580115)) (lf 139105067163835) (lf 9150666037728258162766)) (node (node (lf 103915996995749) (lf 7231871356900223533078) (lf 103915996995749) (lf 103915996995749)) (lf 16711885001) (lf 3260711) (lf 134151224279156))) (node (node (node (lf 918828892453732493) (lf 1107994370789785670) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 499761) (lf 801730900873592868) (lf 499761) (lf 499761)) (lf 1892551) (lf 6715371534432717832222)) (node (node (lf 1279072875734892573) (lf 115459056828498) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 121509793849541) (lf 8781532982476628590642) (lf 121509793849541) (lf 121509793849541)) (lf 68727597867093) (lf 7896044233139708969014)) (node (node (lf 846773498580074636) (lf 91268995448870) (lf 846773498580074636) (lf 846773498580074636)) (lf 134705007206611) (lf 69827243728991) (lf 9372063014101892137072)) (node (node (lf 101717107957927) (lf 9002902903167637831702) (lf 101717107957927) (lf 101717107957927)) (lf 138003407855819) (lf 3440961) (lf 1107974029086474262))) (node (node (node (lf 114908697043081) (lf 1157560358258262098) (lf 114908697043081) (lf 114908697043081)) (node (lf 2105505) (lf 9002902910864219226148) (lf 2105505) (lf 2105505)) (lf 136355549610152) (lf 9372026945722454507560)) (node (node (lf 122606218076303) (lf 1098969577939697702) (lf 122606218076303) (lf 122606218076303)) (node (lf 114912858267791) (lf 8781541999571487998020) (lf 114912858267791) (lf 114912858267791)) (lf 66528440148023) (lf 9298239977124063477814)) (node (node (lf 3288702993) (lf 1098987170259959878) (lf 3288702993) (lf 3288702993)) (lf 65426781003799) (lf 1056893) (lf 1107974028146950152)) (node (node (lf 8120639541) (lf 882795697253416996) (lf 8120639541) (lf 8120639541)) (lf 16980353237) (lf 3318163) (lf 1157532867380150308)))) (node (node (node (node (lf 1237135) (lf 1157562554328760358) (lf 1237135) (lf 1237135)) (node (lf 1126004373065261234) (lf 1098986071553638468) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 106390194915959185433296928) (lf 3506553)) (node (node (lf 100615985504407) (lf 738675010411200520) (lf 100615985504407) (lf 100615985504407)) (node (lf 40136939708425) (lf 7231925408891845099558) (lf 40136939708425) (lf 40136939708425)) (lf 132507192090799) (lf 9150404811357684154414)) (node (node (lf 161631296618535) (lf 738672811790598166) (lf 161631296618535) (lf 161631296618535)) (node (lf 14027448525) (lf 9076897070334237114436) (lf 14027448525) (lf 14027448525)) (lf 16712130745) (lf 9372026963314640552008)) (node (node (lf 133603213631667) (lf 747682210605482006) (lf 133603213631667) (lf 133603213631667)) (lf 8120901719) (lf 3408153) (lf 141298251186212))) (node (node (node (lf 13490135177) (lf 1098986069003108385) (lf 13490135177) (lf 13490135177)) (node (lf 4228309023) (lf 6567788577942053109796) (lf 4228309023) (lf 4228309023)) (lf 1925351) (lf 7896026202248525037592)) (node (node (lf 14563877015) (lf 82472902688790) (lf 14563877015) (lf 14563877015)) (node (lf 129206509478091) (lf 1098989370893828134) (lf 129206509478091) (lf 129206509478091)) (lf 16846332147) (lf 9298140893534214635566)) (node (node (lf 11879653541) (lf 801730903155294244) (lf 11879653541) (lf 11879653541)) (node (lf 1089990970954121427) (lf 134153975529580) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 9372081034555501002938) (lf 9372081009808703979598)) (node (node (lf 16443154611) (lf 9002758787979561713686) (lf 16443154611) (lf 16443154611)) (lf 67626206978131) (lf 3195179) (lf 141304022548602))) (node (node (node (lf 11745353871) (lf 141301338685522) (lf 11745353871) (lf 11745353871)) (node (lf 1564849) (lf 7305793448880598712356) (lf 1564849) (lf 1564849)) (lf 16040911015) (lf 9297996769550045495326)) (node (node (lf 14832345243) (lf 882795696313892900) (lf 14832345243) (lf 14832345243)) (node (lf 121509793800333) (lf 891810590002561074) (lf 121509793800333) (lf 121509793800333)) (lf 68727329169461) (lf 9371846809433940754486)) (node (node (lf 1433647) (lf 945853787812806706) (lf 1433647) (lf 1433647)) (lf 16443416787) (lf 140204578889951) (lf 141303216980001)) (node (node (lf 135802505322675) (lf 1107996569074843670) (lf 135802505322675) (lf 135802505322675)) (lf 9224371956933029675210) (lf 3342663) (lf 141298385502246))) (node (node (node (lf 12147990681) (lf 134151224066156) (lf 12147990681) (lf 12147990681)) (node (lf 5704851525) (lf 1071967772995338276) (lf 5704851525) (lf 5704851525)) (lf 137454927306954) (lf 9371729710346070769708)) (node (node (lf 8191210140627843072142) (lf 107761535647812) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 131406606491851) (lf 945866985576218692) (lf 131406606491851) (lf 131406606491851)) (lf 136905775538391) (lf 9372080996614564446262)) (node (node (lf 11879702701) (lf 134153975742580) (lf 11879702701) (lf 11879702701)) (lf 119311441748119) (lf 2105593) (lf 10805788812)) (node (node (lf 12416639145) (lf 90170289127460) (lf 12416639145) (lf 12416639145)) (lf 6376087631) (lf 3244399) (lf 1157559255659610148)))) (node (node (node (node (lf 1630359) (lf 141299190431794) (lf 1630359) (lf 1630359)) (node (lf 8389107765) (lf 1107994370320023622) (lf 8389107765) (lf 8389107765)) (lf 2105567) (lf 3416479)) (node (node (lf 118209782161559) (lf 6567779555349635563528) (lf 118209782161559) (lf 118209782161559)) (node (lf 114912455614661) (lf 9002812839971183280166) (lf 114912455614661) (lf 114912455614661)) (lf 9372026984762366017710) (lf 8043618181331607306286)) (node (node (lf 11745435815) (lf 111060741898262) (lf 11745435815) (lf 11745435815)) (node (lf 14027432137) (lf 1098989373041311814) (lf 14027432137) (lf 14027432137)) (lf 69827377979483) (lf 9298140910026889052236)) (node (node (lf 133053390700723) (lf 7231862349700968775702) (lf 133053390700723) (lf 133053390700723)) (lf 8120901657) (lf 3375389) (lf 141300398669892))) (node (node (node (lf 900812294652559497) (lf 1157560357318737988) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 17114325179) (lf 7748380198661611896868) (lf 17114325179) (lf 17114325179)) (lf 958573) (lf 8855401009271242670104)) (node (node (lf 120409073901723) (lf 108861181755462) (lf 120409073901723) (lf 120409073901723)) (node (lf 119860593524939) (lf 1125991174495895590) (lf 119860593524939) (lf 119860593524939)) (lf 16577880275) (lf 9372026949020989390894)) (node (node (lf 6789194545579406164104) (lf 945846091231412260) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 133055538446547) (lf 1098993765584830546) (lf 133055538446547) (lf 133055538446547)) (lf 68727732084845) (lf 9298239994716249522262)) (node (node (lf 16443154597) (lf 7305793441184017317910) (lf 16443154597) (lf 16443154597)) (lf 138003542139083) (lf 3277107) (lf 891801246972297238))) (node (node (node (lf 927837191354318991) (lf 134153975898228) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1548465) (lf 8781532974780047196196) (lf 1548465) (lf 1548465)) (lf 16711999689) (lf 9372026940224896368670)) (node (node (lf 1302559) (lf 90169349603364) (lf 1302559) (lf 1302559)) (node (lf 990906280989720716) (lf 9002956961756329164850) (lf 990906280989720716) (lf 990906280989720716)) (lf 1135043461982863572) (lf 8855364996966898057270)) (node (node (lf 131404458746023) (lf 111063828906052) (lf 131404458746023) (lf 131404458746023)) (lf 134705007206597) (lf 140204310388959) (lf 1157507576733286408)) (node (node (lf 135801968320663) (lf 1098960780235997206) (lf 135801968320663) (lf 135801968320663)) (lf 8389369941) (lf 3359055) (lf 115459526705234))) (node (node (node (lf 12080873624) (lf 1157559260625666158) (lf 12080873624) (lf 12080873624)) (node (lf 13691846853) (lf 945846088949710884) (lf 13691846853) (lf 13691846853)) (lf 68727060930605) (lf 9297996777246626889772)) (node (node (lf 270353) (lf 1107994369380499526) (lf 270353) (lf 270353)) (node (lf 122609439662223) (lf 1107996572161851460) (lf 122609439662223) (lf 122609439662223)) (lf 9372063017957968363734) (lf 8855364999165921312826)) (node (node (lf 11879686289) (lf 1098993767329726546) (lf 11879686289) (lf 11879686289)) (lf 122609976631447) (lf 3350935) (lf 108862456823878)) (node (node (lf 16711622837) (lf 891803996019802150) (lf 16711622837) (lf 16711622837)) (lf 14967070935) (lf 3441009) (lf 1157522971909570598)))) (node (node (node (node (lf 22541666230281) (lf 1157562555134066738) (lf 22541666230281) (lf 22541666230281)) (node (lf 12685107373) (lf 135253487468662) (lf 12685107373) (lf 12685107373)) (lf 2105565) (lf 7896026197850478526480)) (node (node (lf 14429905047) (lf 9224110701968642834440) (lf 14429905047) (lf 14429905047)) (node (lf 13490512009) (lf 9002893904764476096550) (lf 13490512009) (lf 13490512009)) (lf 9372022478413690945710) (lf 9371783754641110941742)) (node (node (lf 1384489) (lf 91269801033766) (lf 1384489) (lf 1384489)) (node (lf 14027399313) (lf 1098987168515063878) (lf 14027399313) (lf 14027399313)) (lf 1702429936633724986) (lf 9150548944137946316878)) (node (node (lf 11363716799950966136868) (lf 738672809508896790) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 14564384921) (lf 3408159) (lf 141301338194002))) (node (node (node (lf 112711552966797) (lf 141300532609094) (lf 112711552966797) (lf 112711552966797)) (node (lf 17114325167) (lf 7231925407792333471780) (lf 17114325167) (lf 17114325167)) (lf 958501) (lf 9372080980121890029592)) (node (node (lf 119859250954395) (lf 738672811656380438) (lf 119859250954395) (lf 119859250954395)) (node (lf 1495245659191222340) (lf 7305793456577180106802) (lf 1495245659191222340) (lf 1495245659191222340)) (lf 16309182643) (lf 9371783757939645825076)) (node (node (lf 7315267629) (lf 1125990076326559780) (lf 7315267629) (lf 7315267629)) (node (lf 119311307530437) (lf 9224471030620763357266) (lf 119311307530437) (lf 119311307530437)) (lf 1153060609606779068) (lf 9372081014206750490710)) (node (node (lf 65424633258023) (lf 8781532967083465801750) (lf 65424633258023) (lf 65424633258023)) (lf 122610245066907) (lf 3424565) (lf 141297311383574))) (node (node (node (lf 10035389090458612408328) (lf 115459526328402) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 1515681) (lf 909835987386417188) (lf 1515681) (lf 1515681)) (lf 136355549855944) (lf 9371729708147047514152)) (node (node (lf 87421577519247) (lf 1125990076192342052) (lf 87421577519247) (lf 87421577519247)) (node (lf 1504262754990161999) (lf 9224471013028577312818) (lf 1504262754990161999) (lf 1504262754990161999)) (lf 1135043461982617780) (lf 8043744286519220420662)) (node (node (lf 1071961176731410574) (lf 1098986070748332100) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 9003002018649834406084) (lf 9445881521099197104318) (lf 1157540562082611208)) (node (node (lf 9076626847213796245654) (lf 9076897045045469675542) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14832853197) (lf 3342675) (lf 141303619993716))) (node (node (node (lf 1237015) (lf 1157560360539963508) (lf 1237015) (lf 1237015)) (node (lf 179225630408775) (lf 1071946878650515492) (lf 179225630408775) (lf 179225630408775)) (lf 68726792233005) (lf 9371873825534146887724)) (node (node (lf 1319057) (lf 115458117042258) (lf 1319057) (lf 1319057)) (node (lf 5436465225) (lf 9002956971651933814852) (lf 5436465225) (lf 5436465225)) (lf 9372063017957162926262) (lf 9298122885732774887482)) (node (node (lf 16174686353) (lf 135249460641900) (lf 16174686353) (lf 16174686353)) (lf 135804653068487) (lf 3514795) (lf 17248125036)) (node (node (lf 1531963) (lf 882803393834811442) (lf 1531963) (lf 1531963)) (lf 14967038159) (lf 3211639) (lf 111061815795750))))) (node (node (node (node (node (lf 1237129) (lf 1098969579348983846) (lf 1237129) (lf 1237129)) (node (lf 138001528610971) (lf 111063829004356) (lf 138001528610971) (lf 138001528610971)) (lf 17114587295) (lf 3424633)) (node (node (lf 1252047977422454807) (lf 6051207670890045292552) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 14430101703) (lf 9076897052742051069988) (lf 14430101703) (lf 14430101703)) (lf 69826438094895) (lf 9372080991117006307372)) (node (node (lf 12080971941) (lf 137448349712492) (lf 12080971941) (lf 12080971941)) (node (lf 7583965257) (lf 1107993268392394820) (lf 7583965257) (lf 7583965257)) (lf 13872528070710125068344) (lf 9298239979323086733370)) (node (node (lf 168229171806259) (lf 1126034056791670900) (lf 168229171806259) (lf 168229171806259)) (lf 9076770979996205891734) (lf 3211543) (lf 141297311662102))) (node (node (node (lf 11342585993) (lf 141300398391364) (lf 11342585993) (lf 11342585993)) (node (lf 16980091061) (lf 137449289236588) (lf 16980091061) (lf 16980091061)) (lf 2105553) (lf 6198817661073102192664)) (node (node (lf 10330573028833030774792) (lf 111059802095624) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 13490495625) (lf 9076689888258703278118) (lf 13490495625) (lf 13490495625)) (lf 16175194289) (lf 9150548926545760272430)) (node (node (lf 11342766245) (lf 10335928428) (lf 11342766245) (lf 11342766245)) (node (lf 185823505596499) (lf 9224471024023693590598) (lf 185823505596499) (lf 185823505596499)) (lf 139105067032763) (lf 9298239990318203011150)) (node (node (lf 12685058227) (lf 7305658333195195957270) (lf 12685058227) (lf 12685058227)) (lf 14564270233) (lf 3309863) (lf 141303619895412))) (node (node (node (lf 10671497359) (lf 1157560357452955718) (lf 10671497359) (lf 10671497359)) (node (lf 96718788214909369626001440) (lf 9002812838871671652388) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1892519) (lf 7895963155152276619294)) (node (node (lf 1279072875734892573) (lf 10335912044) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 112713566560397) (lf 9002893911361545863218) (lf 112713566560397) (lf 112713566560397)) (lf 68727597867061) (lf 8855274924974350483510)) (node (node (lf 103365905588388) (lf 1098969578073915430) (lf 103365905588388) (lf 103365905588388)) (lf 14832804051) (lf 69827243663455) (lf 9372081028500401651824)) (node (node (lf 135802102669491) (lf 945866982489210902) (lf 135802102669491) (lf 135802102669491)) (lf 120410684874907) (lf 3211591) (lf 1157560354231730198))) (node (node (node (lf 7674638256168252850316) (lf 1157562557281550418) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9445588753034933305504) (lf 9224263839749136498724) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16846282987) (lf 9372080988917983051816)) (node (node (lf 122608365592731) (lf 891810592150044722) (lf 122608365592731) (lf 122608365592731)) (node (lf 122609439695047) (lf 9002902928456405270596) (lf 122609439695047) (lf 122609439695047)) (lf 69826975031351) (lf 9372026953419035902006)) (node (node (lf 7583703085) (lf 1107994369514717254) (lf 7583703085) (lf 7583703085)) (lf 65426780905495) (lf 1056881) (lf 1157560353292206088)) (node (node (lf 8120639529) (lf 891802896508174372) (lf 8120639529) (lf 8120639529)) (lf 14832803997) (lf 3408225) (lf 141300801503268)))) (node (node (node (node (lf 1368207) (lf 1157532868319674418) (lf 1368207) (lf 1368207)) (node (lf 1126004373065261210) (lf 1126007669317910596) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1827037) (lf 3219847)) (node (node (lf 118208171548823) (lf 111061010284552) (lf 118208171548823) (lf 118208171548823)) (node (lf 48933166964745) (lf 7305712385186817523750) (lf 48933166964745) (lf 48933166964745)) (lf 140203907735727) (lf 9371765740242601426990)) (node (node (lf 161631833489447) (lf 747680011045355542) (lf 161631833489447) (lf 161631833489447)) (node (lf 14027448521) (lf 9224471022924181962820) (lf 14027448521) (lf 14027448521)) (lf 16712114393) (lf 9372081006510169096264)) (node (node (lf 102266796671155) (lf 111061010399254) (lf 102266796671155) (lf 102266796671155)) (lf 5973385289) (lf 3424537) (lf 141298385403942))) (node (node (node (lf 13490266249) (lf 1098986072023400516) (lf 13490266249) (lf 13490266249)) (node (lf 12819325111) (lf 7231871364596804927524) (lf 12819325111) (lf 12819325111)) (lf 1990887) (lf 9371765728147973521432)) (node (node (lf 14563877001) (lf 10335928460) (lf 14563877001) (lf 14563877001)) (node (lf 129207314784459) (lf 945847188461338662) (lf 129207314784459) (lf 129207314784459)) (lf 16443662547) (lf 9371927869829187059758)) (node (node (lf 101716168319113) (lf 882795696448110628) (lf 101716168319113) (lf 101716168319113)) (node (lf 119861130461395) (lf 135253487173740) (lf 119861130461395) (lf 119861130461395)) (lf 9372081034554964132026) (lf 9372026969911710318676)) (node (node (lf 12416622757) (lf 7231925400095752077334) (lf 12416622757) (lf 12416622757)) (lf 1558297154291458130) (lf 3244331) (lf 1157516373765963798))) (node (node (node (lf 13892837519) (lf 13557309548) (lf 13892837519) (lf 13892837519)) (node (lf 1564833) (lf 909834887874773028) (lf 1564833) (lf 1564833)) (lf 16577781959) (lf 7896107270340352737310)) (node (node (lf 121506572230797) (lf 891802895568650276) (lf 121506572230797) (lf 121506572230797)) (node (lf 990906280989769924) (lf 111062620667954) (lf 990906280989769924) (lf 990906280989769924)) (lf 7852433461) (lf 7896125297933001785398)) (node (node (lf 3288719399) (lf 97866065215538) (lf 3288719399) (lf 3288719399)) (lf 134704738771141) (lf 140204578889919) (lf 141296640524296)) (node (node (lf 135801968418983) (lf 945838392368316438) (lf 135801968418983) (lf 135801968418983)) (lf 8191345281055680184474) (lf 3457353) (lf 141299190808626))) (node (node (node (lf 14295474329) (lf 141303619682412) (lf 14295474329) (lf 14295474329)) (node (lf 5704884293) (lf 1098989370759610404) (lf 5704884293) (lf 5704884293)) (lf 8389533805) (lf 9371765739143089799212)) (node (node (lf 270367) (lf 1098986070614114372) (lf 270367) (lf 270367)) (node (lf 122609439694991) (lf 111063828627524) (lf 122609439694991) (lf 122609439694991)) (lf 136905775538359) (lf 8855355991966666555450)) (node (node (lf 11879702697) (lf 135253487370358) (lf 11879702697) (lf 11879702697)) (lf 135804250415303) (lf 2105585) (lf 17248239756)) (node (node (lf 12416639129) (lf 1098968479367594020) (lf 12416639129) (lf 12416639129)) (lf 6376087583) (lf 3285391) (lf 1157560355171254308)))) (node (node (node (node (lf 1630375) (lf 1157555958064201778) (lf 1630375) (lf 1630375)) (node (lf 8389107757) (lf 115462278168658) (lf 8389107757) (lf 8389107757)) (lf 1826977) (lf 3506557)) (node (node (lf 12282224791) (lf 909817293809418248) (lf 12282224791) (lf 12282224791)) (node (lf 119310502125765) (lf 7305793449980110340134) (lf 119310502125765) (lf 119310502125765)) (lf 8855513644349823500462) (lf 8855274920576303972398)) (node (node (lf 12282306727) (lf 82472902426646) (lf 12282306727) (lf 12282306727)) (node (lf 16174948557) (lf 945864780647383110) (lf 16174948557) (lf 16174948557)) (lf 69827377979451) (lf 9372026965513663807564)) (node (node (lf 1482805) (lf 7305649325995941199894) (lf 1482805) (lf 1482805)) (lf 14564384981) (lf 3391773) (lf 141300532887622))) (node (node (node (lf 95118293082253) (lf 1157562556342026308) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819292319) (lf 747687705345048612) (lf 12819292319) (lf 12819292319)) (lf 892997) (lf 9371909843336049639448)) (node (node (lf 102265185861787) (lf 13557153932) (lf 102265185861787) (lf 102265185861787)) (node (lf 128656686547147) (lf 9003083055948826001446) (lf 128656686547147) (lf 128656686547147)) (lf 16577880243) (lf 9372062977818008420398)) (node (node (lf 483375) (lf 90169483821092) (lf 483375) (lf 483375)) (node (lf 1744981) (lf 1108000964973789266) (lf 1744981) (lf 1744981)) (lf 114852675792886373586534460) (lf 9372026971011221946454)) (node (node (lf 9002857885867424759972) (lf 909834886935248918) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 121510733373595) (lf 3309875) (lf 111061480161302))) (node (node (node (lf 44533509398537) (lf 141303620386932) (lf 44533509398537) (lf 44533509398537)) (node (lf 1548449) (lf 9002893903664964468772) (lf 1548449) (lf 1548449)) (lf 16711999657) (lf 9372080983420424912926)) (node (node (lf 1288081172622204950) (lf 1071946880663797796) (lf 1288081172622204950) (lf 1288081172622204950)) (node (lf 1695823) (lf 1098976173398786098) (lf 1695823) (lf 1695823)) (lf 1135043461982863540) (lf 9150512902146787754038)) (node (node (lf 855780697969049742) (lf 945863683417456708) (lf 855780697969049742) (lf 855780697969049742)) (lf 14832804037) (lf 140204310388927) (lf 1157516372826439688)) (node (node (lf 7010591510958326464662) (lf 1107967979624955926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8389369933) (lf 3195219) (lf 10805788780))) (node (node (node (lf 14228357272) (lf 1157560360137310318) (lf 14228357272) (lf 14228357272)) (node (lf 14228717765) (lf 9002956954059747770404) (lf 14228717765) (lf 14228717765)) (lf 62129722466349) (lf 8043699245025388494892)) (node (node (lf 1319071) (lf 115462278053970) (lf 1319071) (lf 1319071)) (node (lf 8781650092566125297862) (lf 1126010970671366212) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9372063017957968363702) (lf 9298086856935755857978)) (node (node (lf 16174686381) (lf 1126015365093998674) (lf 16174686381) (lf 16174686381)) (lf 135804116164807) (lf 3416479) (lf 13557309580)) (node (node (lf 12416524441) (lf 111061815738406) (lf 12416524441) (lf 12416524441)) (lf 14967070927) (lf 3457393) (lf 1157532867514368038)))) (node (node (node (node (lf 40133852274697) (lf 141300801765444) (lf 40133852274697) (lf 40133852274697)) (node (lf 12685107357) (lf 115459056566354) (lf 12685107357) (lf 12685107357)) (lf 1810593) (lf 9371765723749927010320)) (node (node (lf 963870386419859607) (lf 9002758780282980319240) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 14027399365) (lf 9224254833649393369126) (lf 14027399365) (lf 14027399365)) (lf 13577380161132323242032) (lf 9298077843139431333934)) (node (node (lf 22542605918217) (lf 97866870800434) (lf 22542605918217) (lf 22542605918217)) (node (lf 16174948497) (lf 1107994367904022598) (lf 16174948497) (lf 16174948497)) (lf 140204713140467) (lf 9371909873022863589454)) (node (node (lf 101716973740197) (lf 8781388851895389683734) (lf 101716973740197) (lf 101716973740197)) (lf 14564368585) (lf 3490079) (lf 10805690476))) (node (node (node (lf 94568470151309) (lf 1157555959406379078) (lf 94568470151309) (lf 94568470151309)) (node (lf 17114325151) (lf 7305712384087305895972) (lf 17114325151) (lf 17114325151)) (lf 565285) (lf 9371765730346996776988)) (node (node (lf 119859250970779) (lf 747680010911137814) (lf 119859250970779) (lf 119859250970779)) (node (lf 12249124504285802504260) (lf 909834888814297138) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 9224480056519836713138) (lf 9371864822732938641460)) (node (node (lf 7315234853) (lf 882796795959738406) (lf 7315234853) (lf 7315234853)) (node (lf 134704738771155) (lf 1099009158747635820) (lf 134704738771155) (lf 134704738771155)) (lf 1153060609204125884) (lf 9298239996915272777818)) (node (node (lf 65424633258007) (lf 9002893895968383074326) (lf 65424633258007) (lf 65424633258007)) (lf 138003676356811) (lf 3506487) (lf 1157555956185153558))) (node (node (node (lf 79724190736521) (lf 141301337915474) (lf 79724190736521) (lf 79724190736521)) (node (lf 2105529) (lf 7748524313849688014884) (lf 2105529) (lf 2105529)) (lf 136355549855912) (lf 7896026211044618059816)) (node (node (lf 105014032031895) (lf 882796795825520678) (lf 105014032031895) (lf 105014032031895)) (node (lf 114912858300615) (lf 909835989533900868) (lf 114912858300615) (lf 114912858300615)) (lf 2023543) (lf 8855401025763917086774)) (node (node (lf 8781505959783715618958) (lf 1107993270003089476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1761367) (lf 9445881518900173848766) (lf 141296371859464)) (node (node (lf 9076653869361651826838) (lf 9224470997635414523926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16980353243) (lf 3391829) (lf 141304022646906))) (node (node (node (lf 30238650343447) (lf 1157562559563251828) (lf 30238650343447) (lf 30238650343447)) (node (lf 179226167279687) (lf 1098968476817391652) (lf 179226167279687) (lf 179226167279687)) (lf 1957999) (lf 8855419034664868462636)) (node (node (lf 1351717) (lf 1098993767195508818) (lf 1351717) (lf 1351717)) (node (lf 7583965263) (lf 9076743947946906239044) (lf 7583965263) (lf 7583965263)) (lf 9372058511608756486326) (lf 9371909862027747311674)) (node (node (lf 1466419) (lf 137448483930220) (lf 1466419) (lf 1466419)) (lf 135804653068439) (lf 3383707) (lf 141303217225838)) (node (node (lf 8254873651) (lf 111062621044786) (lf 8254873651) (lf 8254873651)) (lf 17114587351) (lf 3252619) (lf 141300801519654))))) (node (node (node (node (node (lf 1368201) (lf 1157559255793827878) (lf 1368201) (lf 1368201)) (node (lf 138001260109979) (lf 945863684222763076) (lf 138001260109979) (lf 138001260109979)) (lf 778329) (lf 3449251)) (node (node (lf 1252047979033067543) (lf 7231799291609604079624) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1035945575865450695) (lf 9224471005331995918372) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1648386740367253550) (lf 6863008546213539004462)) (node (node (lf 12081004709) (lf 1099009160358297710) (lf 12081004709) (lf 12081004709)) (node (lf 5436416017) (lf 1126007667170312260) (lf 5436416017) (lf 5436416017)) (lf 16712130805) (lf 9298276008120105762874)) (node (node (lf 102816619602099) (lf 1126035156303298678) (lf 102816619602099) (lf 102816619602099)) (lf 9076798002144061472918) (lf 3277079) (lf 10805788814))) (node (node (node (lf 13490069641) (lf 1071964474259128388) (lf 13490069641) (lf 13490069641)) (node (lf 12684992669) (lf 1108019659087462516) (lf 12684992669) (lf 12684992669)) (lf 1712289) (lf 6715371531134182948888)) (node (node (lf 10268893321) (lf 945830695786921992) (lf 10268893321) (lf 10268893321)) (node (lf 7969930299079227113608) (lf 9224263840848648126502) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1153054011731607728) (lf 9298122879135705120814)) (node (node (lf 11342766217) (lf 134150754517108) (lf 11342766217) (lf 11342766217)) (node (lf 120410953392339) (lf 115462277791826) (lf 120410953392339) (lf 120410953392339)) (lf 9372081034555501134042) (lf 9372026966613175435342)) (node (node (lf 12148170917) (lf 747680008763654166) (lf 12148170917) (lf 12148170917)) (lf 16711884953) (lf 3326247) (lf 135250735906934))) (node (node (node (lf 11745239183) (lf 1157562556476244038) (lf 11745239183) (lf 11745239183)) (node (lf 1564861) (lf 9076599815166644076580) (lf 1564861) (lf 1564861)) (lf 16577847527) (lf 7896026205547059920926)) (node (node (lf 10537361549) (lf 747687707492532260) (lf 10537361549) (lf 10537361549)) (node (lf 121509793849485) (lf 9076680887656518287410) (lf 121509793849485) (lf 121509793849485)) (lf 8121131093) (lf 9297996782744185028662)) (node (node (lf 103365905588364) (lf 882803393029505074) (lf 103365905588364) (lf 103365905588364)) (lf 134704470319301) (lf 69827243663423) (lf 9372081032898448162936)) (node (node (lf 135802102669479) (lf 111060741619734) (lf 135802102669479) (lf 135802102669479)) (lf 138003407855771) (lf 3260743) (lf 90170759266340))) (node (node (node (lf 7674638256168252850312) (lf 130852689133676) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1613893) (lf 945866983428735012) (lf 1613893) (lf 1613893)) (lf 16040943819) (lf 7600842279266732589100)) (node (node (lf 8191210140627843104918) (lf 97865930997810) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 131405532717255) (lf 9076689904751377694788) (lf 131405532717255) (lf 131405532717255)) (lf 1684412239320891446) (lf 9298276005921082507318)) (node (node (lf 7583703081) (lf 115462278070354) (lf 7583703081) (lf 7583703081)) (lf 119311441748167) (lf 2105599) (lf 10805690508)) (node (node (lf 8120639513) (lf 111061681520676) (lf 8120639513) (lf 8120639513)) (lf 16980353229) (lf 3440993) (lf 141298250907684)))) (node (node (node (node (lf 1630351) (lf 111062621102130) (lf 1630351) (lf 1630351)) (node (lf 1126003273486450842) (lf 111063963222086) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1827033) (lf 3244411)) (node (node (lf 12282175639) (lf 1098962980601495560) (lf 12282175639) (lf 12282175639)) (node (lf 12101460473106039095304) (lf 801732000385220646) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 131407143362735) (lf 7527109347266800336942)) (node (node (lf 161631833538599) (lf 882787999866716182) (lf 161631833538599) (lf 161631833538599)) (node (lf 16174948559) (lf 9224480030123436720196) (lf 16174948559) (lf 16174948559)) (lf 9445854497302812229816) (lf 9371900864724097204300)) (node (node (lf 133053122248883) (lf 1098962981541019670) (lf 133053122248883) (lf 133053122248883)) (lf 8120901717) (lf 3473689) (lf 141299190710322))) (node (node (node (lf 110512261177481) (lf 1157559257807093828) (lf 110512261177481) (lf 110512261177481)) (node (lf 12819325103) (lf 7305658340891777351716) (lf 12819325103) (lf 12819325103)) (lf 1990891) (lf 7896107267041817853976)) (node (node (lf 7969822190145161576584) (lf 90169484083236) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 129207314800843) (lf 9002956955159259398182) (lf 129207314800843) (lf 129207314800843)) (lf 16443662515) (lf 9150666020136072118318)) (node (node (lf 12416524453) (lf 891802895702868004) (lf 12416524453) (lf 12416524453)) (node (lf 133055269994707) (lf 1108019662308687988) (lf 133055269994707) (lf 133055269994707)) (lf 9298289549712696230074) (lf 9298140915524447191126)) (node (node (lf 16443187381) (lf 801723204292198422) (lf 16443187381) (lf 16443187381)) (lf 121510733439179) (lf 3195187) (lf 1157522970835828758))) (node (node (node (lf 13892968591) (lf 17248632940) (lf 13892968591) (lf 13892968591)) (node (lf 2105535) (lf 7748515306650433257508) (lf 2105535) (lf 2105535)) (lf 16577781927) (lf 8855401012569777553438)) (node (node (lf 12684861581) (lf 111061681405988) (lf 12684861581) (lf 12684861581)) (node (lf 8117504253868195217548) (lf 1098989371699134514) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 136905641320629) (lf 9371864823832450269238)) (node (node (lf 4228243495) (lf 1098976175143682098) (lf 4228243495) (lf 4228243495)) (lf 14564368581) (lf 140204578824415) (lf 141296774742024)) (node (node (lf 135802505322663) (lf 9002956946363166375958) (lf 135802505322663) (lf 135802505322663)) (lf 9224371956933029675162) (lf 3490121) (lf 107762945310788))) (node (node (node (lf 14295670937) (lf 141303753916524) (lf 14295670937) (lf 14295670937)) (node (lf 117111747322053) (lf 1107996570014367780) (lf 117111747322053) (lf 117111747322053)) (lf 7584194637) (lf 8043618180232095678508)) (node (node (lf 270365) (lf 108861047275590) (lf 270365) (lf 270365)) (node (lf 131405532717199) (lf 1071967775142821956) (lf 131405532717199) (lf 131405532717199)) (lf 140204444672215) (lf 9298077849736501100602)) (node (node (lf 16174686383) (lf 115458251259986) (lf 16174686383) (lf 16174686383)) (lf 122609976631495) (lf 3219847) (lf 91270270779430)) (node (node (lf 12416622761) (lf 1125990077131866148) (lf 12416622761) (lf 12416622761)) (lf 6376054815) (lf 3375473) (lf 1125990077601628196)))) (node (node (node (node (lf 891803995751956616) (lf 1157559256599134258) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 8389107741) (lf 13557252204) (lf 8389107741) (lf 8389107741)) (lf 1810649) (lf 3383707)) (node (node (lf 14429708439) (lf 9002749773083725561864) (lf 14429708439) (lf 14429708439)) (node (lf 13490512069) (lf 909834888008990758) (lf 13490512069) (lf 13490512069)) (lf 9372026984762365821102) (lf 9150422825756193669166)) (node (node (lf 12282355879) (lf 1098960781980893206) (lf 12282355879) (lf 12282355879)) (node (lf 14027432081) (lf 9002956972751445442630) (lf 14027432081) (lf 14027432081)) (lf 68727731871803) (lf 9372062994310682837068)) (node (node (lf 64324987412517) (lf 909817294748942358) (lf 64324987412517) (lf 64324987412517)) (lf 14564384969) (lf 3440925) (lf 13557309582))) (node (node (node (lf 112710479126669) (lf 111063963279430) (lf 112710479126669) (lf 112710479126669)) (node (lf 17114325175) (lf 9002758795676143108132) (lf 17114325175) (lf 17114325175)) (lf 892965) (lf 9372026936926361485336)) (node (node (lf 119857371906203) (lf 9530605676) (lf 119857371906203) (lf 119857371906203)) (node (lf 128657491853515) (lf 9076897053841562697766) (lf 128657491853515) (lf 128657491853515)) (lf 16846315731) (lf 9372080992216517935150)) (node (node (lf 163831125229612) (lf 1098968478562287652) (lf 163831125229612) (lf 163831125229612)) (node (lf 12544308438262711230546) (lf 1126015363751706706) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 139105067245757) (lf 9298276023513268551766)) (node (node (lf 1499191) (lf 7748515298953851863062) (lf 1499191) (lf 1499191)) (lf 138003542139035) (lf 3326259) (lf 141300801388566))) (node (node (node (lf 1225023082331373585) (lf 135253487526006) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 2105533) (lf 9076680879959936892964) (lf 2105533) (lf 2105533)) (lf 15503794345) (lf 7600842277067709333544)) (node (node (lf 1288081174635479071) (lf 1098968478428069924) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 61028331806791) (lf 1107983372787744818) (lf 61028331806791) (lf 61028331806791)) (lf 1117027414004367540) (lf 9371873831031705026614)) (node (node (lf 1071961176731410598) (lf 107761669865540) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 16443482325) (lf 140204310257855) (lf 1157533965012746248)) (node (node (lf 9076653869361651925158) (lf 1125982378402873366) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8389369885) (lf 3277139) (lf 17248239724))) (node (node (node (lf 14228553880) (lf 1157562559160598638) (lf 14228553880) (lf 14228553880)) (node (lf 14228750533) (lf 9076743930354720194596) (lf 14228750533) (lf 14228750533)) (lf 8389501005) (lf 9371864818334892130348)) (node (node (lf 1319069) (lf 13557137516) (lf 1319069) (lf 1319069)) (node (lf 8191291231262545068174) (lf 945863681135755332) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9372063017957968232630) (lf 9371873833230728282170)) (node (node (lf 11879653521) (lf 130851414065260) (lf 11879653521) (lf 11879653521)) (lf 118211661586583) (lf 3449251) (lf 115459526590546)) (node (node (lf 16711622825) (lf 91269800755238) (lf 16711622825) (lf 16711622825)) (lf 17114587355) (lf 3482023) (lf 891803996489564198)))) (node (node (node (node (lf 40134926016521) (lf 945863684692525124) (lf 40134926016521) (lf 40134926016521)) (node (lf 16980091067) (lf 1098993768135032914) (lf 16980091067) (lf 16980091067)) (lf 1777873) (lf 9371864802941729341456)) (node (node (lf 1253401) (lf 801715507710803976) (lf 1253401) (lf 1253401)) (node (lf 114912455598217) (lf 891803992932794406) (lf 114912455598217) (lf 114912455598217)) (lf 13577380161132323012656) (lf 9150512897748741242926)) (node (node (lf 10920724719606218129416) (lf 107762475450436) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1728595) (lf 1126008766681940038) (lf 1728595) (lf 1728595)) (lf 140204713140459) (lf 9298140911126400680014)) (node (node (lf 12416622771) (lf 9002749780780306956310) (lf 12416622771) (lf 12416622771)) (lf 16711885013) (lf 3211559) (lf 17248141420))) (node (node (node (lf 112160656195725) (lf 1098987171535028294) (lf 112160656195725) (lf 112160656195725)) (node (lf 9371806279240076607646) (lf 909824992269975588) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1958119) (lf 9371864809538799108124)) (node (node (lf 1286173) (lf 1098960781846675478) (lf 1286173) (lf 1286173)) (node (lf 114912724082885) (lf 7748515314347014651954) (lf 114912724082885) (lf 114912724082885)) (lf 2007157) (lf 9372026952319524274228)) (node (node (lf 97318390243469) (lf 891803995214495782) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564368595) (lf 1108019656671527020) (lf 14564368595) (lf 14564368595)) (lf 2089087) (lf 9372026973210245202010)) (node (node (lf 65424633159703) (lf 9076680872263355498518) (lf 65424633159703) (lf 65424633159703)) (lf 122610245001371) (lf 3350935) (lf 1098966829831716886))) (node (node (node (lf 97316511015053) (lf 1157555960211685458) (lf 97316511015053) (lf 97316511015053)) (node (lf 1450145) (lf 891802893421166628) (lf 1450145) (lf 1450145)) (lf 131956832010408) (lf 9371765736944066543656)) (node (node (lf 122606218076311) (lf 891803995080278054) (lf 122606218076311) (lf 122606218076311)) (node (lf 114912858300559) (lf 7748524331441874059332) (lf 114912858300559) (lf 114912858300559)) (lf 69827109511255) (lf 9298122883533751631926)) (node (node (lf 1071961176664227982) (lf 1126007668512604228) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 65426781003847) (lf 2105473) (lf 1098966828892192776)) (node (node (lf 9076653868811560468630) (lf 747687708432056356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14832853149) (lf 3424597) (lf 1157516374705487908))) (node (node (node (lf 47830836387863) (lf 1157562559697469558) (lf 47830836387863) (lf 47830836387863)) (node (lf 179226167328839) (lf 1107975676206350372) (lf 179226167328839) (lf 179226167328839)) (lf 69826572574799) (lf 9298140892434703007788)) (node (node (lf 99517413531813) (lf 130851279847532) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436465169) (lf 9224317900536851087428) (lf 5436465169) (lf 5436465169)) (lf 2039929) (lf 8855419042361449857082)) (node (node (lf 32439284441139) (lf 1099009160492515438) (lf 32439284441139) (lf 32439284441139)) (lf 9076798002144061571270) (lf 3408145) (lf 134151224262772)) (node (node (lf 103916399648923) (lf 97866870521906) (lf 103916399648923) (lf 103916399648923)) (lf 14967038111) (lf 3277175) (lf 1157540564095877158))))) (node (node (node (node (node (lf 1630345) (lf 1157560355305472038) (lf 1630345) (lf 1630345)) (node (lf 855787295844221082) (lf 107762475171908) (lf 855787295844221082) (lf 855787295844221082)) (lf 761937) (lf 3473785)) (node (node (lf 10671562903) (lf 675614718144200712) (lf 10671562903) (lf 10671562903)) (node (lf 1646665) (lf 9224480012531250675748) (lf 1646665) (lf 1646665)) (lf 140203907735787) (lf 7896026214343152943150)) (node (node (lf 1368103) (lf 84672462831638) (lf 1368103) (lf 1368103)) (node (lf 7583965201) (lf 9003083072441500418116) (lf 7583965201) (lf 7583965201)) (lf 16712130777) (lf 9372062984415078187066)) (node (node (lf 133602945179827) (lf 738675011350724630) (lf 133602945179827) (lf 133602945179827)) (lf 9076798001593970114710) (lf 3326231) (lf 17248239758))) (node (node (node (lf 11342651529) (lf 1157555959272161348) (lf 11342651529) (lf 11342651529)) (node (lf 16980091053) (lf 1126034057596977268) (lf 16980091053) (lf 16980091053)) (lf 9445732885817342951584) (lf 7895963151853741735960)) (node (node (lf 12416393367) (lf 9224470989938833129480) (lf 12416393367) (lf 12416393367)) (node (lf 120410416455883) (lf 111061815361574) (lf 120410416455883) (lf 120410416455883)) (lf 16577896691) (lf 9371909855430677545006)) (node (node (lf 97318121808009) (lf 135250266144886) (lf 97318121808009) (lf 97318121808009)) (node (lf 133605361361107) (lf 1098993771356258386) (lf 133605361361107) (lf 133605361361107)) (lf 9372081034555501134010) (lf 9372062995410194464846)) (node (node (lf 134702322573477) (lf 8781397859094644441110) (lf 134702322573477) (lf 134702322573477)) (lf 1794139) (lf 3424553) (lf 141303754113142))) (node (node (node (lf 13892722831) (lf 115462278226002) (lf 13892722831) (lf 13892722831)) (node (lf 1564857) (lf 9224173767756588924964) (lf 1564857) (lf 1564857)) (lf 16040911047) (lf 9371765731446508404766)) (node (node (lf 12684861595) (lf 801730903021076516) (lf 12684861595) (lf 12684861595)) (node (lf 114912724033677) (lf 9224254840246463135794) (lf 114912724033677) (lf 114912724033677)) (lf 66528305913909) (lf 7896107283534492270646)) (node (node (lf 846773498580074636) (lf 111062620946482) (lf 846773498580074636) (lf 846773498580074636)) (lf 14295916741) (lf 140204578889967) (lf 17247862817)) (node (node (lf 105015642841255) (lf 1098989369820086294) (lf 105015642841255) (lf 105015642841255)) (lf 138003407790235) (lf 3293511) (lf 141298251284516))) (node (node (node (lf 7674638256168252833928) (lf 141303216980076) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 46734412161093) (lf 111061681143844) (lf 46734412161093) (lf 46734412161093)) (lf 16846250187) (lf 8855220876281263800364)) (node (node (lf 8191210140627843104910) (lf 1098976175009464370) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 113813078204559) (lf 9224263857341322543172) (lf 113813078204559) (lf 113813078204559)) (lf 1684415537855774774) (lf 9372062982216054931510)) (node (node (lf 7583703057) (lf 13557153900) (lf 7583703057) (lf 7583703057)) (lf 135804250415315) (lf 2105597) (lf 88520753512470)) (node (node (lf 12416639157) (lf 945846092036718628) (lf 12416639157) (lf 12416639157)) (lf 14832738461) (lf 3514795) (lf 1157555957124677668)))) (node (node (node (node (lf 1368215) (lf 141300801617970) (lf 1368215) (lf 1368215)) (node (lf 1126004372998078618) (lf 1098987171065266246) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1827025) (lf 3391869)) (node (node (lf 14429659287) (lf 6125057697579801018376) (lf 14429659287) (lf 14429659287)) (node (lf 12101460473106039078920) (lf 8781451911086266007590) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 9372026984762366017742) (lf 7600896323561772761134)) (node (node (lf 100617059377319) (lf 891795199121473558) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027448465) (lf 111063962845254) (lf 14027448465) (lf 14027448465)) (lf 2056315) (lf 8855419052257054507084)) (node (node (lf 133053390684339) (lf 6567779563046216957974) (lf 133053390684339) (lf 133053390684339)) (lf 8120901705) (lf 3490073) (lf 107762945212484))) (node (node (node (lf 110512261243017) (lf 1107993271278157892) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819325087) (lf 909818395200110628) (lf 12819325087) (lf 12819325087)) (lf 16242262246) (lf 9371864807339775852568)) (node (node (lf 102815008792731) (lf 107761670127684) (lf 102815008792731) (lf 102815008792731)) (node (lf 1053962173398221003) (lf 1098969576329019430) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 16846348531) (lf 9298239972726016966702)) (node (node (lf 11342749833) (lf 111061681422372) (lf 11342749833) (lf 11342749833)) (node (lf 133055538430163) (lf 1071972167417954386) (lf 133055538430163) (lf 133055538430163)) (lf 9372076526007534436538) (lf 9371927891819419615318)) (node (node (lf 12685058213) (lf 9002812831175090257942) (lf 12685058213) (lf 12685058213)) (lf 121510733439131) (lf 3227955) (lf 882794047717539862))) (node (node (node (lf 113811198828687) (lf 141303217733742) (lf 113811198828687) (lf 113811198828687)) (node (lf 1548473) (lf 882795694166409252) (lf 1548473) (lf 1548473)) (lf 15503777959) (lf 9371909846634584522782)) (node (node (lf 8117414157133615939724) (lf 945846091097194532) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 990906280989769868) (lf 945853785531105330) (lf 990906280989769868) (lf 990906280989769868)) (lf 136905641074869) (lf 7896134305132256542774)) (node (node (lf 7449468967) (lf 891820487888912452) (lf 7449468967) (lf 7449468967)) (lf 16443449557) (lf 140204578824383) (lf 725162012505718792)) (node (node (lf 135802505322647) (lf 1071939182069121046) (lf 135802505322647) (lf 135802505322647)) (lf 6241869909) (lf 3391821) (lf 13557309594))) (node (node (node (lf 14295670941) (lf 141304022384748) (lf 14295670941) (lf 14295670941)) (node (lf 116561924391109) (lf 1126010968523882532) (lf 116561924391109) (lf 116561924391109)) (lf 68727060930637) (lf 8855274919476792344620)) (node (node (lf 270361) (lf 1098987170125742150) (lf 270361) (lf 270361)) (node (lf 131406606491847) (lf 1098989372907094084) (lf 131406606491847) (lf 131406606491847)) (lf 135805189939383) (lf 8043708259921224646714)) (node (node (lf 11879686313) (lf 1071972169565454418) (lf 11879686313) (lf 11879686313)) (lf 135804653068499) (lf 3285391) (lf 107762945196100)) (node (node (lf 12416622745) (lf 882796796765044774) (lf 12416622745) (lf 12416622745)) (lf 6375989279) (lf 3408241) (lf 1157562554194542628)))) (node (node (node (node (lf 1122313) (lf 1157560356110778418) (lf 1122313) (lf 1122313)) (node (lf 12685107381) (lf 134153975840884) (lf 12685107381) (lf 12685107381)) (lf 1810641) (lf 7895891089861657165840)) (node (node (lf 118209782210711) (lf 9076536749378697986056) (lf 118209782210711) (lf 118209782210711)) (node (lf 14564270279) (lf 882796793678037030) (lf 14564270279) (lf 14564270279)) (lf 9372026984762097385646) (lf 9297996778346138517550)) (node (node (lf 1035927981531660455) (lf 90170289405988) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 16174948553) (lf 1071965570348187718) (lf 16174948553) (lf 16174948553)) (lf 69827243499579) (lf 9372081008709192351820)) (node (node (lf 11363716799950966136882) (lf 7748371183765775745046) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 16711885015) (lf 3490077) (lf 17248632974))) (node (node (node (lf 112711552868493) (lf 141300801781830) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226783) (lf 9224119724561060380708) (lf 12819226783) (lf 12819226783)) (lf 958533) (lf 9372062965723380514840)) (node (node (lf 981886983952629915) (lf 134149949194356) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 128657491869899) (lf 9224471006431507546150) (lf 128657491869899) (lf 128657491869899)) (lf 16846315699) (lf 9371765743541136310324)) (node (node (lf 1417261) (lf 1107975677817045028) (lf 1417261) (lf 1417261)) (node (lf 12544308438262711230532) (lf 9003083080138081812562) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 1153060609606975676) (lf 9372062999808240975958)) (node (node (lf 30239992635415) (lf 882787997585014806) (lf 30239992635415) (lf 30239992635415)) (lf 122610245066955) (lf 3391797) (lf 88520753250326))) (node (node (node (lf 10035389090458612408328) (lf 141303754604662) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 1515697) (lf 9224254832549881741348) (lf 1515697) (lf 1515697)) (lf 16711753897) (lf 8855220874082240544808)) (node (node (lf 10551960982613844549654) (lf 1107975677682827300) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 61029271330887) (lf 9076897060438632464434) (lf 61029271330887) (lf 61029271330887)) (lf 1135041812513849524) (lf 9371900852629469298742)) (node (node (lf 1071953480082833550) (lf 1071964472984059972) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 16443416773) (lf 9445881521099733975230) (lf 111061480046600)) (node (node (lf 9076653869361651925142) (lf 9003083047152732979222) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14832853205) (lf 3293523) (lf 134151224377460))) (node (node (node (lf 14228553884) (lf 1108019659557224564) (lf 14228553884) (lf 14228553884)) (node (lf 1630279) (lf 9224317882944665042980) (lf 1630279) (lf 1630279)) (lf 8389500973) (lf 8855364991469339918380)) (node (node (lf 1319065) (lf 134153975726196) (lf 1319065) (lf 1319065)) (node (lf 8781650092566125265038) (lf 8781596042767016542276) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9150697582724241866934) (lf 8043744288718243676218)) (node (node (lf 16174686377) (lf 134149948997740) (lf 16174686377) (lf 16174686377)) (lf 135804116164759) (lf 3482023) (lf 141301338177618)) (node (node (lf 16711622809) (lf 1098969578879221798) (lf 16711622809) (lf 16711622809)) (lf 14967070879) (lf 3506545) (lf 1157533967026012198)))) (node (node (node (node (lf 40134926082057) (lf 107759387836449) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685058221) (lf 134150754304108) (lf 12685058221) (lf 12685058221)) (lf 2105561) (lf 9372026932528314974224)) (node (node (lf 10330573028833030774806) (lf 909834885995724808) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 14564270277) (lf 8781541983078813581350) (lf 14564270277) (lf 14564270277)) (lf 13577380161132188794928) (lf 9298086850338686091310)) (node (node (lf 97318121824421) (lf 108861987078214) (lf 97318121824421) (lf 97318121824421)) (node (lf 185823237144659) (lf 9003083073541012045894) (lf 185823237144659) (lf 185823237144659)) (lf 139105067163867) (lf 9371927887421373104206)) (node (node (lf 134702591025331) (lf 9224110709665224228886) (lf 134702591025331) (lf 134702591025331)) (lf 14564368537) (lf 3227943) (lf 141303217242222))) (node (node (node (lf 112161730035853) (lf 1157559257941311558) (lf 112161730035853) (lf 112161730035853)) (node (lf 516153) (lf 7748434241857140441124) (lf 516153) (lf 516153)) (lf 2023655) (lf 9372026939125384740892)) (node (node (lf 1279072875734892573) (lf 90170289389604) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 114912724082829) (lf 882803390747803698) (lf 114912724082829) (lf 114912724082829)) (lf 8389599349) (lf 7600896327959819272246)) (node (node (lf 103915460010125) (lf 111061815640102) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510330785989) (lf 1126034055449444460) (lf 121510330785989) (lf 121510330785989)) (lf 69827243729007) (lf 9298276037806919712880)) (node (node (lf 93696104730989123407757334) (lf 891795196839772182) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 138003676356763) (lf 3408193) (lf 1157559254720086038))) (node (node (node (lf 114908697059469) (lf 1157559258746617938) (lf 114908697059469) (lf 114908697059469)) (node (lf 2105521) (lf 8781541981979301953572) (lf 2105521) (lf 2105521)) (lf 136354878521512) (lf 9371864816135868874792)) (node (node (lf 105014032031887) (lf 91268861231142) (lf 105014032031887) (lf 105014032031887)) (node (lf 131405666967751) (lf 891820485607211076) (lf 131405666967751) (lf 131405666967751)) (lf 69827109511223) (lf 9371909859828724056118)) (node (node (lf 3288719377) (lf 108861181493318) (lf 3288719377) (lf 3288719377)) (lf 47834326425623) (lf 1056895) (lf 1157559253780561928)) (node (node (lf 8120639543) (lf 801730903960600612) (lf 8120639543) (lf 8120639543)) (lf 14832804045) (lf 3359067) (lf 1157522971775352868))) (node (node (node (lf 47832447000599) (lf 76974941634568) (lf 47832447000599) (lf 47832447000599)) (node (lf 13893181639) (lf 1125990074984267812) (lf 13893181639) (lf 13893181639)) (lf 69826572574767) (lf 9371927868729675431980)) (node (node (lf 98967590600869) (lf 134149814780012) (lf 98967590600869) (lf 98967590600869)) (node (lf 7583965261) (lf 1071964470836559940) (lf 7583965261) (lf 7583965261)) (lf 113643749955258445950812216) (lf 9298140900131284402234)) (node (node (lf 168228903354419) (lf 1108016359747272814) (lf 168228903354419) (lf 168228903354419)) (lf 8191327264458147414166) (lf 3440913) (lf 141303619879028)) (node (node (lf 138001394393243) (lf 1098976175948988466) (lf 138001394393243) (lf 138001394393243)) (lf 17114587343) (lf 3342711) (lf 141298385125414))))))
set_option maxRecDepth 524288 in
private def p20347 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c42b486e70aba13041c685a78a06169c30045f18aca159c374849b0ad21b9c2ae826504da1b5c260838d07a2047628186010ae6176c19b40c18ace159437483d500b70854060402d8aca15ac37185670dd2108c20c805b08e211bc33586cd093600b45fe82d1006e00e430d863b01e2059c1ea8215023a15f42d3c5730b26030a24dc5650ad61b8c2b386e908e219ac2b486e7083e096c0f181e503c2126c32e862b0d6e0a665f3800f174d00b62b285690dce1b5c1c685670dd213042b586e300b611bc36684710cd6157412f82550a06180c2ba857f005a2fd43af861b02ce1364268811d08562fcc0a3402d8aca15a437386d7071a159c37484c10aba140c30185750afe15ac371805b08de1b34238866b08461064016811d05460b4208ec0370c3603c45fd405b8aca15a4373856b0dc6159c374855d0eb60a64151802d00b617c42ba86030936047436b84c102cb0e34281411d8aca15a4373875b09360a64151856b0dc600b402d85f10aea169c4118165072218ac017865d0876047224dc1e303ca1974017862a82cb1d6c14c82a30aca15ac371802d00b617c42ba86030b161d1c2b486e70ace1ba42ae85030a02130c5ff86b701422fda02dc5650ad61b8c2ae84230832104424f849b05fe0bec183847b0d9a1b5430d82d100b60bda016c16502ce1974016861a97ff01e426d8565083e104414c8839070a0d8c36f4bfd8aca15ac37185670dd209b4366846f05461d6a5fdc30700b12fe610a83d50a0614cc30086110c1d2fde036862a97eb108c130825f17e92dd65ba845a97eb00dc0334bcd89820e341e88503066b0cd45e6860096cf12ac5b34bf381fa116a24bc87b03f6205224ac497085212525c9c4b517252fc625b820503212fbe433814f0ffd2d5e2568b5697db07ec5be4beb840a02ca5c9c5670aca14941e2856e8b4b16945c9827a97d3097c126800f0012054a5f3c16f01fa04c25efc31117bd178e2f180c289f310442b284f881cf093420880e6979f10245e7833697cb16dc0cc4be3895210ba5f0c16902892f7e13682a497b70c2c1f98bdf17b6109c153839b04e92f7e1eb83d904e92f6e1858bdb084d2e9627a8ba509e612c4140837e97bb129c2794bdb85260bd227cc2f505ee119424844f589ea10ac27c4bd983a6076c5ebc4b3031d2f560fd81828bc710242c986110bc52f4e088815297a303d41f38039019d2f3e2f18bcd8c22176a2c1c60b0b052f2e00982a497930d5c0d947ef82de087c0a0c0fd02811fb63f687ef04c52f1e07b8ba7083e098a5e2c0c30332165430285b8978712bc2174bc181fa087c0d94bbf848a09240a14bbd83e6040a5ddca9108622a325dcc443085d2ede565843115992ed60d5812102052eb60388bad00ed2a165428bb3886229fa5d8c1f317592ebe535843114cd2eb61cf8ba6975706940384ba981ee0e8c0564ba781ee02b25d2c44d089600525d1c57102112e863ea83228ac308542b04b9f888a10ba2dfc463085d15862b083d50486030c2df86110b252e761a3832e973712c4198460d8bf618325ccc295050918560d281a911a917b6259842e8ba317b430a85d096f306c408245858bd61612391c56b0ace1594394847f0e4517862588b788b8f17842e345718b4a0c8c2b885d8972f15c42d24b958b4a09f45c9c5710b9115b62b6810c972315ac2b4845908b60a1c08c827902122e3e2e385e10b452e3621e845897170c8c3ea827c971310f42174b5588c6202e2b58565087a123a3eac5c30c16174a2b7c5670aca1f542b7852b0a4a12dc5aa47c78372060a2b7c7c70ade1f5421784a9096e202a5bfc4b7085d1f7e16182748f8f159c21587df0ad21f1a3efc56f0fbe202e40a843110211f7e2b3842b0ade15a426884d306ae06c4405843b0fbd15be3ea85670aca15bc2158b7f0a4d1b46241847f0da12e1e0dc835d16f92e1626184c1170706045bd83208baf17842eb4b7f82f62d5612a824d040d17562f585d48adf2d545bf84a9095e15bc5a245b1852a11622b7cb830ade21ac083817b049a096c0ea88790ad615a42b3841f082210cc4168459052a0df441f835d0db611ac36e456f9706041c0bd824d04b607541d3856b0ad216c42b785a108b61b9608c810a8b6315a42b385b10baa05fc3728320970706e443c8b81886221b25bfc17b0faa159c2b28255049a081c2934b7d8646060c5bdc5d70bc216ca5aac4b507822d525bcc5690aca096c12684f109e60ddc0e946e5898e13243724b77821615b62ce856d0b5a060a5bac56b0ad2108c20f844116e70a942304b71836e1f0a5b7c4350fd12db621c886a96d7064c0c04b69868e01da5b3c5690ace0d242684b658bd616c25b1c02500c92d861a3827496bf138c3594b5d89c21c9a5abc5690ace069c26947d58ace159421684670faa2d5c2944b5b8866209a5acc43110e12d5e20c8411079610b45aac84d0ad2159c218885309a20d1440dc43310351f562168255049a1f541034b53886221e25a8cb4910e12d3e0d484d2969b04ec3f347e1885215ac2b4825f04b610cc21a87e108b2116c15181308fab15a42b387c78faa10c43ec84d3034e10d43e34b4b8c16170a2d5c5fb0b550dd6216837506612d262188866968f11cc23c873a968b217c218885a8b5316a45a1c60b0b391ff642e814f0ff92d0618181650939) (ReplayFast.packedGroup 6 0x15ac3a1825f04aa051c34184730ef1183e15d80410c2201c43158027004200f430745b78ad615942db460f8ad615a42b3856504be09542698103095a183a315c56b0ad2159c211841f04be096c12a824d178e058e00882a502c5186e12f825b04aa0934002800f178d184615d81b10352184430d80130afa15ac2b4841f08462dca30dc56b0ad2097c12d813116e9184615d80410ad6159412f82550c22186c24d860e8c3b205c5b888068c3715ac2b484608c2301042b5856504be0954012803d0c1f169c0a385b788de11e4340449b8846107c12f825b051e00f4183802b179604c2183c56b0ad2159c24d845900de0c1a2bec56b0ad2108c20f825f04b604c4152844308b10aee1ab8274851f108c130825f04b6008c1478130832f130c10881970a0616dc3088600808315ac2b287130ace1c5c23580410fca0aec13a857c857701043f2857d057601042b485650e2a159c38b860f0d76130c1ab886a8c1f096c12a8bc88bdf0a8c13841258ad615a4221812508b50aee15d85ef0be3002c3ce45ef8eb601043f2856504be096c2f742bb8ad2159c00b82bb10d612b45a745ef82621ffc08d865e8b4f204412d824d000a000c3ff81d30f7206dc016457d8876208a020c5650082169a183c42b09a5010602085650ad21c542b38717060e130c26086bb0e1a03f4037803e860f010407d85690aca1c542b38717060e18742be863d007e0f5410a80fd0d7607840768bc48afb01042b285670e2e15ac38980330cea11c45bc886a860f15942b387170ad61c4c18380fd0cea11c40d8886a860f15ac2b28713060e059c07880fb0ad21c542b387170d7608440f0857c8b97157430085028afb06642db85730afa0152020c5690aca1c542b387170ad61c4c2e586bb0bde17c407e80410cea18f4238886b00de130438645f18aca169e2b487150ace1c5c25f856b0ad2116c2b285ef0b961aec2d381a5102917be2b285cb03621aea020c5650b961aec2b387170ad61c4c211826104be03f4097867500ce01022edc56b0ad2110c091845a8b9715a42b287150ace1c5c2b5825b049a064c26185cb10d62d5c26988110856129c22d886d024615de2bb87fe8b9715942b387170ad611ac38945a782f6096c1268443087e201443c857783aa127e0dc802c857715a42b287150ace1c5c26184c10d761c34037806d0c7a18bc07683d5042a030c1c881e501460a662c986110b110a3e0058064808302f409b847100821de2133c43f08861d8c3a981bd00121d420b1c2bb09a5030621f84f2805b15942b586e3005a1b2418185690dce159c374828f0cd611c42ae8163093e17bc2b985930bb621ac26186b7053218ac077826700de030431d428f8aca15a4373802d0ace1ba412f8255051e130c35b81430ad615a407e8460851f15942b486e7053218ac0f285db0ad61b8c01686c9071e0c0c2b386e90aba108c20c886b0a0611bc30386cd0aee172c2f8828f0b4e099416845f18aca0a64315802d0d92005c00d8bf50c350a6613385650ad21b9c01686c9071e159c374855d04be095430785f100da01ac35b863b0422078428182990c02051c2b980fb17c917c613385650ad21b9c2b385f10dd1183e2ed82670aca15ac37185690dce159c374866b08e221ac2f8c4c300da1ada2edc2670aca15ac3718569005a1b2418185670dd2157425e84590856134c2ed866b02c611c4109849f0bde15cc307853307aa01bc31d45db8ad2159c2b5802d08b210ac269844308c212f4133856504be096c12a8be701fa005c0a38bf70b4f15942b586e30ad21b9c01686c9071e0c0c2ae81e50a06180c2ba829901de15fc31d80330c36059c02c42998aca15ac37185690dce00b4364838f0ace1ba42ae8bf90b4e11bc30d80370d99099e01682730ace159437485690dce1b5c260856b0dc600b43648423083e106412d82670d9a0b4424d886b08e219ac01b80390c3618ec3a381e303ca078432e862b0d6e009c14c449b8ad615a42b382ff89a20aee215845884cf11bc1338822805b15942b586e309361b3417f85670dd211bc1e9855d0bb60994016861b02ce127c2f785730b9e0aea016c5650ad61b8c2b386e909361b34237802d002e108c130825f00ca0114023868b0daa125424088668bb700b400b841f08460a942b2856b0dc6159c374849b0d9a11bc01680170822098412f825b04aa09340068011050203a45e387b90dbe191c03e862a893700b400b856b0ad2126c2ed826d16e9176e2b2856b0dc615a4373849b0cba078c01680170ace1ba42ae8423083e096c36b84c1071a0f4428186010ae6176c2f884710cd62fd430d80190c562e9c19b826500220a922f8c5670aca1ba42b486e70dae13045fe886a8937126c2f8886b17f62ff62b285690ace107c20884d909a2129c255886d10b62ff4411829510720df41ae86de97fb10ec0d887e497f7126c0168017083e2f7c006879c8be300b400b85650ad21b9c2b386e90846107c20c826104be096c26084c30dae1adc1368bdf00de0b44006801300ca2f9c01d449b805a005c2b285690dce15ac37185670dd2108c20f841904b611c424d866b17ea186c2f882d1054a00e431d8bfb0b4e130c35b801317cd2fee2b285690dce0e2414086de8b4f159c2b286e9042a0f5407885690dce15742d347478ace1594374821507aa)) (q (ReplayFast.packedGroup 6 0x12c15b408b80661daa044c0890ae6022a061c2cf0aee0102048c4c303c20662045c5650ad6164c2b38743042a0f5407680c2811315942b580ed0ad21d042c480890c6a0e440f2809e811315942b5808b0d7a18042b487410ace096c12680890d6e01b43df872b03520e3404881df005a075c25384d08123096c35b87bf049a15942b4856b0e82157427f84db03ae00b45b380e6811315942b4856b0e820244399859901da034c11f81df005a022432883ed01ad034e30085650ad615a43a080910e660e242cc80ed0aba1adc27f84e1005a022432883ed01a502462b2856b01161af430085690e821574048802d03be1adc03681650e55022e2cc85890aca15ac07685690e82084431a8241080a0e241c787330e12090c04580910ca200b411480d68487097c12d8255049a00a45e342418aca15ac2b4874103c2159c3a184c30b95084e39984e1005908460f080ed0722027a0cbc5690aca11340e584b309e505862b385650ad61d0c1ea83d10c7e01bc395415f8ad215945ee40e78aca15a42b58741083e10443e183810c5502662b48567068a12ac268405b8ad215ac211826104be0194012802308c101662b585691719015612f824d17a5014e2b58565082209841268011001a03a4328828102bd00d621e845a806715942b4856b0e82014c31a81e50722159c3a1825b04aa00d412082150422084c31f86bd0d0203140378bd10066010430f830100b2005c00c866117ce03f413a80130af900d62b285690ad61d04029863503ca0e442b387430aba016c20383d507a20f4c31f872b008201bc01c80350d7a1a0430f84c302c20154281405981de028c02c858b0c0a15fa02ac0ef0c0615d42bf805480b715942b4856b0e82014c31a81e50722157404c80e7001a002c02d85010a06136c25e82fd0485016e2b285690ad61d04029863503ca0e4407785670e86157420f841104c2096c12686010c1215cc2bc85930b1e016c04f863f018a0394328807d00f61ccc016837f03a60c740bd8bcd032e0c16395806f0d790bf62b58565083e104412d824d070a076c17ac73300fe00b2073c7970aca15ac2088099049a0984074865100a618d4073815f8c761cca073c5650ad610442b4874100a618d40f283910aba107c140837f070a0c7426d80e7097a0d2427f83350e55039e208841f0aca15ac0298635049a0984074865105020e1426d837f096215a43a081e5072203bc2b387430aba108c121807b005a039c277832f05ea13e408a8015002e028c33a85890986057a17ac5670aca15ac3a182b708ce1e8c3ce85310f510a062b585650846098412f800705020194384861f0573006c3a642438aca15a42b5874100a618d40f2839101de159c3a187bf013e130426185890e56057e35e857300de164c02d863e81cf15942b584110ace1d0c2b48741083e0dfc19283c30e5613043ec40998aca15a42b5874100a618d40f2839101de159c3a1855d0846107c208826104be01e400180090022027c03285890b16187c2b985750b26173c2e085e500b618fc06280e70ca20bf420483eb07de0fb439e87250e660bd417b82a70132010401682b90452099412182a502be1ac4246845885fb15942b5842304be0984032861f083e104417e830506021c94384804105ea0b0c15240538ace15942b587430ad21d042ae842304c2097c323865d00060234047800900d6194401684f50e66019431f80eb03be08a41c483ed09c2187c1ea82150ac2178c02987628d6f159c2b2856b0e8615a43a084c109861cac03686bc80d7159c2b2856b0e8615a43a0806b060e1cac26086b68c8f097c12d8255049a191c5e346b78aca15a42b58741011a023c01684f50e66138443c46478ad615a4323468b907e1efc2b58565083e104442f837f0d070d7c399467583ca13fc05186090bce163a335c7f7029e20ea32fc827029e1fca32ec41f0822098412d824d010e2e9c00080e88c8f00a401384608c7b139c2d685f98c1617e231bc5690ace159425384f109e6134c1ad81b503260c7c5bd817e8c5f1ee4408825b049a075c43681bb005918462d08b6502fd16de09781028b4f20e442d835d10d915de2b585670aca16dc308874289372044436825b049a15da183c5690ace01ac03484d882c70aec0b185a70c5e01042b485650846107c208826104b60934183849b054a0a0425384ad001a004c00881db01d22e9c016861d0c7a18dc27086328c7b15ac2b286470c9e1ccc03d863c8c8f15ac2b4856509c201fc3a0863d88de1ee2317c5670aca107c208826104b60934317800d002203a45d386530c720c1c14087390c7701f43c1462f8846107c15283068b4f000c003800502c601042b585690aca107c208825b049a126c25384ab095a0df40ed85a7005a1874307846f0e8218ae27087328c1f15a42b385650e8a138439c449b8ad2159c269806f09a1058e24d8163051e159c2b2856b0c1e1d0c020856904be09542308025005200f403881470352169c308c4730d05126e0b1828f0002001c00285670aca183c2b58743057615a4211841104be09340158459093610f40ad82f70ef61ad42408728851f06c403880270205058e30782bb0ad615a42b38423083e096c14781b102c62eb2147c041051e00f4308428f8ad215ac211841f04c2097c1478065001a2dca308c5670aca) (q (ReplayFast.packedGroup 6 0x9340aa88570882099e20f841104b60934004838503b60502130c6930a261aba121c875029e20220a0c5690aca0502120c83b0f76204c1b181fb03761b020a0c1410482137c26e8686848315942b48141005a1384353423f90e6053c4034229972a043210ac42b083e104419880bb01b20e12109c87910c2026441842118e5a144c39741e58856096c12681910012076a0f1c7ff10da06e440841e18a2e145400b419982ce1c7c289871c82cf159c2b286ef0dea144437941658aca005c35585150d31058e2b48565002e12fc35941618cce11f4332415b8906120400d41478e221c3c238867280c705c403141418d122d7c351411d8b5204d2078c31b02f20192077c31107b2109a076c5630939034e205840f059d027e1ca83f90616109a02cc4ab06920cba00bc09f002e15ac2b485670aca108c20f825f04b60934000800d00160024152870b00b2055435a84590cbe19ac21f828903b6099c37440c1895e149a056c5a50215027e130825b002e002420f8001015a002c02b856b0ad2104412f824d013e03040ed843f0966116c076813106fe06941a38074818315942b3826104b6005c004841f000202b431c80570ad21ba406985690aca107c208837f070a12e4060409f8aca159c130825b002e002420f8001015a18e400580570ad21d14208824d03a61ba404f807f0e720dfc1c280a1887e178204fc39103ca03bc2ae809f0f5a1eac2c781b90bce1824280408b888216c202bc29500ad016e25880ec80af15ac2b4844108b10156161803c804f0f0c1be40178ace1594208824d04c2022c00180e90ca603ac0028007002e006c2b480550e160c0c2b5855d0846097c02d84610c42009c0b386390142127423d82f702b6015a050c5670aca15a43a281e5071e006c181855d083e10442f985f70bea179c303858d0b9a1404050828d09b60d8c08e408b8ace159402a870b04c2108c20f825f04b60194310808b002202b415c86388117108c12f80550ad615a4208824d08c2016417b80570222056a02bc5670aca1ca400d86b50902015a02ac56b0846015413f8141087a13e42b5856904be09345e9845a80ab15942b38729011601545f480578aca15ac24a879e80ab159c2b2872900ae022c0a386210ad6098420f825b015a18e43a6879f0032125402a866280af022c00d82fb0aca159c0a3862102ce03c42ae8017093a015c2fb85e70b01051e130842304be2d8a045c5670aca006c2b4841f0822097c126847b09021ad40ad861b022a003c00280130c721ba45d2808a8283108c208827f05ed04761c2873881db15a42b2843f09e1022e1c2808a81cf0d5c13940d389ea022a061c4a7017f10fc217408b8ace1594307808b0e7102f6253863701470ccc2684091894e10ba045c07f0f850226220842e80d71f6c0fd87ca80a7111c2474033852a09ca00dc033000e15942b4856b0e82006c31f808900a60c1c31a80ef0066005c2ae83910cea136c20f841104b60934002800303b60e1410940538066022400087a280670224019877f00a600cc20c85670ad2108c03584d906ae0b42035c56b0aca00cc20c801b0c7e01bc39581610ad21d04183863503ca0e4402980890aba108c16882650239014e2b2856b0846097c130803300ce187c044801b0c7e107c12d81630ebe014c33080190c6a01ac5d340898aca15ac00d863f0ace1d0c2b487410982130c18240538aca15ac019805302c6159c3a185690e82022c35e84c30efd014e02080330121006e01985670aca15ac3a185690e82108c130825f04b60954126808900f2014c0338bc70c3e18d400d80410e96006433081630efe130c35e808b012315dc3bc408b84be09540a0401b884600cc00d8419059d014e2b2856b002e022c39580910c6a159c3a183d5042a15a43a0839100a5024600d85670aca15ac3a1821507aa03b401985690e821574211841904be095435b806d0d7a02fc2ca85970aea15e42dc8613012214cc07d81470185022e2b285690ad61d041c685670e86130400d821507aa03b40198423083202fc2ca85750bba0cdc13282cd02c61dfa029c0ed03ca028c14c80be803715942b4856b0e82014c395838d0ace1d0c260801b042a0f5407680bd0aba02fc0398593004e15cc330860103c6140a029c01b011615ac2b280d30e7a0f0c04480330846107c20c805306b20b440b1405380f215ac2b2841f082209841268001000e03a41bf86510e6601f431a86b706ae1a2a00dc56b0aca022c00d85690e82097c126825504b6022403c8bc70c6a07941c880d30e7a0f0c1e385670e8608541ea80ed0aba107c20880bf0b2615cc30085030a0212f426184db0d7a12ec1c0818705e9006e2b2856b04be093412a825b011201e45e386350846098401980670c3e022c069873d0786107c208801b02ca0064330805308aa0dfc073873300fa19420b2c0330e95006e2b2856b04be093412a825b00f22f1c31a842304c200cc033861f083e1044384801b00a61d641bf86830ea9034e04480790aca15ac2088261049a034c1f483eb0e4a194402580e881a70e9c04580bd016a02242b385650ad61d0c10a83d501da02fc2c8857b0bbe0eac18e80d3085210b4073c41100f2093413080e90ad615a42b2841f0cba0034005863506fe13c417e40d38822022403c824d04c2022c05e80b501d2) (ReplayFast.packedGroup 6 0x173e404887d037220622e6c2a70791170e347856b0aca170c34c45cb90c214fc43145c388fa1a4a0b0c56b0aca05822e0c1f90a0516fe0ad856b0ad21594356847d0d6505862df81610cd116fe0ad856b0aca19dc23f86788b7b033c11080748b7308940a245b587360e4c14245a98f1e1e44213459d896a0f14197459b89fa13922cbc1b10b2d16661e280588b2f040c22b84d48b2b0f142ab45938376060a24fc137093d16460d881028b1f087c0b482628aef14bc29383db0aed16363bb877504c503b62e880ec8b1706e40bf45898836109407a80f9059600f22c3c35900e516060b983d08aff064c081457d8206135408c84fd0216139414cc2990b4115ee1ae827a8af310c457c412d825a06ac0814063862a018a290c18f0a42135a2bbc223075515d62198a4c83bb10f42df41d983ba091c0ec457388c610f45f1456f886226722b0c34504e515761a280328ab70a5413841f583ea0e3a2acc34504e9155e25a83308a9f017401d45418862294a29dc31307a114e618683d08a6f10c449a453388622982295c0b501ea032c2134529871e116a28bc43314a1145600489928a1b0a8c13945038a5610b42944501861209c227fc1bd021913e606280b289df10cc49544e3886228d2270c27304e20e4c1ef84268993117422c81f5072f0e5c1c744c1886628aa25ec287094b0ccc139449f82320402241c27104ea0a1c199827b0faa0c7a0ffc1ff0905127625484630a5e14b42a7853504c5123618a80648907080c1314481874a01d222ac2c904e9113e11980e8881308640a24305860a09ea203c0c5017110162f3859a87df16f42da40eb8b7a161a06bc0eb01ad0c1e233830680c703e403143ed87362f7a1f5c1ed17cd0f560f68bc087a7056c391406781f2019a032c0f900c9033e07a80ce81d303cc07440e581e603921e8c56b09490eae2b3853a872315942ad438f8ad214321c6c5650ab10e262b28556866f159c29c43358ace14da078c0f901e1057e013815e82bb08945e8415782ae09240ae41258bb6009c2b5856908b604942be402d805a056c0a04199895610ba087c33510010356087845a805b00b42b4856501a903062b385650181059e0b381e10ace15940cc4335902606e443943078ace15941e384af0a490c165a585ac860710c4402430189921cd217ec02717210bd61b1827c805b15a42b282f516ba00b217ac4dd09c61b4a179c3c3056d0ae62b385650782149214cc5eb0bf90a061e3856e81ab035438d4243848621ca133c84510fa0d74431424390760d7442e42418ad6159c00d873b0a261bf20f1c5670aca078c0f086fb0a221be211fc5fb0bd1085629f8211802e0796235801a83c7159c2b282110ded0536218885e82971c9c34e847f0e41009e21f8443004d035636784df0e31028e26f8b7c804f009c05184410852159421585670a4e14941d3843d02960354102856f0f91035612f824d02aa15ac211841104b609540ea8207078e0bcc00480d5005a1b441338856829707e440088730ade2e4c102885d102606e45be835d001a20ea06ac2990f5618740dd87f08147159421584290ace009c292878b0ade0f1c3cb40278886110421f825f049a10f40aa81e50502096c01381db001210a42b28423083e10443d4879f0f161e9c17b8793029e14fc15b83c30f320df41ae86a6804f097c126843d02aa07940a58281085615ac2b38565083e10440c881e3004e00241c280d50146050442187c3029a21841af86a70d421a9423e85111715053621583c30661028e208841f070a10ac2b485670aca08fc335815b029e14fc3d5801705ea0d8c13e871b0e6e170c153860b0662174c3fe84bf100a028c18f40d58822107c1c2856b0ace15743a4883b100221cc3dd814106c606f40a6802d0db61b742a085110db20f0c058885d0c8a0c8c06a85d30b36182c2f385c30b3a17dc13d8b410215009e2148423083e10443cf878b0f4e0bdc0a78141004e0ada0f1c41f08221ea4121887d0282059600483848297079421e828104be096c126814b089e112c0aa81d502ca0034126825b03aa1e7c3c587a70f1a14fc24f41658896113c214841f08221ea4121887d05ce050415b800907860e020a5c443087e0a0421e81e504aa0934104825f02aa0854120825b03aa052c0b2881703f6078c15c4165883e104429f8141004e05920a5c24d04b6075412f843d02aa095410481e5050208fc0a7853f0f161fc417a802d03f606ec0a587ab054e036405d42158f52090c21f841f0822096c12681d510fa05041be83c3042909063cf8875087e096c12681d5001221cc20f8411070a0902166c15b0ad61594378847f0de90796221843f049a1e1c12a820b03ca097c126843d02aa1e1c12a820b0502096c0ea806b0fb6052c0f1823f059a20043f8853f005a06ec00487aa85eb006c00b804108de2fba0f1c24d04b607542b585670aca1a6434b86930d0a144434882a70d1a11bc0f142cd849a096c0ea856b0ace08fc0a7881303721b14361846b10cd052e126825b03aa159415c823f0296200429f815b0de90ae62b585690aca1a3c34c86950d261a1426f847d10e5052e126825b03aa15ac2ae823f029e052c40981b9005a1b0c35f854105f612742e882d8853318740dc81bd0f590a360dc856c85031e5c221843f087a213c3fd814f04be)))) (q (q (ReplayFast.packedGroup 6 0x1ac2358255041207440aa856b04f219ba035c0bd005a14fc0878879095a04d40fd8255049a0824436856b0ace097c035410f817a14fc5c0406b8e0611fc03581550d2d03b601680bd028e03b425584b10272043c433853f10d904e62bf8878821f051c01680ed096202f425c813503f614c40874135826a204a087c255049a00b407684b9041212c40a3856b0ace097c12d87030272176c0aa81d50d2e1b1423f810e82730954126802d01da12e41048147096202f42b3825f028619c409d85f50a7e1f9a076c147005a216c09c80ec828f00b405e8017028e129c258885f0a62216a0a3c0170036051c235885a828f005c01680bd0ad2159412d8255049a12ac25c820904222044435849b03f6176c38381b309861ae209cc4a7029904d629f881681db172c42e402d80b6009c016804188ca10ba016c02d008202862f88bee80830284020802d10ce097c126879d0002002c0aa814b028e03b45ab84bf10d5049624f813481db1ffc3ad825f04b61f94098811b0bbd0286020802d10ce02f412f8255049a204410481fb0b8602660aa800b02b1010601680410bb61ffc5f7805b05a61e7417382fd10710106016805b004e10bc15487e5004e15ac2b484230822097c12d846f08760bdc411845b0bde002c098402d805a016c013842f08ca090c016805b004e0104217846516ae2d62020c027085e02f40168255049a0824020805b004e15ac2b4856704be119440981fb013214c443884d3014219bc5f98142814311ac04cc02d00b6119405e881303f6095412682090082159c12f8671028a159c05e81fb0ad61c0c04c805b08ca0b0c5ad404180b615ac2b3804108ca204c0fd813901421c0c23982a90556059c37f83e90ace15ac38182fb01da0b62050c05b0ad611c423c801b0dd6144415582408083009c217402d804e10bc05e802d008214440f2404188f6016c2b5856704be093402080a102aa051c35782a908da1a6a050c06b002e02f401681e100b615ac2b38255049a065c104870308fa1bcc154809988da1bb2035c0bd002e14fc2ed8098808302f400b853f005a07842b5856704aa09340a7847f0e060824020819700161e9a020c0270ad2159c2b2880709e60614181402d88f6016c013856b0ad2159c2b2825f049a00b4217804100d613cc0cb81b502aa02845ab8125028e0ab4354847f0e75051e1e985dc824b02f42988513100a053c086859f0b5611dc09a40a188f6097c126802d00d6065c0aa8569004e159427981b509e20d6c05e842f008209540a1814702c204ec3ee814f021a177429885130ae2057a035c0bd005a009c21780410a7e01ac04cc4350fd501ae05e80410a7e2d5c5a9404188f6016c2b2825f04aa093400d8017008211c415482ab0e3e19fc0ad81430bc21aaa016c431017a009c2b485670aca01ac278809909a2134c1998193005a205c0fd8b830866084a016c0270aca15a4278847b00b6097c12d824d0a7e006c00b804108e202840ea8155005a0aa421740a180b6009c2b2825f04aa10bc15582790cfd01ae0358433042202f420f84110a7e084c418831d00ae0df204cc0bd042a21e2035c35b017a009c2b4856509e606d4035881517da217c0508097886a16fa035c569004e15942798255049a082423d85670832104412f825b09a2134c199809902aa02840e98097024a09841e6806b0d21098603780b283a3098400d4125814211ec013814f0ffa18dc3f840998ad2009c2b284f303a2004c20f841106fe0264092415f804e10bc12a825f028615a42b3814702be099c2e1818509a617ec3f4426780b611945a6415f80b6009c21784650ad2159c0b0885d10e213442698325030a19b20a3c05b05520ab40a340bd90de181c2e8884510de009c2b5856904be096c12a824d08b20a1c219843510661fb404c8b5702be218c40c85a3017a171c133827a8b9f0b0c2f7415f8ad215ac013845b0232176c5ab8809021606d40af85ce8ba321bc21985d08c0b10cc3024609878a02d2303c43110f517ae2ed87e488df10ec02b8822808317ac02041478ad6159c0a386730cfa11bc33d4147826e15ac2b38b47028d1816218882c817b009c2b485670179180e1b181bd015917f60db817e8607134c18142798bb6050a02dc05b0bb61f8c21a884c80b7180c13c81490ff6009c2b58569106e116c22c8119050e04242d185c704f6016c5f487b484f31fec42680270ad615a42b286050c0620dc0a7845b08b2213c08c82870922125421682d304f217245cb810b036a13cc42b81b9101e10c42fe87e08c0b1fec3cb80270ad615a4301883708b6116408c82870212168c2e3827b00b600243da405b86b60d7c1b1884900b6215a301c84d00ae206a300c4ad085d17f65ab8852828f15ac2b381468bf704ec43545f7818a00fa2fac86d02761faa2eec0170ad6159c2ee869e8be7031403b45eb803611bc00b45e987860ad22e1c2cd0b85179e16182b288e711cc23886ec8bcb050c01d4243886a1f9a0f1c411083e0df412181e310e915fe29f8870891f04642bf4307804e15ac2b2825f049a05540a982ed091d030612a824d01820c1c10342b9896a0ae22f1c0270ad61594172848e8bc3176c0aa45df8ad6159432c865708fa1952130c56b0ace09822dfc5db0fd1052e2df856b0ad215940a545dd88fa1aba2e8c0571065) (ReplayFast.packedGroup 6 0x6140048784830b03d407980f7078e02cc17d818500e10bee129824b0411098e13187a4859b026c008837c84c720bc18e8421082609640798425049603dc006800106fa0a94420876100160024166828903b61f04363864b00f618b2126c01901f203cc1d38765001a0004028814900160bf200ec0f901e600740a480510f4210c43cd401d84c600740048764803b00641548263063a10842098381003a11041428295049900761d380190552098c00e800b0ec9007607c80f7003a1dc416683230ba62d2c5a1827b050e00c408c82fa85fb002400ec771059a0c74210841306fa0bf419185d316962d0c3c080f901ee09ec180874f003a007c30b430189fe1db217ec2fd10821ec43fa836117450bf616683230ba62d0c17dc1090ed90b361ae835f0f81098e154842104b20e3c07c80f5084a09741258055059a098c0068001054a002c0048155087a117c08c82b9086e21dc41e875d100609543de42a9887e0aa421742cd859a10dc3d042d9886e10cc43442cd8842104c212841b0b510ae6415843110410aa600c84b30836104c18e84af079a053607a80f304a6092c0a6426786be06dc5be424d8efa10dc3b74019803203e407a824d00aa0aa413387d085530f0c3e684330fa5093612c825304ba092c2c683c30ed100663ca87cf01e603d405980190c12211a00cc009001a0004005841304a6106c12583c9041212e4210841304b203e407a841b049603dc3ab88350f661dcc01d810f055221540ed8385049a0d8c0c686290c320fac00c865a855312e4129825d1096050c2188851034e0a0628284d284f31114258842e84cf0964129825d04960f0c2c680f901ea015440e843310b1098e07c80f301ea0144153803c84c31e54406800916fa1ecc0db800b0ff1097e256818c84b7069408142558512180a126c7f9037a1eca121c1e7020509061c3840d0705085620180e884270b0c1384211827a04fc013420f85ce0aca106c44d178507fe23282ed056507c61af831e83cb0f6c19b41e3824607c408141e180ae0fe413983930059077e13a82b504e20e6c1f983d7061600b20bcc3f102f104ae095810283a306bc06641bf824604020cbc3ff071906261e0855682f30e5402d416785820a4c016416383d205860b78219004d057e091844308bd056e07a80f71755053610480b2829712e41964147872605061fc802c827711142a384f082730f0415a413587260c941c0410f844e0cda077c17900cd03b624483d0819b033403840d7895e2e7a06ac3d907be0cba060c03f007a05c403240bd8686028e03b807303de2e9a00bc0170b1d028600b849c813f005c2704097802e14aa035c01703fd016e00b80ee80af005c04f404f802e2f6a016c017084d009e00b826280370834122820e802f005c01684a9009e015c5b78017005a12a400d8057102a016c23380c110f2009c43885670aca176c4028281029e06e428181f90ad9015e218804f804e005c01684a900b6119c00d80c10572107c208825b049a21b4435804f0fca10dc41185db00ae2fbc18381d506fa0502027c017005a12a45b64027802e2d54169841100b6119c15c841f003603042f1837d00d600b425485670aca009c41c88110b4e21ac13e8b8b0b8a0e9c2e0804e804f016c00b84670ad615940138491060e00b42548431012d01ae00b802d0952016c23382b91689013e2b4856716ca17540c0831f098e0c02016c01b00b6005c23385670aca095412685250a4e0f1c103401b80b6005c233802716fd005e00d805b005a10b42b58565004e005c248830710160bb421a85db0f11006e016842d002e016c40582ed0f39005e016806b095a129c0278017003611ac24d800f0c5d02661d382d3056d01ae0278017003601ac235886a80d702f4027801704be0934298806b01aa013c0b1406b809e005c05e85310141013e05e802d0ad6159c12f8255049a01ac25384b30412028c027881110d607ec04c870308fe1a5c06ac4390bd6055204cc04f017a00b403584b3102207ec07684a710d6028c12a824d041215ac2b4825f0a222e14380847f01321a52027c02d00d612cc12a824d0412129c05e80d5009e144c02d856b04be0954302847708ea19bc37582c302890356235804f805a01ac259804f094e10c424b404f817a028c2a2854304aa0934016806b09660824076831d00b6009c2b585690ace097c381847f08fa1a5c379815502b2041c173804f0c9203542b385690e0a136c2b2841f082213d4362837f03be01e40df80d7080a16ea051c02d00d6129c5a8406b817a00b40358867021e01ac43980a309be137409c886701da0c7405e8255049a082409a8b7d074e10cc0f18057104d028e09c80a300d6219c01685690ace0954126813b10e212b4104846b0e0904ee0358b48827302f40358867005a07ec409810f895a10c409c40a380d621cc076831d017a15ac2b48567083e104405185130e7e1374398837d00220e02051c06b10e6219c076802d017a15ac2b48255049a043c288853110e212b410481350e021374051410f805a15ac2b4856704aa0934381873f0412062426f86e080d702f4016805b0ad60954126853f10da043c43c84ad041204d40fd806b0a2211ac120813b059a0a9c23a86ea827702f4035853f10da11dc12f824d017a14fc436802d021e21e4256813503f6)) (q (ReplayFast.packedGroup 6 0x6dc15b864904d60e9c2ab827f03f604940c181490b5e1264306847284ff2614048898284d7249420c892681d710dc13f8133052e01e618e807909b60904083817b03b20d8421981b70bca0ccc13580eb0d9617fc58c84e50afa06c45bc84fd17c6043c26c429784fe06dc302814f0ada043431f81f90b4616842eb8b6502fe064c322829706420e9c15b8283809602ea13fc43702660f4c083807902f6136c0ec8361036e1794247826906460e9c15b827f05061b1a1e9c00d086606dc2b1814f021a168c2eb83d28c930d8417282b7074e123c1914647818a12321e9c1b712ee11040488be312f225ec1b083d3063e17fc19980ea8ac725f4061897e8267158c0db81328c7717242ec80988b870c2c2e1413988ce04e223cc4b108f1158e21d863b001a144e2198932890b158c2af84848a23144c1de8510872b0e8c1ca42978666191414b80c30be623c214bc3330be623ba02dc29700b5191650780c3142118fe4b080c312c518f60f781b28a2714441d9851281d706dc07583ef0c5b0214316817e8c7710ec31b46398866257a31bc43314b9089e0b78227028918d616882b08c6710dc318c433163118be18b85808c5b064c04e80748bd7110c2f5462b8b8a17245b2817d972e162c0be87c68b1f119c2c7455788ce155a099c61f0b4616cc099810c8c5310fc5e1413786ba04dc18f85d30bb22d0c1f7817d0b151886272828709fa117a2d5c12f0b21130e0db817f02fa060a0c0c14f024905f60c9817d0dca040a09bc35d09861f1a092c11d032606042d685af168616ac0928108823b040c0828119026e0474084461b8626186a30fc5c70bae14ac13481f08c3b117c30dc17707a118662198ab08c2f119420c4281894e0a02309c433155d18460d885e08c1f129c28284d08c1710cc564460788ca0f42302cb1f01862c82301c433086e2b4a2fec17500c917ee2198a7c8beb10cc51945f1887610cc21b8a7a826704cc0c145eb88ce2f8a2f2c361063e123e0db848e8bc710cc55345e18246040a2b8c1b703f615c22efc4371661177621b89768bb710cc21b89d089e30fec1c64197832e13c22e8c4fd09a9123e2e985d916860fbc085848f0b1515f621581b10af9172e23382b68b87105c2078311079a0ac22dfc4a70b7d17062338bc28b7f141426a40cb819603022ddc50509e10f86282810509aa0f8426945a988e200b41d982b08b4f06f4085459b87ca0b422bfc4670afd0bc62cd84d485c30bc4170802c8b1f0f1c15a458d844e149a2bfc51107760ec42894511856e144415a4571829e15b20cbc4f7046a065a072c22f01c915ae20680e88ad3151c29745678a561f540f845658c22042a2abc3c7056d15160dc80ac8a870d7c5d0852a8a6306ec31e452b86be09ea28dc0c500e5144e238802d05b60aca288c2e308e1123601d848d007d138610f8142844306cc110807289bf07bc1cc8ba689bb03d407c803a893f088410f849f04a2088410f80650075131e1af8b8a89872dec18f44bf8596030224fc03f062a00ea24ec22b004d11c615f847089370a2413d4141856e0c040a04497846e03a223fc0f701ea01c223ec4a10622118223cc1cb031911de1eb83df056911d60ca85fc813309f404c832282730f0409c80d5056d11ce29e851888e30b14016446b974e2ea41cac3990509059e148816683bf077c15940a1816e02821c8c30908d5090e0f4824281af118c06b431b887e0e52130c43f072108ee25c833082d30a7c130413587e204d2076c16901d904e62338138827712bc09d421584760852077c31b01dd043e1f2810e88df12e40c8446d8972063a1f0c22707c20cda235c30b04e1109e1b1827a884712b426a43f587ea0e3220fc51b085d10662228090882312c41b98330880b0bb400e440384ba092c0a9844902b10f4e29f84e6849b12b40d4818e816f03cc07a80b70f9e03cc07a80b70fa603e4129825d07a6051402a824c87a703cc07a80b70fa610c421a87d716f21f121e5c12f02010e5628284588723141422d438783fa063a1c1c3f106fd0da61ee80ce86a30e242b98390869705c40334307873e0d62181c34b06a200b2180c2b506120ada17ec3d9059d0bee17983c305eb10b419842cd85860ac20b1c22b020a058c0814147852609ca06ac309096a035425a8557028e0cba130c33904e5083e19e83690655007623282b680330e9c20d841300320c7400e83cb0792083c07a80f317d60982154c441052a1172131c12308b9098600487b301ea03cc05981f9001a09841af8834841f1e5400ec0f901ea0074153803d0eca007415380f501f200f4004820f003a0b4c00c83a717160d7c3b3424d88661f32107c24d003a0a9c156820f030a1d92126c01d054e1dc40c2c0f901ea00f200ec01d01f203d4155846502aa00f43b2415581f203cc12e824b00a2002c0aa414d81f203d4129825d0bc9007600c831d0842104c07c80f504960e9c154801d049a0154131818507020b340a68443088210f41c882fb06c20c8c2e98b4b05fa0c0417a86cf037a1fd2180c42504ba0f441b0830108fa20942198864860303cc07b86db0c9a01ec31842fd81e603dc36f864f00f618ca0a6c01d0826006418e841b17c610bc1e684ad02990bee3d784330f6d0b3612c824b03ae076c2568bb8830b0aa400c831d0842104c07980f7059a) (q (ReplayFast.packedGroup 6 0x6c403b468d873a16a218cc31904e11a2e1de82cc8d13031401d43e3878617a4158842d05c60b6c19783310ca60e4c1f1802c8d0b06e4085468388820a5422c839d0065059e17182db060619540b382748b9b103420a85cc8d030f9419b437f881e10741bf467f857a00b218dc50508520c6c33ec45f02ee04c231ac3b7081e102c31a4115868a0452278c4f709e608c4278467b818a01c2264c257072e10a4264817708bd148e1b6833f005913362558523099919e621584d48cef091c127819d041119d61a38032813f0c4c04f4673897205b2338c4b502d902061fe80808cdf0d1c13944a58a560a1c25242df85de0b7a336c3df005919ae0d4825e8cc706942598663034a2f5a334c5b91759199e0d28665831e198e0b1818c87ab0f5408b4233845608cc05942378b0e08dc059466183620d2425584d501ee01d232fc12902010a9e10b82a68cbb0fcc184802c87430e841c74259852a11041b984b1050a00cc12c83308c5b16145b2862c8b7710fc2dd4491848a09440a94445888a124232dc4b1065e0cb41d683670059195e1a38b9d085a0ad432b82728cb30ff420082fa8caf09b4197832b085a05e20fbc4ad09aa039c03a818d03ee023401441cd82d604c41238152838b07140e681de8cab09c413983090605088611080748ca702d404080b88ca30314203800d010202d211cc4930472014a327c25104ae06ca326c05f007919261a3859c8b7b16f4039464589be01ca023c0c5008d190e00180e88923151c231849088ff119c23f4389801203da11cc2390711190619f82748c4f10d450f4625886a230a311c4ab06920cb22d4c29f04e516960fd8ae681ef07dc1d28ba6810308bc074402980522ea203fc3df062200b203ec31501ed01ee03f807b0c4e0204312407b80f601f432d407f8c86188c03f86408b1313b41cb436f89620dbc1984587842e08b4013457f867200b2264c429099115a623285318586061a288c339074609ca280c1bd06c6021226ec5310b25133619284d689830a6c016449d860609ca16fc2df005911fe1d882b488e71304519447188762baa0b6c34702d909661f983d706720964016804f0a01086e05a821b0411109625784630ad1108614d8270883710ec21a8a06883312ac1a2816c8827285421a89e4880710cc538434b8866287a135c2890acd05b6135832c82132e540844019803205b2135c01904d50c0e00c864485c3006432441418032050216cc01908e50ae600c8418854f006424e4179803205e20b0c01902c1016e00c805a84c70064288425d803216a212cc01905c1092e00c857e8273006409c4211803211c20f0c0190605077e00c821082c700640b140d5803203520ebc01903c1059e00c8166830f00640ef40178032005a04fc019013d01ae00c806a80af006402b404f8032013a016c0190059009e00c802682ab00640a682b3056e09b420c828481f300640a680f901e9053614882bd04e103e620c82b681ef00dc1a540b7956210c455b4019803202da07ac441173102de0aa87cf016e03d407c80550ed103ce25781d6816f03cc07b8425083602dc16840f7829a207407b80f500e60d2415c418589720d24125414d8ede0c740c3814c81e703cc07a8185003202d43b442538546039a125c1a909ad04362d2810c840f119422285ec816f137405b818483af119c05f41d5888a13cc243845882b7048c221811682b312dc0ee415581e603d405a40b781ea081c05b828f05b102de10382650b12075c0ac825301ea03dc0ad8073016e0c941538327085e075421e815483ab110412c80f3049603dc00a809b087e0752129c265030f108407a841b01ee11fc03981b106b105660058207030e0564132858903ae100c0028421084a2f2c0918103085e108407a841b01ee057c266858682b3061c201825d04960564103800504ca16240eb842104b2109400982a5085e09e40af84ab071d061e00982650b12061c0ebc421082603cc129842504960aac233864c830f10941328421040e001415282590496098c2c084490246057c2178103022e003c275818703ad098e221842504ca108400282a504c5081e129825d028502de210841301e6094c212824b016e025c103464d816e025c105464b81520d3c03946498c8a11540a3802c8c8b0d341a9802c8c7f12cc0c6419b8242066c0814481873a1202211c35708450586081816102090cd619a81e506820cda30fc21d041518160ba80668bcb03f426b45d18956135a2bec42b08bd15960b785b88ac70d8418f44a5894a07c21a0c341022912760f3849c8a8b053c08444fd838606740c6448f820a04040c981190ac9122e1ae8544889b12e4197430f887a1262130c4b9031905b625681a7031a058c0c7411589560cba088c505094e11340058115022213cc130848b047205b40ac40ed8246110c0df80ed022d011e01e830f008e0302239c42b08520ad4197833107be0e4c0a0441987ae0e4c1f8802c84d709ac13943d389021352190c209045e02d214bc4cf08bd09fe06280b482f305e41608057056d09ae13a8179065d04ce097825a81d706c425485d081230b9c2ab4079826601e430f85a30b66130a03cc07908ca119c2198091162e15c458e4091801a25d42b8897a80f310dc075826b026610cc03c8b1b088a024458c426b886e04cc223800d05ca) (ReplayFast.packedGroup 6 0x261a208c4b309e206421b9c373046a1042236c6290692016428f860e83eb0aa42d8868303e9107e151866e882710e431343fb886a286a14cc53f05310e3621a89f4854310c450e4281887627ba129c05b13c107b60dd862d0b8907a65b2859281ef03dc24941d58362039c5d4856281ef03dc3088412832b0d7424d402f8362039c017856281ef13b407b8195092606c41ab85be832b2794236819504a613b20cac195131627cc4f2888b023603dc2b089fb036e0a84236843f094e1414061831b08be091c0f481ed07f613cc0ea8281083e0e32150c4ed13e60a841438295141a0d7c056419593ca13b407b846d087e039c1ab829f053609d430786b107ca1a04016841f06f616ea07bc0f709da065415089f3143212f44fd8297000e283225ec195026603da0cac9e501ee13b4286835708d903de50c80f703290a5e31584bc81ef124c07b829713f5158e1ab8074852f13b44f982a1052e046434285a30b8e175c25e8a0d00660044199856313150a5e27689f30542040c0c9858b0b5a2d2c25e8a0d052a00cc2208296897b04dc25e857a81ef03dc2764195911627944f9811b05422864276856113f61a142d08b650b16065450b80e7050e122c14a8a0c8ac313b44f2846d01ef108c33581a906ae01d404680f68ab3093c5d64163834a058a2a9c19b0a53056c34b81be85430a84249ca1708622852150ca1309560a8424944ed8542280a249c16d140511b621c8a16854310cc50a416384c2058c236412b835604aa14ec2a10539120615a83010b3511f6184866c84bf091c23e822b0c7e097c240447d848e2f5c126848088d706dc0fd8b76888f06e40db89c88437086c05d42518492094410443b1842e08221bacb9502150cde4fe81fb14450bd6258865b076e0cba157c2f50bd109be16e86be84c709bc1314293878617a41588375076109be19c829304dd098e19b814d055e0b8c131433787c610b413a827105220cdc198440987be15fa1a2c42b0cf20d14268433786720eb2111c10f066e088c082434584460cda194c34706550b6e1a284ab0651065e22584b105b6065a1f8c68d05c90f8e1b6836501de0f8c148827087c70db41b280ef0a4609d2157c14d075a0aba1eec16f08110f3602b821287630b9c1f1439580122e9a1c0c33f00590de61638270867f0cfc22a436b86f20daa172c441052a187214ec29d00590a660a7829882f315640bc856085b311045f140ef858219fa033c0670c0a03bc12b852884c719040164239896205b20aac3c305b10076008801c80b710cc4f440538866290200ec053003a111c172846504c616d41ca851a80a70b94232801d0026179c11c831d001a022448e846b095a0ec200ec2e5003a001c0aa805304720c7402d83f1079a0f5c1ee82e5088e0da202dc6c30b85014e11c831d05ca111c232800d077a0ecc00982b30d86016c1688285083a0c4c1c0849300a6154c276815302d611f21b4c07706d201ca2e1c239063a0554172844708ca0a142e1801d05660f64168447788662cfa11cc477001a08e434a45df8866177a34ac43312d90d2e21b834a875b0edc1d6447788ee08e6172846505660b942238239050a00741db805a84730554172844708ca0dcc1b68365003a1a54189823889ff282c0fd89f888ef1b0c0068952853306f427f829909cd092e2198431086a294a0aac2e508ca0acc0aa82e50aae092c008800d002604e416184768d8f10cc4e94477923a0ec40d4846b886e24921d8c9211232246c03c890682ab111c172824b000e00441b4855702aa172c1d885bc86d307bc235424b85ca111c125824f02aa01d41ca8011000e2e9a0aac44705ca16d4232815484970b942238465049616d40aac13902aa11dc2b9835884970b942ab846500ea01dc1ca824b019e0da41f382ae8d870a5436182728d8b2f840a2817309251b0e23282e501f114d6254853509a5052e1ce814a8d8306dc31641f7835207da1c3c1a3070d161e1ae863a81cb0c5434a406383da161a01bc03700c501f603e8050815f014400480e5015e00f235fc2eb00591af6219899886770cec1b383288807100c52645fb8bf6295235dca530862293a35cc2c303fd1a8e03681ab175209ca30dc45f0c36116230ec61d08b10fd6351893a865b0cb403b43ad875a00b211ac5050b7613dc11a83f4806b128c01a46b7801a0fb235ac0c50ca202d420080f4846f092411b43db87b60eaa1e9c34f07a50df6207837c83ef0d5c0fb45cd8b9a0e6a359c3c30cad16ee25385ba8cbb06c40b144238352108a1cdc3d90cb901fe1cd807e8d63141425384d1044616fa088c43f0222045a1fdc4f707f613ca32fc02703be197a357c955086a24aa1bfcabf086a28e215cc37f0571007e5a5801f04f5160e21a8954803f2d0c2c18085003e042a356c43114d51aae1fc83fb09311aa621a89408d4f053c4ba437d883a0dfc0e7837c8d47053c4ab439987321a8a352c25702850dae1b5802c8d470e4c03946a185da155a28bc51714f11a7e21d88e88d3b193c5d6469b935e06e44ec4699837a2b5a240c481071d1a5e11680168d2b0f641f8802c8d23112c1b982848c8b0ee4016451d854614342db812f0d21031e06381fd01650cb6322832c883f147420f42db85c60b6c016839d0cb51a4e1898580861709d4138830b06051a4603680308d1f))))) (q (q (q (ReplayFast.packedGroup 6 0x26920a0c24b07860a4c0a082fb06560b8c19e847c8283092c14983c305ce0d941b682110ca60f9c0a0842d065e01bc29c424b8496058c173424b849625ac12c83788497251c26d8379002224440dd82e70026157449f824b091d184e1f185e3886e10cc59443e395d610c457742f58bc62a52136cb2d08622caa131c1ab004d065e2198a9483130f8c1318189058205340cb869104da0bd2173c67505ce0322307c431144911d621d847487430e8422d4603949612f62198a6686f32544219896685230a441bc4185897a06122fdc431152d179e1d585028bbb19842cc424b8ab6092c34981f48b6723ac21888e8813f1064125809e8b3316644aa843112b1166621985dc8b2b22bc21988b48aff176c2bf45238c06148a2c6c53900ed162e5848431160515fe4dd8431136d159627c8539820615940824523958610c455f43ff84ca0ffa277c64901ed113e2b185fa881310cc59e432588320b9a186c30d0876113a186c99d086e264204fc09f03ea0ce407a830d09dd092e0fa803304961284192424b83ea128420442298496090c1148a4e848710dc21d8a7a83b7090c0ed43ff95aa10cc56243f1871e186a1f2c4331275065e00e8196846b10fc11a43e1894e0f8205ec41501790dce21f837284bf0ffc12f433b845a082219cc41d07e108de123823683eb11040fa43258672148a111c3e5044500be0178590855f0f0c15742b985821902102c4b1067505ae19282b881270814049406382d6018a27ec4b309f9042e07d810a813f0964220841903ea0db414a809f0ab513be22081f505ca14e412b838e881303d42ad82ef081200ca260c613153112fe2198a8c88eb10d458243fb887610d454b4341886629fa064c4ef126502f606480bc85b70ebc1a04283881e12fa10ec1ad0051042e29780d5021619242cc848082170b6c29780d50b160fec2bf800900020a0c08d821d138606dc08585a111e62d9406284750b062c9c1ab80e70b521154260421d823610d44e281b706be042c00f85a10ba60874316457f801a15fa1fdc58b01aa0fec1ff83508b1703542384583877e038405a457f886a2c3a2bac0091359158621a843b15fd11c621a84708a6316cc0bf452f81aa03da293c3d9059514561ae835f13790f164b8843112d9020606283c50b2a1824203809501010f6e23184af0a8e16341ed42db81aa0b6a266c4331295131e2198912897b0164311824d03521332240c43908762bba228c4331139113e21c89ba884b182c55c4423929a10c44a543ff896e108c25e80e708a22f8a1edc547095e118c21283db0a4d0fee21a8aca878310d421c897686a310d421c8b2885b710d44b34283886a228a114c439160105e621a8aea81ab04e4141817908fe03541148403056b0a7c109417981aa08a40bc828384520354467425394e610c4538417994e2119c027857481ab08a41418179078e163c161855701aa0dd20bcc43b05060f1c2ab858f01aa05e4175822904a603bc14f8654850704e411483fa82f304e411481790506163c1618374850710ec233804f140905e611481790aae163c1e380d505b5094e1a8857e82f308a421d846711820f0448e817907fd08a614182530aae163c16982c3056a113c26386a1040a00242408a3914a208a44c844818902014a263c2b50506094c2c782c3098e24aa240c0790d79113e15a828304a6163c16185570a2a0ad414182530b1e0b0c2ab83c70a5e12042278a4889030ad4297848100f22422297c28304a60ad42c782c3098e004452444c7856a144a240c2530126014c15ac28304a6163c161855705a60ad424086a1040a002421d858b086a26dc1148afe8903163c16182e78876160a15ac28304a6163c1618557056a0b9c27842b58506094c2c782c3078e155c15a843b0902113e1718650856b004427642538506119c22782530a62278c29789e10586179c15a82d300120e9c26389868a630034129c28308ce013c22782528a5f016c227c28308ce14c420d4283850614bc22785610aae1a84102800905a6231c46982291171158614188be8a5f0a0c227800d1195145610282e7149228ec03c8514889f22b4141c6250506158416ec58f0aae0bac07782dd060616a2141c41b0b1e0f1c21d843906a223aa114c14f045108161e38557040a0a0a1a8c46706a22f8a114c1b706be08a21ffc4391249024e1e3855708ce024c25b8205089e0ffc297444f97e2081422780ba81270f1c5f88205012602ea29bc63714910c2e29b8932856f119c185414788ce05340b382b3056e0b041dd802d0606051a302c431148502662eb85c706ba02622e1c287036a04321bac43b0b8506f60de836306e911fe233847f05660adc1dd821088ff0bac137821108fd170e21a8af48b6310ec21a89b68b3710ec2c5c435157d158e21d85628aff10e457c4563886a2c0a2b0c435116914b621a88a08897112c2e040f98066059c07c4525887610e44ac430b8586179c15a83bb0615148621c84351631013e10982c30bce013c15a44f188761202276c43512bd120621a8ade85b710d44b6417982f20b6a1a8c467060210ac21f848105a214b4292840b04620d4226bc3c100b1087619981f0830b061402c824d043a07921b9c4b106e5097e1ab84230352093412f861f09ad12f61ab81a90a41126e15d83570d621a0430744938012) (ReplayFast.packedGroup 6 0xdac07a427988ca083e21e8600838312a40e0415980b6056451e41dd857a0b040e3c3030b5200b20e0c1dd00b5044e21e820e8187265c04f8992808304544978113022a030c020830a8227045402d847c806b071c0e08113006a009a020c4ad008107b61fb80e8818704544948115125e104408a805b08ca003c002890911020d8c4958289018624c409c893903f60c1413c89368187016c2328437126a030c0f6893686c70454208805b08ca013c456430586c60c142c94215842a13e208ac3c1092612cc21a843b022a10644a84115822a2552259c411086a10ec4aa843512ce10d44b688b504261f7c1438333001e159c48943358a0a12ac26886b1066905d60ba868884d7119459d4041889201020f6c26b06660d7c0f68194892710d44914411882211f6009892c845f08bc168445d8a3618f42f9421d86ae039c2f9821d0a35104600984ec879b2c4420c8ada867f104429042cd816a196432942af85860f0c157833f079a0b32227c4210c8e109e0a184e10ab1108612b869c8823106427843f98be60e7c33d43bb878e155c05a84010ca50ea621a869e87430364059439380b629621c0c1690701094e1dd8252870b0ea45e7434180b6296a18dc05b14bd0b9e21d805a85a3082410b8558854b0d8c3108426853f0e8422e4299887210d44e8427b883a141c14f861c84bb181c22e424386c20a62107c4330332090a0e1c2c7084106a605a80c505a1043621f845c81a3105420683c88107030c114405b8386145c08684bd04ba070c041810d0926034402d83c3047611341c9813906821af40d484db041d03460418493021a03444ef813913da261c2b8820f801617d20dac3c3065e0cc41c9838507f218d2068c083038603420d4c44f06de08a41e1815505b61414137802d05620c4430d40958786031410780b50cb2025410882ae821b020c0e1810d149506361b78210821b2784068c3c300b208a2041c08303860344000851281a3000449540838386020c28b409d854a1872042c1a90451020e0e18083013a278407b89e7122e034400588890512261c4ee835f086e053c04240d18016261c4ef807913b902760418009122d0216086847d13d5020e0e18085149629944498289125e00244ca835f04d614ac19985c50b0a23340628073013a020c068827b0b8a17544668323074e09fa042c1c309260214498892b121210dc440828904d60ccc49a88ad018a17cc0398543035a2e9c1d3840d0ca5021620184b301260b9c00586bd06be10dc0428899111e225414c814f095a225c21f80c30a0a063420885c306350216049800b0d7a0d7c21b828904d614ac19985c50b0a137406285f300e606a404e8389146a14040428a83036a10fc20844dd91b2231446a8615053216fc46b42e78966024c4c8835f001628ac1738a551192293c27e80c5175a06a42a044b38966002c26e8a3f1462265c06a857114ed137626e80d50be9137626e88911132223c2b8888289bb137414480c509c6263c5238a29086e09ac1af84db029e290c199810d148a01cc2f981b5087e129c28284df09ed138e14486bd00f209ac2958a37066617140fd85f316ca2daa26ec8c7117201e4462429383f60a4a259c4dd01aa12ca26ec9911472295c2b884b3801628aa249c00904bb144c49581c384ba070c534437982d60e141fe80b485931a2402184f884bb070c12e849303ee28f212ec37903860b24517825d132a15c42778a6e84bb070c12e4379838629941bc81c3145e299c0a7825d132a06dc1af810d08620a1c0738a6a89271ab40e18a6686f3070c164c00b125d0976004892e8387070c53c82c906f1094e13785ca8387124c0e1825d04a6124c20c85eb119e23640fd849b11ae0d7414988b9001222b2249c25d075a124c53888d10fbe084c19982870ace003c4cc4493875a0974225843104260a1c3ef833314e6159c007899c889710c446a43ad8cde05a414d83ad0cad097e285861c84a7094c52088c705860aec302425d84ba097c164c2bb0586234a12fc25d04be0aec16188c484bf097412f80d505760b0c46c425f829e035412e825304be07ec15d849b058615b40dc88d684bf0aec16188c684bb112c16480d504be09745d942b58cde05a414d82b9005a0eb41b8832884bb094c12e8571056a0024185425f93d6011c46a425d948610c4520411587860452129c25d09ba12cc12f816d04a627ac27180090926084c3ef8287066610c42b3899889c710c449944dd81260974023849b0927235421888d084bb0974249800b122d124e12e81f7089607dc24980d50591124e26e8a8513ba136c249891684bb011c12e800b1159137626e8a7c84bb07dc049844b03ee0974542830b00120ad426d82c8856b15bc4cc425d89c629f2023c2c30b9e0ad41098055008e0a6c175825c89c707dc26ec43115050bae175868a89b70d8c14c40558586031402a83190181070e1ab87de831b070c0c6447d836a19aa225ca7906f310c4540437385862d82164c4e31465032e16480ca86db0b1c18143658362163217dc435154d05f61f7817c833f10dc21d8a6a813f003404f418d833e0632173ca5114ae0a644c842e3886a2a32125c887086622120c4c433151105060938100813f0044125809f0312112c00e83730b31027e04f8141123a10cc49142938a7e137212cc9a90862)) (q (ReplayFast.packedGroup 6 0x86c05d832b045a075c028404780360d1c5b082730622011c03b8107059e0f9c0448069011e01ca056c49d161d02364928431124501de1a382b90d6616f403b82b51751011e1e5802b805619cc00d402b80361064045802b011a0d1c0568009008e093c22e80f6811319bc5b08311011102b600d82390cde0a6c1a3827502d200ac046809f01a60594044408d868e0ae400486b30002011c1b98077849e16f406781ef00ed022e20f801a81132d8417e83288057006c20c810700d20ad40154069868e1434027c09f0029011e20c8347044214445d3402b86a2032200fcacb1652228c58789c506be007a00dc02b01f6023400d402b80d2099c027802b0546173c073843911fd00ae027808900d200ac133804706ae039c24d87df050e23e443f811b11da05dc2458900808f013c034804704cd0226034826703ee10d4023c43911fe011c209406981120a8c073806881130224015826700d2039c24d8287086a2c9458788a315962cac08d848a811307dc034c35104cd013e21a826680570a54073802b029a059c07c828501ea07d4264860680570a540738011000e0034083802b009e104407b404f80660d4c14a80e70ab6001c00680d3059e195418980f501160aa40e681f50a1213a42c480bf092a11a2015c03306a60d3414a80e70ab61104003800d0056091c12b824f033a13f40a9814303ea0c4c078853b038e0b3c34482df041603d40c7842d0d5500ae2ad8441000e013c2f6802b08d20e4418980f501160aa42c481cd0929013e2208007052a07d41c7867c805711042f6836b08d20b7c07a401f836e007c2d685d302fe132c0f8401b80d2013c015801b01122cd456789cb0ae22cbc2b488f8811302240ab80ad02ee07ec0c081dd118615a416184dd139d07760388047077a101447e417791ca011c4fe40ad80e2252c14b81fb0159055e4ea835f09060b0c4814089963a26fc5648571162e257c35c88ec80d300244b6804f001201c4015801b12be01a419b8089052e02b6092815712f20524232843d05d2154424c40898012252a034c00900e2011c1de80dd043602d405d82490a7201bc2dc8069054e09cc080809b050e04641ad837b015a25e40dc894a80e30774138827505360c0a027c967005600245928a1511ea04b400080c5175a064c0d786a30cbe146c06f833309f202d40fc83a717062b2a015c107011200ac096804f00121292027c107011200ac0968667085a06940818105009e14e41ee807117590226099812d034a02245d68539018a2852044c00912cd006e08380890035055e353812481130aec1f8401b8022041c14a80e7057600cc1a9855b001a04b40bb801b059e034c1c88313079203d404584e90b1202fc2348495092e124419d80bb1429006e003812d00660d345d38353001a0a4417081d106d6197c07a855505de0fcc20082e508d2055c35a8089003613ac11e42bb801a198c253426781920234006826714ba016c20281ff03ba0ef44f44267811a299a0edc0091331023604681da8057198c0d2802b0205023611182bb011a099c22b812d001200042528487086227342b88b370d7223ea133c12d00120004252800d04460d8c218844b09a207ec0c084df117a099c1d384051209137e2b482c313ae13761af848289a327042b88b1f0d7223ba225c8e7008e27fa1b1c12d094a088c1b184311646276c22588a6894b06945d685390586061c2168664891325f42b488b687e3088c14283f0811b088c15d8431116e011c492407180e202340c5444b86be06dc00f85ad0ba6130c5c784a4868310c44b042bb89120d0422582bb01ee134426cc43111ed1346000812d018a2eb40c981af0d46197c28d80df066613e405a81f9074e10c45c18acc889704b40d28133175a14e406280f68683002415dc43112d1076e064812703b6002422582bb14ee0d0452d861709b229d215dc0c90012039c14383570fbe0aec0ee88cb00b610141d383bd0a86261a225c1db024e0324299805b0d72112a0edc1270d5a076c064849b09a229d452d800909b3039c14381f7132e28fc182c1fb06091346073828706ae03245368a590af60d742e2800903ee26543608a3c83b729dc531849b01ce0a1c1ab80c9150e15ec1ae85c5001207dc4cf86c1148d049e00680c88057049c0158212824f049c0d281050a720f740a280710316091405281da893b10c458842bd857a09c413a835305390af616082bd053a1272253c223025a00cc2ad84a7069a0af400e838f05c9129e1e58223025a00cc2ad801103ea0d4c18982cf02ee06940828039175912262188b2688af10c459c43cb8bde0f2c01b851c84470d5c0738591057606c422b822309b10fc60968441052a00cc2ad8177069a00741f8448788622b421fec431138d0d8e2188ad8850b00cc1a9814d02ce0d8a13fc1010252191a0bbc12d0882001c14a80330ab60044073834d06a62e9c0ec84bb03ea0e3c044831308be186c24482cf05c205dc16f848703a20a14013813507fa08f413f801a84f710fc13d425f883a097a11ac4a704690c2e1e0830a8197105c06544b38ac2145a0e6c041039905860968160895b1284518411581f60452250c00b0081124e2558b888193032418582bb125e0b0c456428388160a0a23ec46705b1113e01983530ab6035c0fa84a1059d1046062844e86c7) (q (ReplayFast.packedGroup 6 0x3dc266800d01ea182c1ff825508a103d62198574813b03642c8812f015a01e406c802b0036027407b84c7001a1b1c0be85c90866092c0ca89be81af05bc0a2824f01e9027606c81b1015a00ac004801101ee18e406b8147085a027207bc1b107c1036600d852300360364000859881b303dc06c80ad0056006c0a9807d03f62c2c2188b0480fb04d400d81250292053c2cc857f036e123c09e812d004e055c2188aff00fa281a0abcb07141201f60ff82ed01be01f20a9c01b0b6503de00d80090b31036600d8523015a01e407880090bb502b6056801901b202b4096802b036216dc09a801b01ee03142f98137175a0d541e4800905050366056859116f206c409685b7116605bc1ee80f501b203da09dc43708ed04de0628321080d04d60d7813f020903ee2f9867b018a04b42db81df01be2eb4054835907ae02d207ac7ef0cd1022e34d81b70d3100ae0158139011502461a4868e811700ac05684b5069201645bc85910362179426a851f08a610ba026c01b0a4500ae01580f50116013400d84330a46024456540f58116013426640eb95760074560408b8116013400d802b1576148c048cb790b2206c407a408b809a00ac00d8944809b013404580910866177c23e8b248123006c5748a050122254a045c04d0116006c0758467001a0b642cc40eb81f6001c09680eb01ee03145d681b10bc503ae00d89b3036e04d4578817d06c217642ff831f07c6139419980ea826b006c1f180f70b2206c407185be81f7006c07d800d115e01e445440fb801a22ca07cc1df0201022e008804c80d71454191404d809a16440458b79036201ac07ac4a908ce2f8c22984d509a60d3c23f822680d71644094812f036212a409683d301ee01ac06c8ba701c601d206cc0d90aca0e82071c12f025a2ec45d6867b0a7102860dc813706ba0ccc178409d837204dc1ae817d066617fc178408b809a16440d884a90036022c04e84670ae62f8c071845309aa0ccc05080f501ae04dc34a40f58036247204ec01b013a028631c894e81171644094812f036212a4096843f0b7e1414045834f027614d42a3802709e6073c32e83830141027602685730139035e2198978813b01342c8812f025204640d8812d0036022c4b2895112d604dc134848a811712a421f85bf0a0a0d3c29a80270a9616ec279837d0139013600d804d0115018e0198630809b01342ef8062809b018c02680d7087a17042318147086e102206bc5e300c7013400d80f5087a03c406b801b00c6162c0dc813706ba05f42e485d90bfe15ec13e832309ce13941c582f907d20f3c2af84c510522f3a031c12d01f2018c22284a300d603da07cc547095e118c2bb83db0209018e096822d02c2018c34b810081af170407d404d81e203e402680d7086e2c5206bc04d01ae01e40048437138101360bd801b020e2b8456e814f15b6119c314800915ca09040ec89b103720d845008687009a155a07cc0f101f204d20a3c17d0b0d04d609a85df0036178c03c80090afd04d600d80f501e603ee00d84670012145431d8b9707de05f426189bc81f310fc2e085e3087e170407940f58af22bd2079c01b07c503c600d859881c7119c1e3858f0aae0c0417b8401081606a206bc437162102b600d8612811700cc023c63115c500ce21b843115bd007e09681df04fd006e00d86710066007c00d80d5021603240068a588067006c02382b708ce00cc015801f01f2238a038c3bf01c602d2023c01b017600ac5db803380e2011c00d80bb0066051c0454033852a11040968033069a0e3c0038011174e156c0fa831306060d4c0e8861b0756197c23182df0a9a03d41878135045a140a045c071003602ec02381f50ab6113c3498011088e123a038c01b0176007c05680710816022c067c34112bd011e00d80f30036011c05d80ad087e035c13d812d095e001c019801105220b841a98ba703a20dac2a4865f01ea13ec1f9822b0bcd02b600d80bb003e02b2039c14f12dd011e459801b0176007c00680ac803f011c00f801b021603540ac40478036011c0398467030e0b04038808b881a094a039c01b017600ac5db801f808e007c039801b01aa03dc044c0c50b0601a41818455038d01ce00f801b056e006c023801f01ee0024062858300d20004181807680d30b1c326401f8036042c00f80bb0381007e00f801b01aa042c5d7401f8036011c03482dd019e007c14b826c803f006c07988f3008e0024000817b04ee136400f4069803614bc0448069052e022a034c2a100e5011e083801b02160324023827700d204b41e5827f002a034e09e81df00d6036c27c40698036042c06480bb00d2006c08580c9005602ec21140698036034c08580c9078a0a5c03440d3803610fc2e088b2819f2c9c2188b24808f006c023810b019200ac48d40bb89520d5c2cb80e6808f006c08580c90112011a045c60f00e5022600d843f0b8203da039ca21052e286a034c981086225e2023c927052e2482015c4b70ccd006e00d83470056011c0348009000201cc03bc51b0d4617ca039c01b16c201cc023406980360d1c1398b610622011c1c0810700d20dc419483b900e70b0c07b406796c204140ae8b68808f006c0158b61068e09cc11c8311008e022c0b4816d08561064033807300ee03da039c34704e62d841888163001202f40e380e10772) (ReplayFast.packedGroup 6 0x2ab4260810701e5043607980a1021a00244d4811515320004006889b15420a242a18663074e238408c89f6822b028400489a9001a2a841af848305862382086cab501422adc00489a906c227dc1498a9101d62382082c105155d041e1b988e0820b10d451a40f381e6041205ccaa7032e2a9c04c80b8820b2aa42188aa681e703cc17d8a2e81e7026417a40eb818a0694081867b020a07cc0ef82010466062a05cc431155102ce05c81ed016503662198a9c81af016c51640bb883a0e3c0af40a181e6035c35480c9013302ec1114097818a17cc33d839f06b2102c20b83b3012e021c329401d829a0074075407d8862004c04c80a0806b00d403e80d9002501f601a807d01db041c020407d80fa043201ac11d097201040cd81150886048c5dc829f024a057c18b85e101da04040d080350b0104961cb814b071d045608a811d81e2043208ac0190081026607d8090802725a40098971075a1662009c115130603dc2338943008208344c0811d122a110c091801316fe040c4b0894d032602640dd8530823b03dc0924115822a245408e802b024b003c4a1411d8b32128400d8942822b045406488b70056250c2cc800500aa249208ac599022a250c02985710911046609a8136821b035c20c80f282130fec06440d781ae250207dc0fb008219c4002800f0bb9041e0cd81cb08f214a423740fb81ee03ec4a184d7127d03ee25a816d01ee10dc49d40f78056042c06440f583de2ef206ac02b01a903ce1f2894081e305ec02940eb83ea0b941e8825706720e3a071ca9d08622a82038c9a3001a242a00fc0c500e2007a06cc34908da0cd206bc431128502fe21c8435155d02b621a8a9c80af0b1c016405380ae10ec029801b001a02b202bc0530056049a029c057087600ac02b80530c6d02be062809507860b32029c057087600ac057805300ad02be02b843b005602bc02b805b08ca083c2f840af80ae10ec05740bd8086017c32280b4815f00ac25e805780ae006c056c02b0d5d028621a80c880fb00ac21c80c880af015c03e809d8036166a03ec0570056006c51c405780fa006c02b84f102f202741ba80a10012042c2b085630b62090c23a40a1805609e4114409d82f2081c1ba800900560004259814f0a5a046c2a285a30b3e171c2eb823f090a16c408d84350872042c1af810905ae0b5429581f1064611d440f828b0709015e00d802b0116015c232820f0d75015e0158a4a809313f425883c300ae0e1c062823b080e0dbc01380b506ce0174024804b042202ba045c05b149101f600d807d005606141bf407d805608a203ac2db078601d4102826f056101d61e18205031901ce5ec818a80df0ff44e2406b886226fa031c42904b9015e25c81c900ad016601381df0281015e1008190809b1194249403986ee12ac11a8330805700e40b1802b0072016402b804d000203c202cc04d000200e403580f080af04d402c81e5069206c42e8404d807201bc330804d007200ac00d805700de1984031807309fe01f4079407380ae01bc01c86610056018c09a8137078603ca031c057007201bc330815280af028401c809f00360024330806300720284004866100ae178c21b8039005601cc04e888d0512289c5128305131901ce219843704d6176c2b8813a80df00240504057807200ac03980750072028400480bd00e610dc037809d0116178c01c809d025a05541e182f30bd21014137833d06560e5c02b84590d26123a037c039001202f4039801b0bc610b4004812d013e0f0c0da836f17360cbc1b3826f005a0ac41898311021a04a407181af00de009c06f80b48143006c01580390b3202461a48b790b22016404884ab0bca08940f2409d896202fa03ac135026e0f0c2f140738cc20d240d88623011e01d2035c1b10a72024201cc09d003600e4006895300e602b404e8039001a006c015801d0cc602844ae890d12b6090c4ab4039813a01cc0d280ad0056006c0358afd15ba254c00489b50cc62bec26d803915ed01ae0398133015a01cc04e8663034a00ac00d80a100d62b9c4d88ae504862b8401c894e80d70284039866301b202b4039809d003600640d2812d04b604145d681190b16035c0ae857f0b4e06f42d182d30bae0ac41d3806a81af01cc0d2810504b6006400d80fb01ad03660838014814301cc00d80090032166201cc4650071027603981a5020a02740048001025a2eb400c801b0a7203ec1a5409d80e600640784039800200240968105175a08940ff82ed087a00e43624073815a0274039801b157a00ac57e81fb014200244da81b70ae22f542b68af70b5e0524232840505da18341d385190a7a0c3a050c01b12a501ce04e80a100e600344a44073813a02b4050800d003a01cc01580d9036204740fd897281b3003406c40a18142000405085ab013a036621b89708143027405080d908662c4a06cc0090056177c2c8811901ee10cc4e588a504aa2cca050c695013b02b406c809d0b220464015801b01422b1c4a28009135603dc56285a704860d845cb8ac101d6119431d8ab88143164408c81b10056006c092800901ee04bc00681b90d0a16845b2818302fa17fc07a842d01421692097c9bd08d62c32092c10712ba07ec09283f5003a119430b894f028e256a07ac685028e16844d885a503d1027606c8591013a04bc2c881190056)))) (q (q (ReplayFast.packedGroup 6 0x2d40188003004a009c01480370a3600ee0f7814a806f001c25080c906ae02fa018c003011e17dc34485f30cf60fe41ef8125005a038406e806504ae2e9a014c025000e12840848027818a02d400180430d11009606280b500061a2402180f6804700041ca401f81e6014c5c18964802f091c1228007008200fc0d980b08007001c5df803f018a005c00180b3043208241dd8003018a005c01f8007094202cc10c820901ee03ca001c0170006007c011849f0049008e00386a5000e000c014801f01ba005c01f80c50366009c32581410046032c02b402381ba084400380c9094200fc011802d07b200c409b4023800e03242508417004600c607b83fa8047010401f80228053007c012c0870cf5008e1e48136803f005c00384a1007e13e410c820901ee031405a83c701e5005e004801f043e0004003803f018a008c27c82d10b06005c034821d0606117200bc0c5004602d4000803f09f20b441da83c70082007c0148001083a017c051803d06b20c240d6801700a1008e00080c5004601cc021803c8047038402080070942000400f83eb001a031401180e9005a01a402f8359007a133c1f6807e804700940118001003e1074014c007007e031404984e1043a0512012c0e10082001c01f801f043e000406281370792010c01e810f0422024c270834f035a05cc28d8029074a0bfa00fc001000e03140048bad04ae093c0a14007803e001c015800b01e5007e00380c5004a0ef400f82bf0c99007e00f8025800e00fc06280b50232008e0258556803f001c005800100560ecc03b802d07f206c400ac10d002310dc2fd4007808200fc0628055003e001c01d803d027e04dc1ec8015059600441de828f042202c405580fd0062146a00ac3d9081e0afc1e44011818a001c01e803f003e00ec09f813707b204f402a82cb077a08441cc80110152021433d84f9054e026a008c0c5000e00f402a803b007e007c09f813707b20b2c00880150092091c1198bad046e056a008c0c5000e00f401f801f007604fc09b83bd042201042e68011088216d41b44007803e0154020803f018a008c18a803716f204641ec80b1035e0184012800700220162030c023003e00fc08c83d9062a01541654025804600dc5bc8315003e0154020803f018a025c0d78025001e001402cc04904920192012c023006e0c540128003014d00960118037012a0052011c02b0282008c032840f083a016400780a0804700fc00f85f7027e04dc0a08055008203140038003000a0a3c0308021004a008c024811d0a3602041ac839d02d61034068806309ea08c410a4063897602e403182b281730ab45c482f6803f007c057c0050056028204ac0230201007e02a80c5003e02bc20a841d0182025432983c7059502be00f8059012b0254069827e814f17f40804095814e06ac33d405980aa010406280a30ca60f5c1ac81b10b2219ec0f98bac80ab031409a805500b2032c03b840d077e101c05a820301ba03d433d81ab03be009c0ba80f880ef031404a8303005a146c0548076812b0b1c18c803c80b304d409580590406101c1da83bf053a09cc1b6827080ab04d401f8137012a01541de82bc812b00fc09a804102760824062822d046600ac0ad80f28103102c1eb865280ff0c4c2304073882a0f7c0514031806e01fc0184041807e03140208139078602bc04a8407016a00041174041818a01cc1a1833d008202f404080df007600240008349007e0314049812d03bd024e2108426810303140398343067a010405e803d0012000401f84f90c1202d41cd8051045a0b42020c04100ba0202042c08701b6098c33d408180e60d241a382288083003c002808100e60d2419e8343068e03141418653005a0c9c04780410109023e34483150bed01060208449007e031409f8049048e08cc0a883d5175902162348bb880e717cc28d81ef018a01cc34485f702960c5405a83b9075e00b428882ca80e717cc28d81ef018a01cc042800b00120e241f5832d005215f2042c0730be6146c0f780c5010a010400780fd03be0cb411982370856045a042c073007e17cc10f851b013e0054047862300ba1172039c59d007e17cc10f80c5000a000400180490492050c02ec02b0171012610480b2807f05ec0998149007e0f0c024844c807f04cc02e803f048a093c0d180c703fa0334043807280bb04cc0bd814902f6014c09980850142031405a83b301260004004805d0cf62eb405881eb0cd5017627c8201018a02d4063819d004e05042a7805d0b9a1a5c02840b18be60c1c33d4085818a02142f9867b073e02c404b835900860b1401e40b1849a02c40a3408581d602120a5c087018a1a240928043091a2e9c124856a8293014c0794147880e07f4075803f0266051c006840507f6035a0a3c40703fa03ac01f8133021100fe09980eb018a006c07982c3007d05161658140807f00fc0a0814281d303a400080a28283031401e81710bed04ee062840709f20fdc1e4841507ae0f6428d803d010e0084051413381d61282024c33d018a027c1e180af012a08ec0248378825f0024050412988620432092c0210d11029622e80c50be6146c1228217093e0294059411d818a08cc0e981eb03ce19ea08ac437021b043426040f581ea2e9a086c105156623842b480f2820b0414260810d01e60adc470410d821a) (ReplayFast.packedGroup 6 0x9c01484bf0046009c00584cc8053008c00f8027005210645448091094100a601180270a4600d401484a0806b007c01180271775007e011802700a500660118027003e016c01a809d006a008c00f805b0032009c1714035803203c400f8023006a00f61fd805a806b03c4011801f00b6106400c80be803f058c01580190046009c54681890046009c015803d151a106402240198032009400f82390046009c00584cd0069009630884a08033010400c40238046009402b8025013e1284007802900021092011c025013e008c020800f000208e455c809f0c15008e01284a10246164400fc4a10246110c00f802301fe079c14f805500a20f4200cc0190941015614f805508bd00660918019003e040202bc46f04c201362a984a0804b027c0128a9f0056015c18d4025813e013402c802b00ae2974219802480b3106404f8048809b0134015809f00ae18cc012404d813e2a74022c431020900f60298a8e8073058c2504027807201ac01c8265004e00f401380f280730004004804500b6009c000804d021601641fa895d03f60a34292803912b5016620c830a809b009c05040458056009c0978000805f00240004027801e000601384a1008a002c0008239024606fc0e281110b310006013802f00020134013800b00fa25e2026c1bb0942110c0918103032605fc2d68b4b0bf206ec1524045804e00fe00588b311561acc2ca402f804e002c04f88b1004e027c0058003123d00a620c8239003e06fa013c0010052009c017805701aa00ac04f80c914c600fc18d84050786278a017c0270036009c01480d5000206dc015817b005e011427f856d0452053c02684b2808b00ac0aa83c300860114114803f033211942b0404581aa11d2021c0c9080a016a017c027005200ac21d805b08ca044a013c027005200bc01ec03d0a1e010a013c027008a00a2013c02711b600be0138029083200bc083402780520dcc01380590006017c086804d0502016a02fc373000610dc4f7405982720dcc0488014804f027c0148027013e2372014c0590052027c54e843300422a4a02cc02900560162027c02b002900a602e80f30052017c0cf801b149500a6000841900ca016c21d8069007e2bb2000c001005201744ca8439087601dc4e340298002002c48840018052131c0004045886e0112000c0610052000402740618052243425080010d660ae41a3806706e61a8c2de4029801601c4015806100de00a44dd8439132100a60148405076e07fc0b480ee80e3018412c402980c200a4037c265022a00ac1864029805226841b988ba805300a4015805b00c210e44dd8373117901860148419009a01844d0802b0b62016a035c02b05cd018609c804d005210ec048805a805300a4038809f0016243a014c09f00c2270420c89b1063a00a2030c09f00d50006030807500020194037400180f600041e5804d0afd01ee03d804d061901ee20c80010532032203ac075133610ec21c89b90832275a03ac02b000a269a030c07500c200ac002807080c301d418e8061018501de20c89b2807b04e401e4075800202bc23d805b0876243420c83c080c3027c030407396c20d1c0b4815d0145009604f831d004a006c524406d8866076a032c41900c60192034ca4b02162bca032c4710c05018e2b9809080c310e421d89c1083226c201ac0351289017e00d848080b3027c52c843908760f3202bc09f067d015618b83d0803f007c0918443053e18bc05d858080a310741c7401f803e078c317815e8097000c46d404981b22a4a022c04d0219010e04f83fb0022035c048810c803f0484221801e807b186401e8a9a8083002c076403f8ae2014a01ec03d013202da01ecab1086a28da01dc00313e900de2508a2c806310d446f402f8862237a016c02f03a900a6015843b0185009e0138a2d153a27c449e81290786101454f8009134604e45528019095601d4545833115460d6c149402793e20abc2784025895a027c5164023823e0402010c4190251007e0f1845a802f2aac003c43101320432001c03f00061a240478025002e001c33d8031024a13e41288065003e091c011401f800e000c33d81250d120314018808f007e009427c825100ca00241684007802e0094001808f0bee1a2401f802907b200b41fb84f90cee0ec41248007024a008c0324007818a009401f80290006023c00b85f707b200b41fb84f9076208cc12480070cee085c0d981f9077a1a240728041074e064c250851b06660d5c267801f001a000435b813108be026c250843d072610ec54a889f0236014c03d8b831369007e0208003002e17dc014808f07b200b41fb84f9000e146c1de833303f20e9c0c984a1003d005e01280030bee001c020803f082a10341fc802901a20b0c013802109f200dc28d834f0c9e005c3218646806f008427c800300760fe2010c027004a000c1fc8689000e00fc33b8217076206cc124834f0c8e008428d4027804a000c1fc8029000e00fc01382c90a3619dc10b834f036500a6012803f080e085c09b4027874a0e8c1fc806d0082001c01f8003082a00942fb86890b9a034415582c9008a085c1d8845d04620d14187825e804b000c04785f7004a0f641e382cb0112000c04785f7004a0f641df802d000e00fc01383030a360294054821c804f000c2fb8025078e023c2934025818a)) (q (ReplayFast.packedGroup 4 0xac0058009134a26241758431001e0432009c015001a0264005800d00560434218800d0056002c46f400d81920054005801b001a035c00980150036002c07940138d722312000c0010056005c005c00b004a02340018013086222d200ac019002a002c09185910b31005600e80190056005200ec019086600ac01d802b0866237a00cc019094211ca00cc001080600640298a4b01aa295c0fd8127000e022c0218465074e2e1c0418a548033014c25e807900da0322008c03100060e32003c0110036001c27885368023001c01b84a10159003e0e181e0800f00ac007800713e1003e007802b0006004400c8048801f003c00cc02b000f002c003400f8056038a003c007001e00cc0918591008d003e0078bb5005a033a003c0d91526001c54e401186ae0d92002c285052a039c00e40018002001421c83250025001600080c90056001400883ad01e500460158010802b012c4f74011800a00440318014800300640028001005e0082000c0090002014a00cc4b902da06141148185009e001601c84a10032001401f800f037e000400180730a45006603180118032007c2378261009a007c078801f0046043433980108047006400f8261004610640d3803c803f008c00f80270052002c010402981f600a2010ca8d00420622014c01f0046) (q (ReplayFast.packedGroup 1 0x1e00d800580160044000c00d00160174000800500290006006802b0016028400380130012005400687df04260ccc14385670001002600a800d0fbe) (ReplayFast.packedGroup 0 0x30002001400d83a88007000400380030835))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20347 : (runProg 6 (evenMask 217) (s20347,get4 s20347 0) p20347).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h5 h21 h50 h66 h67 h74 h85 h116 h118
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u9 := (R u5 (R u1 Z12 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u6 := (R u21 (R u5 (R u1 Z200 1) 5) 21)
  have u7 := (R u21 (R u5 (R u1 Z206 1) 5) 21)
  have u13 := (R u21 (R u5 (R u1 Z211 1) 5) 21)
  have u37 := (R u21 (R u5 (R u1 Z213 1) 5) 21)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s20347 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z6436,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1504,(R Z7444 u13 13),Z1504,Z1504⟩,(R u112 Z2436 112),Z3859⟩,⟨⟨Z531,(R Z6734 u7 7),Z531,Z531⟩,⟨(R u67 Z1800 67),Z7561,(R u67 Z1800 67),(R u67 Z1800 67)⟩,Z2797,Z5505⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z7029 u6 6) u118 118),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u48 Z2045 48),(R Z7760 u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z3077 u52 52),Z5747⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7170 u7 7),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,Z2238,Z3397,(R Z6094 u6 6)⟩⟩,⟨⟨⟨(R u67 Z172 67),(R Z6550 u118 118),(R u67 Z172 67),(R u67 Z172 67)⟩,⟨(R u96 Z1557 96),(R (R Z7481 u13 13) u118 118),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2483 112),Z4903⟩,⟨⟨Z590,(R Z6843 u118 118),Z590,Z590⟩,⟨Z1859,Z7602,Z1859,Z1859⟩,(R u116 Z2872 116),Z5573⟩,⟨⟨Z1017,(R (R Z7075 u7 7) u13 13),Z1017,Z1017⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7792,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3140,Z5832⟩,⟨⟨Z1338,Z7322,Z1338,Z1338⟩,(R u112 Z2285 112),Z3503,(R Z6158 u7 7)⟩⟩,⟨⟨⟨(R Z299 u66 66),Z6594,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1633 32),(R Z7517 u118 118),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u116 (R u113 Z2604 113) 116),Z5196⟩,⟨⟨(R (R Z695 u6 6) u13 13),(R (R Z6939 u6 6) u13 13),(R (R Z695 u6 6) u13 13),(R (R Z695 u6 6) u13 13)⟩,⟨Z1955,Z7693,Z1955,Z1955⟩,Z2958,Z5657⟩,⟨⟨(R Z1142 u85 85),(R (R Z7102 u7 7) u118 118),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2168,Z3223,Z5870⟩,⟨⟨Z1388,Z7367,Z1388,Z1388⟩,Z2338,Z3616,Z6286⟩⟩,⟨⟨⟨Z392,Z6648,Z392,Z392⟩,⟨(R u96 Z1657 96),Z7536,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u116 (R Z2680 u114 114) 116),Z5414⟩,⟨⟨Z765,(R Z6968 u6 6),Z765,Z765⟩,⟨Z2010,Z7737,Z2010,Z2010⟩,Z3009,Z5703⟩,⟨⟨(R u32 Z1215 32),(R Z7142 u7 7),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2205,(R u48 (R u32 Z3280 32) 48),Z6022⟩,⟨⟨(R u32 Z1426 32),(R Z7401 u13 13),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2386 112),Z3756,Z6364⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z6448,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R Z1514 u85 85),(R Z7450 u13 13),(R Z1514 u85 85),(R Z1514 u85 85)⟩,(R u48 Z2471 48),Z3863⟩,⟨⟨Z544,(R Z6779 u13 13),Z544,Z544⟩,⟨Z1822,Z7578,Z1822,Z1822⟩,Z2817,Z5529⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z7054 u7 7),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u112 Z2058 112),Z7766,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u116 Z3087 116),Z5785⟩,⟨⟨Z1293,(R Z7294 u13 13),Z1293,Z1293⟩,(R u48 Z2248 48),Z3433,(R Z6116 u7 7)⟩⟩,⟨⟨⟨(R u67 Z176 67),Z6557,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R u32 Z1578 32),Z7490,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u113 Z2511 113),Z4996⟩,⟨⟨(R u74 Z595 74),(R (R Z6885 u6 6) u7 7),(R u74 Z595 74),(R u74 Z595 74)⟩,⟨Z1900,(R Z7609 u37 37),Z1900,Z1900⟩,(R u113 Z2924 113),Z5579⟩,⟨⟨(R u116 Z1028 116),(R Z7084 u7 7),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z2130 u97 97),(R (R Z7809 u37 37) u118 118),(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3154,Z5837⟩,⟨⟨(R u74 Z1343 74),Z7329,(R u74 Z1343 74),(R u74 Z1343 74)⟩,Z2301,Z3519,(R Z6168 u7 7)⟩⟩,⟨⟨⟨(R u67 Z343 67),(R Z6604 u37 37),(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u96 Z1645 96),Z7522,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2614 113),Z5266⟩,⟨⟨(R u74 Z704 74),(R Z6949 u6 6),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1968,(R Z7700 u118 118),Z1968,Z1968⟩,Z2965,Z5671⟩,⟨⟨Z1148,(R Z7121 u7 7),Z1148,Z1148⟩,(R u74 Z2172 74),Z3249,Z5938⟩,⟨⟨Z1399,(R Z7375 u37 37),Z1399,Z1399⟩,Z2342,Z3651,(R Z6300 u13 13)⟩⟩,⟨⟨⟨(R u74 Z497 74),(R Z6678 u118 118),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u50 Z1726 50),(R Z7542 u37 37),(R u50 Z1726 50),(R u50 Z1726 50)⟩,(R (R Z2731 u85 85) u118 118),Z5430⟩,⟨⟨Z775,(R (R Z6996 u6 6) u118 118),Z775,Z775⟩,⟨Z2017,(R Z7741 u37 37),Z2017,Z2017⟩,Z3028,Z5707⟩,⟨⟨(R u96 Z1229 96),(R (R Z7149 u7 7) u37 37),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2219,(R u112 (R u96 Z3309 96) 112),(R (R Z6042 u6 6) u13 13)⟩,⟨⟨(R u96 Z1444 96),(R (R Z7406 u13 13) u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2403 48),Z3821,Z6392⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R Z6516 u118 118),(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨(R u32 Z1532 32),(R Z7459 u13 13),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2475 112),Z3875⟩,⟨⟨Z548,Z6795,Z548,Z548⟩,⟨Z1845,Z7585,Z1845,Z1845⟩,Z2835,Z5537⟩,⟨⟨(R u67 Z968 67),(R (R Z7060 u7 7) u37 37),(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u112 Z2067 112),(R Z7773 u37 37),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3108,Z5809⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z7310,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,(R u48 Z2261 48),Z3451,(R Z6132 u7 7)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z6564,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1602 96),Z7494,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u50 (R u49 Z2527 49) 50),Z5043⟩,⟨⟨Z660,(R (R Z6892 u6 6) u7 7),Z660,Z660⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7626 u118 118),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u113 Z2933 113),Z5583⟩,⟨⟨Z1036,(R Z7088 u7 7),Z1036,Z1036⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7824 u118 118),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3163,Z5858⟩,⟨⟨(R u74 Z1353 74),Z7353,(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2329,Z3559,Z6258⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z6618 u37 37),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1649 96),Z7527,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u116 Z2662 116),Z5309⟩,⟨⟨Z724,(R (R Z6954 u6 6) u118 118),Z724,Z724⟩,⟨(R Z1976 u118 118),Z7715,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R Z2993 u114 114),Z5683⟩,⟨⟨Z1192,(R (R Z7129 u7 7) u37 37),Z1192,Z1192⟩,Z2179,Z3254,Z5968⟩,⟨⟨Z1406,(R Z7389 u118 118),Z1406,Z1406⟩,(R u48 Z2360 48),Z3680,(R Z6322 u13 13)⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z6692,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z7547 u118 118),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,Z2749,Z5462⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7007 u6 6),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2021,(R Z7746 u37 37),Z2021,Z2021⟩,Z3046,Z5728⟩,⟨⟨(R u96 Z1241 96),(R Z7155 u7 7),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2228,Z3328,(R Z6066 u6 6)⟩,⟨⟨(R u96 Z1452 96),(R Z7414 u13 13),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2428 112),Z3828,Z6408⟩⟩⟩,⟨⟨⟨⟨Z158,Z6532,Z158,Z158⟩,⟨(R u96 Z1547 96),(R (R Z7466 u13 13) u37 37),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2479 112),Z4843⟩,⟨⟨(R u67 Z558 67),Z6805,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u116 Z1854 116),Z7594,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2839,Z5541⟩,⟨⟨Z989,(R (R Z7069 u7 7) u13 13),Z989,Z989⟩,⟨(R u112 Z2074 112),(R Z7788 u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R (R Z3131 u53 53) u57 57),Z5825⟩,⟨⟨(R Z1333 u10 10),(R Z7315 u118 118),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u112 Z2275 112),Z3462,(R Z6144 u7 7)⟩⟩,⟨⟨⟨Z293,(R Z6584 u118 118),Z293,Z293⟩,⟨(R u96 Z1607 96),Z7512,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u50 (R u49 Z2531 49) 50),Z5056⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z6918 u6 6),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z1946 u6 6) u37 37),Z7688,(R (R Z1946 u6 6) u37 37),(R (R Z1946 u6 6) u37 37)⟩,(R u113 Z2939 113),Z5607⟩,⟨⟨(R u21 Z1099 21),(R Z7094 u7 7),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2164,Z7831,Z2164,Z2164⟩,(R Z3208 u118 118),Z5862⟩,⟨⟨Z1375,Z7358,Z1375,Z1375⟩,Z2334,Z3566,(R Z6276 u118 118)⟩⟩,⟨⟨⟨(R Z379 u6 6),(R Z6634 u118 118),(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u96 Z1653 96),(R Z7531 u37 37),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u116 (R Z2675 u114 114) 116),Z5339⟩,⟨⟨Z761,(R Z6958 u6 6),Z761,Z761⟩,⟨(R (R Z2001 u7 7) u37 37),Z7731,(R (R Z2001 u7 7) u37 37),(R (R Z2001 u7 7) u37 37)⟩,(R Z2998 u114 114),Z5693⟩,⟨⟨(R Z1198 u85 85),(R Z7134 u7 7),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2183,Z3261,Z6004⟩,⟨⟨Z1410,Z7395,Z1410,Z1410⟩,(R u112 Z2376 112),Z3706,(R Z6340 u13 13)⟩⟩,⟨⟨⟨Z512,Z6704,Z512,Z512⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7557 u118 118),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2754,Z5487⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7017 u6 6) u118 118),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u48 Z2035 48),Z7751,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3050,Z5741⟩,⟨⟨(R u96 Z1247 96),(R (R Z7165 u7 7) u118 118),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2232,Z3337,(R (R Z6084 u6 6) u118 118)⟩,⟨⟨Z1466,(R Z7434 u13 13),Z1466,Z1466⟩,(R u112 Z2432 112),Z3852,(R Z6418 u37 37)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z6438,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1508,(R (R Z7445 u13 13) u37 37),Z1508,Z1508⟩,(R u112 Z2437 112),Z3860⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z6765,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u67 Z1809 67),Z7564,(R u67 Z1809 67),(R u67 Z1809 67)⟩,Z2807,Z5508⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z7030 u6 6) u118 118),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u48 Z2047 48),(R Z7761 u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3078 u52 52),Z5748⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7171 u7 7),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,Z2239,Z3424,(R Z6108 u7 7)⟩⟩,⟨⟨⟨(R u67 Z173 67),(R Z6552 u118 118),(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R u96 Z1558 96),(R (R Z7482 u13 13) u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2484 112),Z4921⟩,⟨⟨(R Z591 u10 10),(R (R Z6858 u37 37) u118 118),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u116 Z1860 116),Z7603,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u116 Z2873 116),Z5574⟩,⟨⟨(R u116 Z1019 116),(R (R (R Z7077 u7 7) u13 13) u118 118),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7795,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3141,Z5833⟩,⟨⟨(R u74 Z1339 74),Z7323,(R u74 Z1339 74),(R u74 Z1339 74)⟩,(R u112 Z2286 112),Z3505,(R Z6160 u7 7)⟩⟩,⟨⟨⟨(R u67 Z331 67),Z6596,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u32 Z1642 32),Z7519,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u116 (R u113 Z2605 113) 116),Z5202⟩,⟨⟨(R (R Z697 u6 6) u10 10),(R (R (R Z6941 u6 6) u13 13) u118 118),(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨Z1957,Z7694,Z1957,Z1957⟩,Z2959,Z5659⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R Z7104 u7 7),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,(R u74 Z2169 74),Z3225,Z5871⟩,⟨⟨Z1390,(R Z7370 u37 37),Z1390,Z1390⟩,Z2339,Z3644,Z6288⟩⟩,⟨⟨⟨Z403,Z6652,Z403,Z403⟩,⟨(R u96 Z1658 96),Z7538,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u113 Z2718 113),Z5417⟩,⟨⟨Z766,(R Z6983 u6 6),Z766,Z766⟩,⟨Z2014,Z7738,Z2014,Z2014⟩,Z3018,Z5704⟩,⟨⟨(R u32 Z1216 32),(R Z7143 u7 7),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2209,(R u48 (R u32 Z3284 32) 48),Z6024⟩,⟨⟨(R u32 Z1431 32),(R Z7402 u13 13),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2387 112),Z3759,(R Z6372 u37 37)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z6496,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R Z1516 u85 85),(R Z7452 u13 13),(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u112 Z2472 112),Z3868⟩,⟨⟨Z545,(R (R Z6785 u13 13) u37 37),Z545,Z545⟩,⟨Z1827,Z7579,Z1827,Z1827⟩,Z2822,Z5531⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z7055 u7 7),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u112 Z2061 112),Z7767,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u116 Z3092 116),Z5788⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R (R Z7299 u13 13) u37 37),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,(R u48 Z2253 48),Z3434,(R Z6120 u7 7)⟩⟩,⟨⟨⟨(R u67 Z177 67),Z6558,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨(R u96 Z1599 96),Z7491,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 Z2512 113),Z5001⟩,⟨⟨(R u74 Z606 74),(R (R (R Z6886 u6 6) u7 7) u13 13),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1905,(R Z7613 u118 118),Z1905,Z1905⟩,(R u113 Z2927 113),Z5580⟩,⟨⟨Z1029,(R Z7085 u7 7),Z1029,Z1029⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z7810 u37 37) u118 118),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3155,Z5849⟩,⟨⟨(R u74 Z1347 74),Z7343,(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R (R Z2317 u13 13) u37 37),Z3521,Z6244⟩⟩,⟨⟨⟨(R u67 Z344 67),(R (R Z6610 u37 37) u118 118),(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u96 Z1646 96),(R Z7523 u37 37),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 Z2615 113),Z5271⟩,⟨⟨Z706,(R Z6950 u6 6),Z706,Z706⟩,⟨(R Z1971 u118 118),(R (R Z7707 u37 37) u118 118),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u50 Z2966 50),Z5674⟩,⟨⟨(R u21 Z1149 21),(R (R Z7123 u7 7) u118 118),(R u21 Z1149 21),(R u21 Z1149 21)⟩,Z2176,Z3250,(R Z5956 u6 6)⟩,⟨⟨Z1401,(R Z7378 u118 118),Z1401,Z1401⟩,Z2343,Z3656,(R Z6308 u13 13)⟩⟩,⟨⟨⟨(R u74 Z498 74),(R Z6680 u118 118),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u50 Z1729 50),(R Z7543 u37 37),(R u50 Z1729 50),(R u50 Z1729 50)⟩,(R u50 Z2745 50),Z5453⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6998 u6 6),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2018,(R (R Z7743 u37 37) u118 118),Z2018,Z2018⟩,Z3029,Z5721⟩,⟨⟨(R u96 Z1232 96),(R (R Z7150 u7 7) u37 37),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2223,(R u112 (R u96 Z3310 96) 112),(R (R Z6044 u6 6) u13 13)⟩,⟨⟨(R u96 Z1445 96),(R Z7408 u13 13),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2405 48),Z3823,Z6396⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z6520,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u32 Z1534 32),(R (R Z7461 u13 13) u37 37),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2476 112),Z3878⟩,⟨⟨(R u67 Z555 67),(R Z6798 u37 37),(R u67 Z555 67),(R u67 Z555 67)⟩,⟨Z1846,Z7588,Z1846,Z1846⟩,Z2836,Z5538⟩,⟨⟨(R u67 Z970 67),(R (R Z7063 u7 7) u118 118),(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u112 Z2070 112),(R Z7777 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3109,Z5813⟩,⟨⟨Z1307,Z7311,Z1307,Z1307⟩,(R u112 Z2269 112),Z3452,(R Z6136 u7 7)⟩⟩,⟨⟨⟨Z287,Z6568,Z287,Z287⟩,⟨(R u96 Z1604 96),(R Z7496 u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u50 (R u49 Z2528 49) 50),Z5046⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R (R Z6893 u6 6) u7 7) u37 37),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R (R Z1920 u69 69) u97 97),Z7627,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u113 Z2934 113),Z5585⟩,⟨⟨(R u21 (R u5 Z1056 5) 21),(R (R Z7090 u7 7) u118 118),(R u21 (R u5 Z1056 5) 21),(R u21 (R u5 Z1056 5) 21)⟩,⟨Z2136,(R Z7825 u118 118),Z2136,Z2136⟩,Z3184,Z5859⟩,⟨⟨Z1355,(R Z7354 u37 37),Z1355,Z1355⟩,Z2330,Z3560,(R Z6262 u37 37)⟩⟩,⟨⟨⟨Z372,(R Z6620 u37 37),Z372,Z372⟩,⟨(R u96 Z1650 96),Z7528,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u116 Z2663 116),Z5312⟩,⟨⟨(R (R Z746 u7 7) u13 13),(R Z6955 u6 6),(R (R Z746 u7 7) u13 13),(R (R Z746 u7 7) u13 13)⟩,⟨Z1977,(R Z7724 u118 118),Z1977,Z1977⟩,(R Z2994 u114 114),Z5684⟩,⟨⟨(R Z1195 u85 85),(R Z7130 u7 7),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u74 Z2180 74),Z3255,Z5980⟩,⟨⟨Z1407,(R Z7390 u118 118),Z1407,Z1407⟩,(R u48 Z2362 48),Z3699,(R (R Z6330 u13 13) u118 118)⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z6696,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z7549,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,Z2750,Z5476⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7009 u6 6) u37 37),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2024,(R Z7747 u37 37),Z2024,Z2024⟩,Z3047,Z5730⟩,⟨⟨(R u96 Z1242 96),(R Z7157 u7 7),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2229,Z3331,(R (R Z6070 u6 6) u37 37)⟩,⟨⟨(R u96 Z1456 96),(R (R Z7415 u13 13) u37 37),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2429 112),Z3829,Z6412⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z6540 u37 37),Z159,Z159⟩,⟨(R u96 Z1548 96),(R (R Z7469 u13 13) u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2480 112),Z4848⟩,⟨⟨(R Z561 u73 73),Z6815,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u116 Z1856 116),Z7596,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R Z2862 u52 52),Z5557⟩,⟨⟨Z992,(R (R Z7071 u7 7) u13 13),Z992,Z992⟩,⟨(R u112 Z2076 112),(R Z7789 u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3132,Z5827⟩,⟨⟨Z1335,Z7316,Z1335,Z1335⟩,(R u112 Z2279 112),Z3465,(R (R Z6150 u7 7) u118 118)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z6588,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1608 96),Z7513,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u50 (R u49 Z2532 49) 50),Z5137⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z6919 u6 6),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R Z1950 u6 6),(R Z7689 u37 37),(R Z1950 u6 6),(R Z1950 u6 6)⟩,Z2942,Z5624⟩,⟨⟨(R u21 Z1102 21),(R Z7097 u7 7),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2165,(R Z7843 u118 118),Z2165,Z2165⟩,(R Z3210 u118 118),Z5864⟩,⟨⟨Z1376,Z7359,Z1376,Z1376⟩,Z2335,Z3578,Z6280⟩⟩,⟨⟨⟨Z380,(R Z6636 u118 118),Z380,Z380⟩,⟨(R u96 Z1654 96),Z7532,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u116 (R Z2676 u114 114) 116),Z5357⟩,⟨⟨Z762,(R Z6961 u6 6),Z762,Z762⟩,⟨Z2004,(R Z7733 u37 37),Z2004,Z2004⟩,Z2999,Z5694⟩,⟨⟨Z1199,(R Z7135 u7 7),Z1199,Z1199⟩,Z2189,Z3262,(R Z6012 u118 118)⟩,⟨⟨Z1411,Z7396,Z1411,Z1411⟩,(R u112 Z2377 112),Z3708,(R Z6348 u13 13)⟩⟩,⟨⟨⟨Z518,Z6708,Z518,Z518⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7558 u118 118),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2787,Z5499⟩,⟨⟨Z883,(R Z7019 u6 6),Z883,Z883⟩,⟨(R u48 Z2038 48),Z7752,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3051,Z5742⟩,⟨⟨Z1254,(R (R Z7166 u7 7) u118 118),Z1254,Z1254⟩,Z2234,Z3341,(R Z6088 u6 6)⟩,⟨⟨(R u21 Z1484 21),(R (R Z7436 u13 13) u37 37),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R u112 Z2433 112),Z3854,(R Z6420 u37 37)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z6440,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1511,(R Z7446 u13 13),Z1511,Z1511⟩,(R u48 Z2457 48),Z3861⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z6769,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1812 u97 97),Z7565,(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R (R Z2809 u51 51) u53 53),Z5521⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z7031 u6 6),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u48 Z2048 48),(R Z7762 u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u116 Z3080 116),Z5750⟩,⟨⟨Z1281,(R Z7172 u7 7),Z1281,Z1281⟩,Z2240,Z3427,(R (R Z6110 u7 7) u13 13)⟩⟩,⟨⟨⟨(R u67 Z174 67),Z6554,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R u96 Z1559 96),(R Z7486 u13 13),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2485 112),Z4940⟩,⟨⟨(R u74 Z593 74),(R Z6864 u118 118),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1866,Z7604,Z1866,Z1866⟩,(R Z2890 u118 118),Z5575⟩,⟨⟨(R u116 Z1025 116),(R (R Z7079 u7 7) u13 13),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z2110,(R (R Z7798 u37 37) u118 118),Z2110,Z2110⟩,Z3152,Z5834⟩,⟨⟨(R u74 Z1341 74),(R Z7327 u118 118),(R u74 Z1341 74),(R u74 Z1341 74)⟩,(R u112 Z2287 112),Z3506,(R Z6162 u7 7)⟩⟩,⟨⟨⟨(R u67 Z332 67),Z6600,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u96 Z1643 96),Z7520,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2612 113),Z5252⟩,⟨⟨(R u74 Z702 74),(R Z6946 u6 6),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1959,Z7695,Z1959,Z1959⟩,(R u50 Z2960 50),Z5661⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z7118 u7 7),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,Z2170,Z3226,Z5872⟩,⟨⟨Z1395,(R (R Z7372 u37 37) u118 118),Z1395,Z1395⟩,Z2340,Z3647,(R Z6294 u13 13)⟩⟩,⟨⟨⟨Z404,(R Z6674 u118 118),Z404,Z404⟩,⟨Z1712,(R Z7539 u37 37),Z1712,Z1712⟩,(R u113 Z2719 113),Z5423⟩,⟨⟨Z773,(R (R Z6987 u6 6) u118 118),Z773,Z773⟩,⟨Z2015,Z7739,Z2015,Z2015⟩,(R (R Z3023 u51 51) u57 57),Z5705⟩,⟨⟨(R u32 Z1219 32),(R (R Z7145 u7 7) u37 37),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2217,(R u112 (R u96 Z3300 96) 112),(R (R Z6030 u6 6) u7 7)⟩,⟨⟨(R u32 Z1432 32),(R (R Z7403 u13 13) u37 37),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2388 112),Z3760,(R Z6384 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R Z6502 u37 37),(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R Z1517 u85 85),(R (R Z7453 u13 13) u37 37),(R Z1517 u85 85),(R Z1517 u85 85)⟩,(R u112 Z2473 112),Z3869⟩,⟨⟨(R u67 Z546 67),(R Z6790 u13 13),(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R Z1843 u52 52),(R Z7583 u118 118),(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z2832,Z5533⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z7058 u7 7),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u112 Z2064 112),Z7768,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3101,Z5801⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R Z7304 u13 13),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,(R u48 Z2254 48),Z3436,(R Z6128 u7 7)⟩⟩,⟨⟨⟨Z186,Z6560,Z186,Z186⟩,⟨(R u96 Z1600 96),Z7492,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2515 113),Z5015⟩,⟨⟨Z616,(R (R Z6887 u6 6) u7 7),Z616,Z616⟩,⟨Z1911,Z7615,Z1911,Z1911⟩,(R u113 Z2928 113),Z5581⟩,⟨⟨(R u116 Z1030 116),(R Z7086 u7 7),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7815 u37 37),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3156,Z5855⟩,⟨⟨(R u74 Z1349 74),(R Z7348 u118 118),(R u74 Z1349 74),(R u74 Z1349 74)⟩,Z2326,Z3555,Z6252⟩⟩,⟨⟨⟨(R u67 Z345 67),(R (R Z6612 u37 37) u118 118),(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u96 Z1647 96),Z7524,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2616 113),Z5299⟩,⟨⟨(R u74 Z714 74),(R (R Z6951 u6 6) u37 37),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1972,(R Z7709 u37 37),Z1972,Z1972⟩,Z2976,Z5679⟩,⟨⟨(R u21 Z1159 21),(R Z7125 u7 7),(R u21 Z1159 21),(R u21 Z1159 21)⟩,(R u74 Z2177 74),Z3251,(R Z5960 u7 7)⟩,⟨⟨Z1404,Z7380,Z1404,Z1404⟩,Z2344,Z3658,(R Z6310 u13 13)⟩⟩,⟨⟨⟨(R u74 Z501 74),(R Z6684 u118 118),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1749,(R Z7544 u37 37),Z1749,Z1749⟩,(R u50 Z2746 50),Z5459⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7004 u6 6) u118 118),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2019,(R Z7744 u37 37),Z2019,Z2019⟩,Z3031,Z5723⟩,⟨⟨(R u96 Z1236 96),(R (R Z7153 u7 7) u118 118),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2226,Z3320,(R Z6050 u6 6)⟩,⟨⟨(R u96 Z1450 96),(R Z7410 u13 13),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2408 48),Z3826,Z6398⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z6524,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨(R u32 Z1535 32),(R (R (R Z7463 u13 13) u37 37) u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2477 112),Z3881⟩,⟨⟨(R u67 Z556 67),Z6803,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u116 Z1847 116),(R Z7589 u37 37),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2837,Z5539⟩,⟨⟨(R u67 Z979 67),(R Z7065 u7 7),(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u112 Z2071 112),Z7779,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3115,Z5815⟩,⟨⟨Z1316,(R Z7312 u37 37),Z1316,Z1316⟩,(R u112 Z2273 112),Z3454,(R (R Z6138 u7 7) u37 37)⟩⟩,⟨⟨⟨Z288,(R Z6570 u37 37),Z288,Z288⟩,⟨(R u96 Z1605 96),Z7498,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u50 (R u49 Z2529 49) 50),Z5053⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R (R Z6896 u6 6) u7 7) u118 118),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R (R Z1922 u69 69) u97 97),Z7630,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u113 Z2936 113),Z5586⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R Z7092 u7 7),(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R Z2159 u10 10),(R Z7826 u118 118),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3191,Z5860⟩,⟨⟨Z1360,Z7355,Z1360,Z1360⟩,Z2331,Z3561,(R Z6264 u37 37)⟩⟩,⟨⟨⟨(R (R Z377 u6 6) u7 7),(R Z6622 u37 37),(R (R Z377 u6 6) u7 7),(R (R Z377 u6 6) u7 7)⟩,⟨(R u96 Z1651 96),Z7529,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u116 Z2664 116),Z5332⟩,⟨⟨(R (R Z748 u7 7) u13 13),(R Z6956 u6 6),(R (R Z748 u7 7) u13 13),(R (R Z748 u7 7) u13 13)⟩,⟨Z1983,(R Z7725 u118 118),Z1983,Z1983⟩,(R Z2996 u114 114),Z5686⟩,⟨⟨(R Z1196 u85 85),(R (R Z7132 u7 7) u118 118),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u74 Z2181 74),Z3256,Z5996⟩,⟨⟨Z1408,(R Z7391 u118 118),Z1408,Z1408⟩,(R u48 Z2364 48),Z3703,(R (R Z6332 u13 13) u118 118)⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z6700,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z7550,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,(R u50 Z2751 50),Z5480⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R (R Z7011 u6 6) u37 37) u118 118),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2025,(R Z7749 u118 118),Z2025,Z2025⟩,Z3048,Z5731⟩,⟨⟨(R u96 Z1244 96),(R (R Z7163 u7 7) u118 118),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2230,Z3333,(R Z6074 u6 6)⟩,⟨⟨(R u96 Z1457 96),(R (R Z7418 u13 13) u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2430 112),Z3830,Z6414⟩⟩⟩,⟨⟨⟨⟨Z160,Z6542,Z160,Z160⟩,⟨(R u96 Z1549 96),(R Z7471 u13 13),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2481 112),Z4875⟩,⟨⟨Z565,(R Z6834 u118 118),Z565,Z565⟩,⟨Z1857,(R Z7600 u118 118),Z1857,Z1857⟩,(R Z2865 u52 52),Z5563⟩,⟨⟨(R Z1015 u52 52),(R (R Z7072 u7 7) u13 13),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z2083,(R Z7790 u118 118),Z2083,Z2083⟩,Z3133,Z5830⟩,⟨⟨(R u74 Z1336 74),Z7317,(R u74 Z1336 74),(R u74 Z1336 74)⟩,(R u112 Z2280 112),Z3500,(R (R Z6152 u7 7) u118 118)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z6590,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1624,(R Z7514 u37 37),Z1624,Z1624⟩,(R u116 (R u113 Z2602 113) 116),Z5164⟩,⟨⟨Z671,(R Z6929 u6 6),Z671,Z671⟩,⟨Z1951,Z7690,Z1951,Z1951⟩,Z2946,Z5649⟩,⟨⟨Z1133,(R Z7098 u7 7),Z1133,Z1133⟩,⟨(R u74 Z2166 74),(R Z7846 u118 118),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3211,Z5865⟩,⟨⟨Z1380,Z7360,Z1380,Z1380⟩,Z2336,Z3613,Z6282⟩⟩,⟨⟨⟨Z382,Z6640,Z382,Z382⟩,⟨(R u96 Z1655 96),(R Z7534 u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u116 (R Z2677 u114 114) 116),Z5362⟩,⟨⟨Z763,(R Z6962 u6 6),Z763,Z763⟩,⟨Z2007,Z7734,Z2007,Z2007⟩,Z3005,Z5696⟩,⟨⟨(R Z1200 u85 85),(R Z7136 u7 7),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2203,Z3264,Z6018⟩,⟨⟨Z1412,(R Z7398 u13 13),Z1412,Z1412⟩,(R u112 Z2378 112),Z3710,Z6352⟩⟩,⟨⟨⟨Z519,Z6712,Z519,Z519⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7559 u118 118),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2795,Z5501⟩,⟨⟨Z920,(R (R Z7027 u6 6) u118 118),Z920,Z920⟩,⟨(R u48 Z2039 48),Z7753,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3052,Z5743⟩,⟨⟨Z1255,(R Z7167 u7 7),Z1255,Z1255⟩,Z2236,Z3393,(R Z6090 u6 6)⟩,⟨⟨Z1498,(R (R Z7439 u13 13) u118 118),Z1498,Z1498⟩,(R u112 Z2434 112),Z3855,Z6424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z6444,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨(R Z1513 u85 85),(R (R Z7448 u13 13) u118 118),(R Z1513 u85 85),(R Z1513 u85 85)⟩,(R u48 Z2462 48),Z3862⟩,⟨⟨(R u67 Z543 67),(R Z6774 u118 118),(R u67 Z543 67),(R u67 Z543 67)⟩,⟨Z1818,Z7566,Z1818,Z1818⟩,Z2815,Z5526⟩,⟨⟨Z936,(R (R Z7053 u7 7) u13 13),Z936,Z936⟩,⟨(R u48 Z2050 48),Z7763,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u116 Z3086 116),Z5751⟩,⟨⟨Z1284,(R Z7293 u13 13),Z1284,Z1284⟩,Z2241,Z3430,(R (R Z6112 u7 7) u13 13)⟩⟩,⟨⟨⟨(R u67 Z175 67),Z6556,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R u96 Z1560 96),(R Z7487 u13 13),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2487 112),Z4946⟩,⟨⟨(R u74 Z594 74),Z6882,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1899,(R (R Z7607 u37 37) u118 118),Z1899,Z1899⟩,(R u113 Z2921 113),Z5576⟩,⟨⟨Z1027,(R (R Z7080 u7 7) u13 13),Z1027,Z1027⟩,⟨Z2115,(R Z7800 u37 37),Z2115,Z2115⟩,Z3153,Z5836⟩,⟨⟨Z1342,Z7328,Z1342,Z1342⟩,Z2295,Z3510,(R Z6164 u7 7)⟩⟩,⟨⟨⟨(R u67 Z333 67),(R Z6602 u37 37),(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u96 Z1644 96),Z7521,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2613 113),Z5257⟩,⟨⟨(R u74 Z703 74),(R Z6948 u6 6),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1963,Z7696,Z1963,Z1963⟩,Z2962,Z5666⟩,⟨⟨(R Z1147 u118 118),(R (R Z7120 u7 7) u37 37),(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R u74 Z2171 74),Z3248,(R Z5934 u118 118)⟩,⟨⟨Z1397,(R Z7374 u37 37),Z1397,Z1397⟩,Z2341,Z3649,(R Z6296 u13 13)⟩⟩,⟨⟨⟨Z405,(R Z6676 u118 118),Z405,Z405⟩,⟨Z1723,(R (R Z7541 u37 37) u118 118),Z1723,Z1723⟩,(R u113 Z2724 113),Z5427⟩,⟨⟨Z774,(R Z6989 u6 6),Z774,Z774⟩,⟨Z2016,Z7740,Z2016,Z2016⟩,(R (R Z3025 u51 51) u57 57),Z5706⟩,⟨⟨(R u32 Z1221 32),(R (R (R Z7147 u7 7) u37 37) u118 118),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2218,(R u112 (R u96 Z3306 96) 112),(R Z6038 u6 6)⟩,⟨⟨(R u96 Z1440 96),(R Z7404 u13 13),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2389 112),Z3763,Z6388⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R Z6504 u37 37),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R Z1518 u85 85),(R Z7458 u13 13),(R Z1518 u85 85),(R Z1518 u85 85)⟩,(R u112 Z2474 112),Z3874⟩,⟨⟨(R u67 Z547 67),Z6793,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R Z1844 u52 52),Z7584,(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z2834,Z5534⟩,⟨⟨Z967,(R Z7059 u7 7),Z967,Z967⟩,⟨(R u112 Z2065 112),(R (R Z7771 u37 37) u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3105,Z5807⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z7309,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,(R u48 Z2259 48),Z3437,(R Z6130 u7 7)⟩⟩,⟨⟨⟨Z187,Z6562,Z187,Z187⟩,⟨(R u96 Z1601 96),(R Z7493 u37 37),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z5028⟩,⟨⟨Z647,(R (R Z6891 u6 6) u7 7),Z647,Z647⟩,⟨(R Z1918 u97 97),(R Z7624 u118 118),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u113 Z2930 113),Z5582⟩,⟨⟨(R u116 Z1031 116),(R (R Z7087 u7 7) u37 37),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z7823 u118 118),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3157,Z5856⟩,⟨⟨(R u74 Z1350 74),Z7350,(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2328,Z3557,Z6254⟩⟩,⟨⟨⟨Z346,(R Z6616 u37 37),Z346,Z346⟩,⟨(R u96 Z1648 96),(R Z7526 u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2617 113),Z5302⟩,⟨⟨Z721,(R Z6952 u6 6),Z721,Z721⟩,⟨(R Z1974 u118 118),(R Z7713 u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2988,Z5681⟩,⟨⟨(R u21 Z1161 21),(R Z7128 u7 7),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u74 Z2178 74),Z3252,Z5966⟩,⟨⟨Z1405,(R Z7388 u118 118),Z1405,Z1405⟩,(R u48 Z2349 48),Z3672,(R (R Z6318 u13 13) u37 37)⟩⟩,⟨⟨⟨(R u74 Z504 74),(R Z6688 u118 118),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z7545 u37 37),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z2748,Z5460⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7006 u6 6),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2020,(R Z7745 u37 37),Z2020,Z2020⟩,Z3045,Z5727⟩,⟨⟨(R u96 Z1238 96),(R Z7154 u7 7),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2227,Z3324,(R Z6062 u6 6)⟩,⟨⟨(R u96 Z1451 96),(R Z7413 u13 13),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2410 48),Z3827,Z6400⟩⟩⟩,⟨⟨⟨⟨Z141,Z6528,Z141,Z141⟩,⟨(R u96 Z1546 96),(R (R Z7465 u13 13) u37 37),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2478 112),Z4745⟩,⟨⟨Z557,Z6804,Z557,Z557⟩,⟨(R u116 Z1852 116),(R Z7592 u118 118),(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z2838,Z5540⟩,⟨⟨(R Z984 u81 81),(R (R Z7068 u7 7) u13 13),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u112 Z2073 112),(R Z7787 u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3121,Z5816⟩,⟨⟨(R Z1330 u10 10),Z7313,(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u112 Z2274 112),Z3456,(R (R Z6140 u7 7) u37 37)⟩⟩,⟨⟨⟨Z289,(R Z6572 u37 37),Z289,Z289⟩,⟨(R u96 Z1606 96),Z7500,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u50 (R u49 Z2530 49) 50),Z5055⟩,⟨⟨(R Z668 u69 69),(R (R Z6898 u6 6) u7 7),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R Z1923 u69 69) u97 97),Z7631,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u113 Z2937 113),Z5597⟩,⟨⟨Z1095,(R Z7093 u7 7),Z1095,Z1095⟩,⟨(R Z2162 u10 10),Z7827,(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R Z3206 u118 118),Z5861⟩,⟨⟨Z1374,(R Z7357 u118 118),Z1374,Z1374⟩,Z2332,Z3564,(R Z6274 u118 118)⟩⟩,⟨⟨⟨(R Z378 u7 7),(R Z6624 u37 37),(R Z378 u7 7),(R Z378 u7 7)⟩,⟨(R u96 Z1652 96),Z7530,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u116 Z2674 116),Z5336⟩,⟨⟨(R Z749 u7 7),(R Z6957 u6 6),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1994,Z7730,Z1994,Z1994⟩,(R Z2997 u114 114),Z5692⟩,⟨⟨(R Z1197 u85 85),(R Z7133 u7 7),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u74 Z2182 74),Z3260,(R Z5998 u37 37)⟩,⟨⟨Z1409,Z7392,Z1409,Z1409⟩,(R u112 Z2375 112),Z3704,(R Z6338 u13 13)⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z6702,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1765,Z7551,Z1765,Z1765⟩,(R u50 Z2752 50),Z5484⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7013 u6 6) u37 37),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2028,Z7750,Z2028,Z2028⟩,Z3049,Z5738⟩,⟨⟨(R u96 Z1245 96),(R (R Z7164 u7 7) u118 118),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2231,Z3335,(R Z6076 u6 6)⟩,⟨⟨(R u96 Z1458 96),(R Z7420 u13 13),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2431 112),Z3831,Z6416⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z6549 u118 118),Z161,Z161⟩,⟨(R u96 Z1556 96),(R (R Z7480 u13 13) u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2482 112),Z4900⟩,⟨⟨(R Z588 u10 10),(R Z6840 u37 37),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u116 Z1858 116),Z7601,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R Z2866 u52 52),Z5564⟩,⟨⟨Z1016,(R (R Z7073 u7 7) u13 13),Z1016,Z1016⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7791,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3139,Z5831⟩,⟨⟨Z1337,Z7319,Z1337,Z1337⟩,(R u112 Z2281 112),Z3501,(R Z6156 u7 7)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z6592,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1628 32),Z7515,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u116 (R u113 Z2603 113) 116),Z5189⟩,⟨⟨(R (R Z694 u10 10) u13 13),(R (R Z6932 u6 6) u13 13),(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨Z1954,(R Z7692 u118 118),Z1954,Z1954⟩,(R u50 Z2957 50),Z5655⟩,⟨⟨Z1138,(R (R Z7099 u7 7) u37 37),Z1138,Z1138⟩,⟨Z2167,(R Z7847 u118 118),Z2167,Z2167⟩,Z3222,Z5869⟩,⟨⟨Z1385,(R Z7365 u118 118),Z1385,Z1385⟩,Z2337,Z3615,Z6284⟩⟩,⟨⟨⟨Z383,Z6644,Z383,Z383⟩,⟨(R u96 Z1656 96),Z7535,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u116 (R Z2678 u114 114) 116),Z5389⟩,⟨⟨Z764,(R (R Z6966 u6 6) u118 118),Z764,Z764⟩,⟨Z2009,(R Z7736 u118 118),Z2009,Z2009⟩,Z3006,Z5697⟩,⟨⟨(R u32 Z1209 32),(R (R Z7140 u7 7) u118 118),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2204,(R u48 (R u32 Z3274 32) 48),Z6020⟩,⟨⟨(R u32 Z1420 32),(R Z7400 u13 13),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2385 112),Z3733,Z6360⟩⟩,⟨⟨⟨Z522,(R (R Z6726 u6 6) u118 118),Z522,Z522⟩,⟨(R u67 Z1798 67),(R Z7560 u118 118),(R u67 Z1798 67),(R u67 Z1798 67)⟩,Z2796,Z5502⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R Z7028 u6 6) u118 118),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u48 Z2044 48),(R Z7759 u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3075,Z5745⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7168 u7 7),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2237,Z3394,(R Z6092 u6 6)⟩,⟨⟨Z1502,(R Z7441 u13 13),Z1502,Z1502⟩,(R u112 Z2435 112),Z3857,(R Z6432 u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20347 ok20347)
