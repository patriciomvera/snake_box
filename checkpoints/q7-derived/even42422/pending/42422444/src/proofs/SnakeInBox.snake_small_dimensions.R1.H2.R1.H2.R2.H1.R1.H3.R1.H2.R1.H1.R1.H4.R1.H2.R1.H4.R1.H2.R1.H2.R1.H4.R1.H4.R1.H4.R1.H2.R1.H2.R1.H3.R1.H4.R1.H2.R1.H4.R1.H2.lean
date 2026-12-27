import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s28529 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3195235) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652230) (lf 9371873817837565493278) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99135164195684672269221896) (lf 765700456734605324) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16980418733) (lf 9076689875064563744782) (lf 16980418733) (lf 16980418733))) (node (node (lf 42333143965709) (lf 6198817656675055681552) (lf 42333143965709) (lf 42333143965709)) (node (lf 1450033) (lf 9150548923247225389096) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 1157532867380150308) (lf 14966972615) (lf 14966972615)) (node (lf 136905775308983) (lf 9002920925262728740900) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 97316510998665) (lf 6420178589958019465240) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416622745) (lf 9371900848231422787630) (lf 12416622745) (lf 12416622745)) (node (lf 5973401625) (lf 1157562556744679498) (lf 5973401625) (lf 5973401625)) (lf 1056895)) (node (node (lf 102815008776331) (lf 9371900836136794882072) (lf 102815008776331) (lf 102815008776331)) (node (lf 499745) (lf 9372081006510169096264) (lf 499745) (lf 499745)) (node (lf 14967038159) (lf 9076491715581447454732) (lf 14967038159) (lf 14967038159)) (lf 3309863))) (node (node (node (lf 11208302727) (lf 3506545) (lf 11208302727) (lf 11208302727)) (node (lf 828759099802157192) (lf 6715398561528040243240) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1486246156383649867) (lf 738678859104550926) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 17114456239) (lf 6272640667264605274138) (lf 17114456239) (lf 17114456239))) (node (node (lf 112711552868493) (lf 9150341744470226436112) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879653521) (lf 9371729710346070769708) (lf 11879653521) (lf 11879653521)) (node (lf 16174948559) (lf 891803996489564198) (lf 16174948559) (lf 16174948559)) (node (lf 2056315) (lf 9224254833649393369126) (lf 2056315) (lf 2056315))) (node (node (lf 98966516727940) (lf 7379454317788934766616) (lf 98966516727940) (lf 98966516727940)) (node (lf 12819325099) (lf 9371873829932193398836) (lf 12819325099) (lf 12819325099)) (node (lf 1794139) (lf 7453124191697502322696) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 14832345229) (lf 7527028272577902870556) (lf 14832345229) (lf 14832345229)) (node (lf 2105529) (lf 9150666042126304673878) (lf 2105529) (lf 2105529)) (node (lf 106390194915959185433296928) (lf 7231889365801174908940) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3473717))) (node (node (node (lf 1188989886728962057) (lf 3244411) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1417261) (lf 7527091329569755938856) (lf 1417261) (lf 1417261)) (node (lf 12249052440094493409292) (lf 1098966829294845966) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 68727597867061) (lf 9224254827052323602458) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1216014783430656015) (lf 8043618164838932889616) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16443220149) (lf 9371864818334892130348) (lf 16443220149) (lf 16443220149)) (node (lf 1531287651155116117) (lf 891806195512819754) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 114248065300118170422165562) (lf 7453376411968333201450) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 117659959279768) (lf 6862972505321892069400) (lf 117659959279768) (lf 117659959279768)) (node (lf 12685107381) (lf 9371846811632964010042) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 9076536749378697986056) (lf 6241869901) (lf 6241869901)) (lf 3293455)) (node (node (lf 1319057) (lf 8855419025868775440412) (lf 1319057) (lf 1319057)) (node (lf 125908377247941) (lf 725157614459142152) (lf 125908377247941) (lf 125908377247941)) (node (lf 23757471850) (lf 9224479999337111142412) (lf 23757471850) (lf 23757471850)) (lf 3211591))) (node (node (node (lf 7379454317793297612932) (lf 6346364587667236257808) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 6936768500368374268044) (lf 9298059825442386935848) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 43435743043599) (lf 909815645750247450) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023543) (lf 9224119724561060380708) (lf 2023543) (lf 2023543))) (node (node (lf 7600842263877932630150) (lf 9371927853336512643088) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 2023607) (lf 7896044228741662457902) (lf 2023607) (lf 2023607)) (node (lf 1540282755513507910) (lf 909834885526011972) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 14020102025498824769596) (lf 9076897070334237114436) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 32437673631771) (lf 7600896311467144855576) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341879) (lf 9372080998813587701818) (lf 8523341879) (lf 8523341879)) (node (lf 14832738461) (lf 7453376393276635529224) (lf 14832738461) (lf 14832738461)) (lf 3440925)) (node (node (lf 1026915284316102788) (lf 8043591150937750011934) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 127008023060679) (lf 909801896485855240) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121098281) (lf 7231871352502177021966) (lf 8121098281) (lf 8121098281)) (lf 3539279)))) (node (node (node (node (lf 9463472261) (lf 3342691) (lf 9463472261) (lf 9463472261)) (node (lf 3288670247) (lf 9150566932148176764958) (lf 3288670247) (lf 3288670247)) (node (lf 119310502109321) (lf 882782501436162060) (lf 119310502109321) (lf 119310502109321)) (node (lf 138554573095084) (lf 9224281842053018107918) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 1207006483456327693) (lf 7379409277394614468624) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 7583703087) (lf 9371927866530652176424) (lf 7583703087) (lf 7583703087)) (node (lf 1712209) (lf 1157536165915082788) (lf 1712209) (lf 1712209)) (node (lf 1144050661371592886) (lf 9224471005331995918372) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 7674638256168252850316) (lf 7526983234382605828120) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622809) (lf 7600896326860307644468) (lf 16711622809) (lf 16711622809)) (node (lf 5973286937) (lf 5682227753418909384712) (lf 5973286937) (lf 5973286937)) (lf 2105599)) (node (node (lf 837756402579759242) (lf 9372080980121890029592) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 401441) (lf 9372026965513663807564) (lf 401441) (lf 401441)) (node (lf 14966972575) (lf 7305649320498383061004) (lf 14966972575) (lf 14966972575)) (lf 3162411))) (node (node (node (lf 13355835527) (lf 3277173) (lf 13355835527) (lf 13355835527)) (node (lf 1342104577880981547) (lf 7822203205952626606120) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 113813212455051) (lf 747686058359308302) (lf 113813212455051) (lf 113813212455051)) (node (lf 139654084542638) (lf 9002758790178584969242) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 7526974222789667537028) (lf 7600833256674315042832) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550856885) (lf 7822230229749414133804) (lf 12550856885) (lf 12550856885)) (node (lf 14027432081) (lf 909818394999078950) (lf 14027432081) (lf 14027432081)) (node (lf 69827377979451) (lf 9224263840848648126502) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 116560313417860) (lf 7895963151853741735960) (lf 116560313417860) (lf 116560313417860)) (node (lf 12550758555) (lf 9150666023434607001652) (lf 12550758555) (lf 12550758555)) (node (lf 14832853195) (lf 6051225685288554807304) (lf 14832853195) (lf 14832853195)) (lf 3227913)) (node (node (lf 10551960982613844549646) (lf 7527046286976412385308) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 9445588753034933305504) (lf 9372026973210245202010) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105567) (lf 7305793435686459179020) (lf 2105567) (lf 2105567)) (lf 3440961))) (node (node (node (lf 110512261111943) (lf 3416479) (lf 110512261111943) (lf 110512261111943)) (node (lf 11068316686594672508940) (lf 9371765736944066543656) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 13758980293) (lf 1125988427059118094) (lf 13758980293) (lf 13758980293)) (node (lf 13724936103172250681396) (lf 9224263834251578359834) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 113809185431691) (lf 7527172381168909221904) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416622757) (lf 8043735273822407524396) (lf 12416622757) (lf 12416622757)) (node (lf 1777877) (lf 1157536166317735978) (lf 1777877) (lf 1777877)) (node (lf 140204578660539) (lf 9002920928561263624234) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1261038684137005064) (lf 7822203197156533583896) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 12685058221) (lf 8855364999165921312826) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 7305658325498614562824) (lf 6241820701) (lf 6241820701)) (lf 3522833)) (node (node (lf 1315079681447624741) (lf 9372026939125384740892) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1026932878649892996) (lf 738678858701897736) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1876165) (lf 7305604285601620901902) (lf 1876165) (lf 1876165)) (lf 3342663))) (node (node (node (lf 10403029131) (lf 7379382255796850196496) (lf 10403029131) (lf 10403029131)) (node (lf 34637770711055) (lf 7896125290236420390952) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322848423588720590862) (lf 1107974029354909722) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 69827109511223) (lf 9002776810074652622884) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1187857) (lf 6198808653873847435288) (lf 1187857) (lf 1187857)) (node (lf 3825655833) (lf 9297996778346138517550) (lf 3825655833) (lf 3825655833)) (node (lf 1777879) (lf 1157560357318737988) (lf 1777879) (lf 1777879)) (node (lf 16980353213) (lf 9076707920249398837318) (lf 16980353213) (lf 16980353213))) (node (node (lf 50031738724379) (lf 9371783742546483036184) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325111) (lf 8855365006862502707272) (lf 12819325111) (lf 12819325111)) (node (lf 8523604059) (lf 9224470989938833129480) (lf 8523604059) (lf 8523604059)) (lf 3490079)) (node (node (lf 30239724216359) (lf 8043618172535514284062) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575865450695) (lf 1098966828892192776) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 197920146980904) (lf 9076545759876487626766) (lf 197920146980904) (lf 197920146980904)) (lf 3359063)))) (node (node (node (node (lf 1155205) (lf 3309929) (lf 1155205) (lf 1155205)) (node (lf 89462576903014139050622984) (lf 9372080983420424912926) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 972888033719779464) (lf 909815644810723340) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 17114734823) (lf 6125057707475405668378) (lf 17114734823) (lf 17114734823))) (node (node (lf 112709673787531) (lf 8043492064049366286352) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288670225) (lf 9372062974519473537064) (lf 3288670225) (lf 3288670225)) (node (lf 5436448841) (lf 1157562554194542628) (lf 5436448841) (lf 5436448841)) (node (lf 8121147509) (lf 7453250308979743342630) (lf 8121147509) (lf 8121147509))) (node (node (lf 12147990681) (lf 8855148807692109463576) (lf 12147990681) (lf 12147990681)) (node (lf 34638576050203) (lf 7822320306140008218676) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885015) (lf 7305541231908302716936) (lf 16711885015) (lf 16711885015)) (lf 3219847)) (node (node (lf 1286173) (lf 7379409283991684235292) (lf 1286173) (lf 1286173)) (node (lf 1564833) (lf 9298140911126400680014) (lf 1564833) (lf 1564833)) (node (lf 778273) (lf 9224110704167666089996) (lf 778273) (lf 778273)) (lf 3326251))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 102816082665643) (lf 9150368779262130241576) (lf 102816082665643) (lf 102816082665643)) (node (lf 113263389532298) (lf 1157518572252381198) (lf 113263389532298) (lf 113263389532298)) (node (lf 1974481) (lf 7305676349792728727578) (lf 1974481) (lf 1974481))) (node (node (lf 7527046286980976582788) (lf 7895990169053459496976) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1482805) (lf 7822257251347178405932) (lf 1482805) (lf 1482805)) (node (lf 14698602709) (lf 1107976778603741222) (lf 14698602709) (lf 14698602709)) (node (lf 68727732002875) (lf 9076897053841562697766) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 12282175623) (lf 6862963498122637312024) (lf 12282175623) (lf 12282175623)) (node (lf 4094124085) (lf 9371846809433940754486) (lf 4094124085) (lf 4094124085)) (node (lf 14967070923) (lf 7305604282303086018568) (lf 14967070923) (lf 14967070923)) (lf 3195149)) (node (node (lf 1318945) (lf 7822203199355556839452) (lf 1318945) (lf 1318945)) (node (lf 1459212463857270853) (lf 9298276037806919712880) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1810593) (lf 9224254819355742208012) (lf 1810593) (lf 1810593)) (lf 3547567))) (node (node (node (lf 110512261111941) (lf 3359103) (lf 110512261111941) (lf 110512261111941)) (node (lf 95119232770189) (lf 9150422822457658785832) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980237) (lf 747686059164614682) (lf 13758980237) (lf 13758980237)) (node (lf 136905641205941) (lf 9224470999834437779482) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 96217938911371) (lf 8855337954478412857360) (lf 96217938911371) (lf 96217938911371)) (node (lf 65425170161703) (lf 9372080991117006307372) (lf 65425170161703) (lf 65425170161703)) (node (lf 16443416773) (lf 1157560355573907498) (lf 16443416773) (lf 16443416773)) (node (lf 1144052860663316666) (lf 9224471008630530801706) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1253513) (lf 7600869289869380583448) (lf 1253513) (lf 1253513)) (node (lf 16980091053) (lf 9150566947541339553850) (lf 16980091053) (lf 16980091053)) (node (lf 14832853205) (lf 7231889363602151653384) (lf 14832853205) (lf 14832853205)) (lf 3473689)) (node (node (lf 99517413531813) (lf 8043537107742221467678) (lf 99517413531813) (lf 99517413531813)) (node (lf 47834058006599) (lf 1157516372826439688) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369543845) (lf 6272631653468280750094) (lf 15369543845) (lf 15369543845)) (lf 3244363))) (node (node (node (lf 11476787339) (lf 8043465042451602014224) (lf 11476787339) (lf 11476787339)) (node (lf 11879702671) (lf 7896134297435675148328) (lf 11879702671) (lf 11879702671)) (node (lf 14027448519) (lf 747687708901818404) (lf 14027448519) (lf 14027448519)) (node (lf 65428660084791) (lf 7453367401470543560740) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 44533509398537) (lf 7379400274593406222360) (lf 44533509398537) (lf 44533509398537)) (node (lf 8120639541) (lf 7822320302841473335342) (lf 8120639541) (lf 8120639541)) (node (lf 1761479) (lf 1157536168196784198) (lf 1761479) (lf 1761479)) (node (lf 115457138711704186634616894) (lf 9224480031222948347974) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6107389979) (lf 9371846792941266337816) (lf 6107389979) (lf 6107389979)) (node (lf 12819292335) (lf 8855401035659521736776) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 7305550241306580729868) (lf 6376054815) (lf 6376054815)) (lf 3227941)) (node (node (lf 161631833538599) (lf 7600959365160463040542) (lf 161631833538599) (lf 161631833538599)) (node (lf 1035945575865442438) (lf 1125988426656464904) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8255266859) (lf 7453250295785603809294) (lf 8255266859) (lf 8255266859)) (lf 3375457)))) (node (node (node (node (lf 1613957) (lf 3408241) (lf 1613957) (lf 1613957)) (node (lf 828759099802173604) (lf 7600833269868454576168) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 50033081294923) (lf 1157562552583929868) (lf 50033081294923) (lf 50033081294923)) (node (lf 17114734767) (lf 7453223280784909303834) (lf 17114734767) (lf 17114734767))) (node (node (lf 86321394720901) (lf 7379454313390888255504) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879702697) (lf 7379481350381815316524) (lf 11879702697) (lf 11879702697)) (node (lf 5436416017) (lf 882796790993436705) (lf 5436416017) (lf 5436416017)) (node (lf 1153058410315284664) (lf 7305793449980110340134) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12147990661) (lf 6346436649659320827928) (lf 12147990661) (lf 12147990661)) (node (lf 12685107371) (lf 8043699249423435006004) (lf 12685107371) (lf 12685107371)) (node (lf 14564368537) (lf 6124958618387998687240) (lf 14564368537) (lf 14564368537)) (lf 3416479)) (node (node (lf 10537361549) (lf 9297870667660967264284) (lf 10537361549) (lf 10537361549)) (node (lf 1548449) (lf 9372062995410194464846) (lf 1548449) (lf 1548449)) (node (lf 761889) (lf 7453232280287582666764) (lf 761889) (lf 761889)) (lf 3506477))) (node (node (node (lf 40134926082057) (lf 3408249) (lf 40134926082057) (lf 40134926082057)) (node (lf 102266259734699) (lf 7600869298665473605672) (lf 102266259734699) (lf 102266259734699)) (node (lf 44535388921925) (lf 1157533965415399438) (lf 44535388921925) (lf 44535388921925)) (node (lf 8255348851) (lf 7305793443383040573466) (lf 8255348851) (lf 8255348851))) (node (node (lf 43433863553039) (lf 7379517363785671557136) (lf 43433863553039) (lf 43433863553039)) (node (lf 11363716799950966136868) (lf 9371846803936382615596) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1786070) (lf 882798990016725025) (lf 1786070) (lf 1786070)) (node (lf 69827243630683) (lf 7453367404769078444074) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 14429905055) (lf 7822194189957278826520) (lf 14429905055) (lf 14429905055)) (node (lf 4094074909) (lf 9372062982216054931510) (lf 4094074909) (lf 4094074909)) (node (lf 14698504347) (lf 7231862342004387381256) (lf 14698504347) (lf 14698504347)) (lf 3162383)) (node (node (lf 270353) (lf 9297996768450533867548) (lf 270353) (lf 270353)) (node (lf 117111747322053) (lf 88520082333708) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105553) (lf 9224263826554996965388) (lf 2105553) (lf 2105553)) (lf 3260741))) (node (node (node (lf 110512261243017) (lf 3506559) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390243469) (lf 7896107275837910876200) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738445) (lf 1157518573057687578) (lf 14832738445) (lf 14832738445)) (node (lf 1135043461982748852) (lf 7305658340891777351716) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 113811198697607) (lf 8043708236831480463376) (lf 113811198697607) (lf 113811198697607)) (node (lf 1564855) (lf 7822230230848925761582) (lf 1564855) (lf 1564855)) (node (lf 14832804037) (lf 891820489163980868) (lf 14832804037) (lf 14832804037)) (node (lf 68727732084797) (lf 9224263857341322543172) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14563877001) (lf 7527091320773662916632) (lf 14563877001) (lf 14563877001)) (node (lf 4228341791) (lf 9298239979323086733370) (lf 4228341791) (lf 4228341791)) (node (lf 14832804045) (lf 9076563770976462258184) (lf 14832804045) (lf 14832804045)) (lf 3277083)) (node (node (lf 125906229502117) (lf 7527046288075924013086) (lf 125906229502117) (lf 125906229502117)) (node (lf 179226167279687) (lf 882794046778015752) (lf 179226167279687) (lf 179226167279687)) (node (lf 16577781959) (lf 9002749776382260445198) (lf 16577781959) (lf 16577781959)) (lf 3457357))) (node (node (node (lf 13624500363) (lf 6420169578360718196752) (lf 13624500363) (lf 13624500363)) (node (lf 12819226795) (lf 7896161319033439420456) (lf 12819226795) (lf 12819226795)) (node (lf 113813078204559) (lf 1157518573728776228) (lf 113813078204559) (lf 113813078204559)) (node (lf 13798705064518622036022) (lf 7453376408669798318116) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 82209907429036952849055752) (lf 8043483061248158040088) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639157) (lf 7822338317239982850094) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 1157562556476244038) (lf 1777753) (lf 1777753)) (lf 17114816735)) (node (node (lf 120407194837147) (lf 7822347312344609701912) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325167) (lf 9298239987019668127816) (lf 17114325167) (lf 17114325167)) (node (lf 14967070935) (lf 6125012663782550487052) (lf 14967070935) (lf 14967070935)) (lf 3162407)) (node (node (lf 127005875364007) (lf 7600977379558972555294) (lf 127005875364007) (lf 127005875364007)) (node (lf 5973286983) (lf 738678858970333196) (lf 5973286983) (lf 5973286983)) (node (lf 16175112365) (lf 9076680867865308987406) (lf 16175112365) (lf 16175112365)) (lf 3490145))))) (node (node (node (node (node (lf 1138821) (lf 3228003) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 8043735266125826129950) (lf 1384489) (lf 1384489)) (node (lf 119310502125765) (lf 1157518572118163468) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369609389) (lf 9224263827654508593166) (lf 15369609389) (lf 15369609389))) (node (node (lf 42334217707533) (lf 6346391609265000529936) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719405) (lf 9371909852132142661672) (lf 3288719405) (lf 3288719405)) (node (lf 13893165199) (lf 891802896977936420) (lf 13893165199) (lf 13893165199)) (node (lf 140204310192311) (lf 9076707901557701165092) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 114908697043081) (lf 6641539518842936737816) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622837) (lf 9150666020136072118318) (lf 16711622837) (lf 16711622837)) (node (lf 5973385289) (lf 1157560360539963508) (lf 5973385289) (lf 5973385289)) (lf 1056893)) (node (node (lf 120407194820747) (lf 9371909843336049639448) (lf 120407194820747) (lf 120407194820747)) (node (lf 466993) (lf 8043708269816829296716) (lf 466993) (lf 466993)) (node (lf 17114587351) (lf 6125057699778824273932) (lf 17114587351) (lf 17114587351)) (lf 3326247))) (node (node (node (lf 13355786375) (lf 3539313) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 7379481348182792060968) (lf 1400875) (lf 1400875)) (node (lf 1486246157188956235) (lf 738668412871671822) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 139654084739278) (lf 7231871359099246788634) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 112711552835717) (lf 6420241635954756255760) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686377) (lf 7379508371979579588652) (lf 16174686377) (lf 16174686377)) (node (lf 14027448465) (lf 891803994342080550) (lf 14027448465) (lf 14027448465)) (node (lf 69827377979507) (lf 7453376409769309945894) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 116558702772356) (lf 7527028270378879615000) (lf 116558702772356) (lf 116558702772356)) (node (lf 12819325083) (lf 8043735278220454035508) (lf 12819325083) (lf 12819325083)) (node (lf 67626206978123) (lf 9002650693891923230728) (lf 67626206978123) (lf 67626206978123)) (lf 3383707)) (node (node (lf 8117414157133615939724) (lf 7600815248872875294748) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1450145) (lf 9372026971011221946454) (lf 1450145) (lf 1450145)) (node (lf 1827037) (lf 7305676342096147333132) (lf 1827037) (lf 1827037)) (lf 3350935))) (node (node (node (lf 84122371432583) (lf 3277179) (lf 84122371432583) (lf 84122371432583)) (node (lf 24741897609229) (lf 7822239234749645635624) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 1157559254183215118) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528305913909) (lf 7453376403172240179226) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1216014783430770703) (lf 9150422809263519252496) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1482917) (lf 7822347323339725979692) (lf 1482917) (lf 1482917)) (node (lf 12544308438262711230532) (lf 1157533967294447658) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 114248139087094465260372026) (lf 9002902914162754109482) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 117659959230598) (lf 7379481339386699038744) (lf 117659959230598) (lf 117659959230598)) (node (lf 12685107373) (lf 8043699252721969889338) (lf 12685107373) (lf 12685107373)) (node (lf 6241869853) (lf 9224110701968642834440) (lf 6241869853) (lf 6241869853)) (lf 3440913)) (node (node (lf 1351717) (lf 9150566931048665137180) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 1157503178686709768) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 6051225688587089690638) (lf 1892581) (lf 1892581)) (lf 3227975))) (node (node (node (lf 7379454317793767399558) (lf 6420151563962208682000) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1433647) (lf 9371846801737359360040) (lf 1433647) (lf 1433647)) (node (lf 52232104534031) (lf 1157536165243994138) (lf 52232104534031) (lf 52232104534031)) (node (lf 66528440377431) (lf 7231889378995314442276) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 7600842271574581174410) (lf 9372026932528314974224) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16577388711) (lf 8043618181331607306286) (lf 16577388711) (lf 16577388711)) (node (lf 1540295950055702615) (lf 1157536168062566468) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 16980599029) (lf 9224471022924181962820) (lf 16980599029) (lf 16980599029))) (node (node (lf 50029859676187) (lf 8043618169236979400728) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228243487) (lf 7822338331533634011208) (lf 4228243487) (lf 4228243487)) (node (lf 16980353181) (lf 9224263824355973709832) (lf 16980353181) (lf 16980353181)) (lf 3490077)) (node (node (lf 1026919682362613892) (lf 8043600158137004769310) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 127008023109831) (lf 909815644542287880) (lf 127008023109831) (lf 127008023109831)) (node (lf 7583899689) (lf 7305658328797149446158) (lf 7583899689) (lf 7583899689)) (lf 3391829)))) (node (node (node (node (lf 1122437) (lf 3178857) (lf 1122437) (lf 1122437)) (node (lf 3825541159) (lf 9298140884738121613342) (lf 3825541159) (lf 3825541159)) (node (lf 972891882211819716) (lf 1157532865769537548) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 131956697825452) (lf 9076897040647423164430) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 1207006484530069517) (lf 7526983229984559317008) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 3288703017) (lf 9298239969427482083368) (lf 3288703017) (lf 3288703017)) (node (lf 5436465229) (lf 1157559255659610148) (lf 5436465229) (lf 5436465229)) (node (lf 1117028512710705334) (lf 9224480012531250675748) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 7674638256168252850312) (lf 7600770210677578252312) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 9150418326558640242840) (lf 7822257255745224917044) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901657) (lf 6051162634893771505672) (lf 8120901657) (lf 8120901657)) (lf 2105597)) (node (node (lf 981871590655615114) (lf 6346391615862070296604) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1056817) (lf 9372062994310682837068) (lf 1056817) (lf 1056817)) (node (lf 17114587295) (lf 7453223273088327909388) (lf 17114587295) (lf 17114587295)) (lf 3195179))) (node (node (node (lf 1368199) (lf 3309941) (lf 1368199) (lf 1368199)) (node (lf 1342130966160048171) (lf 7895990182247599030312) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 120410282221707) (lf 1157516373229092878) (lf 120410282221707) (lf 120410282221707)) (node (lf 139653413453998) (lf 9076545766473557393434) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 7527046280383705464964) (lf 6862972500923845558288) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1491124) (lf 9371756731943835041836) (lf 1491124) (lf 1491124)) (node (lf 16174948553) (lf 1157536166049300518) (lf 16174948553) (lf 16174948553)) (node (lf 68727732068443) (lf 9002920926362240368678) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 10671562887) (lf 9371702677753190219800) (lf 10671562887) (lf 10671562887)) (node (lf 16845856939) (lf 9372026952319524274228) (lf 16845856939) (lf 16845856939)) (node (lf 16846135515) (lf 6125012661583527231496) (lf 16846135515) (lf 16846135515)) (lf 3293449)) (node (node (lf 10671579279) (lf 6862972507520915324956) (lf 10671579279) (lf 10671579279)) (node (lf 1613893) (lf 9298276025712291807322) (lf 1613893) (lf 1613893)) (node (lf 1826977) (lf 7453367388276404027404) (lf 1826977) (lf 1826977)) (lf 3473729))) (node (node (node (lf 84122371432581) (lf 3441021) (lf 84122371432581) (lf 84122371432581)) (node (lf 11068316686594672459788) (lf 7379535391378320605224) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 112713566560397) (lf 1157562552718147598) (lf 112713566560397) (lf 112713566560397)) (node (lf 13724918087124272185396) (lf 9002920919765170602010) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 87420906365063) (lf 7600959357463881646096) (lf 87420906365063) (lf 87420906365063)) (node (lf 16443154597) (lf 9371900847131911159852) (lf 16443154597) (lf 16443154597)) (node (lf 14832804037) (lf 1098971775351734305) (lf 14832804037) (lf 14832804037)) (node (lf 139654890217690) (lf 9076707904856236048426) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 1261056277933719577) (lf 9371729699350954491928) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12685058205) (lf 9150512904345811009594) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 7453232278088559411208) (lf 8389369933) (lf 8389369933)) (lf 3375385)) (node (node (lf 160531650773029) (lf 9372080982320913285148) (lf 160531650773029) (lf 160531650773029)) (node (lf 1026937276696404100) (lf 1157515273314795528) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1876133) (lf 9002704740385986658318) (lf 1876133) (lf 1876133)) (lf 3457353))) (node (node (node (lf 11476770955) (lf 7526956208386795044880) (lf 11476770955) (lf 11476770955)) (node (lf 11142112670088899641358) (lf 8043699242826365239336) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 114912858300615) (lf 1157560354500165658) (lf 114912858300615) (lf 114912858300615)) (node (lf 66528440148023) (lf 9076563786369625047076) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 9346855575561) (lf 6346382606463792283672) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639543) (lf 9371783754641110941742) (lf 8120639543) (lf 8120639543)) (node (lf 14564384967) (lf 1157562556342026308) (lf 14564384967) (lf 14564384967)) (node (lf 9445872513900345000124) (lf 9224281872839343685702) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3959676955) (lf 7527172385566955733016) (lf 3959676955) (lf 3959676955)) (node (lf 12819325103) (lf 9150512912042392404040) (lf 12819325103) (lf 12819325103)) (node (lf 6376087583) (lf 9224479997138087886856) (lf 6376087583) (lf 6376087583)) (lf 3522847)) (node (node (lf 1324087980348211239) (lf 9150422816960100646942) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 963883583378350214) (lf 1157559253780561928) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 197919609782312) (lf 9224119712466432475150) (lf 197919609782312) (lf 197919609782312)) (lf 3424599)))) (node (node (node (node (lf 11074117765) (lf 3342697) (lf 11074117765) (lf 11074117765)) (node (lf 92919941079177) (lf 6420241649148895789096) (lf 92919941079177) (lf 92919941079177)) (node (lf 972891882211819656) (lf 1157559254048997388) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16175128783) (lf 6272631660065350516762) (lf 16175128783) (lf 16175128783))) (node (node (lf 95118293049483) (lf 9297870661063897497616) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583703081) (lf 9372080988917983051816) (lf 7583703081) (lf 7583703081)) (node (lf 7583965261) (lf 765703198936973345) (lf 7583965261) (lf 7583965261)) (node (lf 8121147481) (lf 9002776811174164250662) (lf 8121147481) (lf 8121147481))) (node (node (lf 14295474329) (lf 9150296712871999160344) (lf 14295474329) (lf 14295474329)) (node (lf 67624193450027) (lf 9371846808334429126708) (lf 67624193450027) (lf 67624193450027)) (node (lf 14564384921) (lf 7453115184498247565320) (lf 14564384921) (lf 14564384921)) (lf 3252619)) (node (node (lf 10478164998020239958042) (lf 7600770212876601507868) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 2105535) (lf 9371927887421373104206) (lf 2105535) (lf 2105535)) (node (lf 761945) (lf 6272640659568023879692) (lf 761945) (lf 761945)) (lf 3375405))) (node (node (node (lf 22541666230281) (lf 3277175) (lf 22541666230281) (lf 22541666230281)) (node (lf 96218878664843) (lf 9371729708147047514152) (lf 96218878664843) (lf 96218878664843)) (node (lf 119860459298954) (lf 882794047180668942) (lf 119860459298954) (lf 119860459298954)) (node (lf 1974449) (lf 9002776804577094483994) (lf 1974449) (lf 1974449))) (node (node (lf 1171471) (lf 9297942718657935556624) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 7527172396562072010796) (lf 64325255864357) (lf 64325255864357)) (node (lf 14631485652) (lf 1157560355305472038) (lf 14631485652) (lf 14631485652)) (node (lf 68727731871803) (lf 9224471006431507546150) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14429659271) (lf 7379472332187444281368) (lf 14429659271) (lf 14429659271)) (node (lf 4094124077) (lf 9371900852629469298742) (lf 4094124077) (lf 4094124077)) (node (lf 16846151899) (lf 7453178234893030866952) (lf 16846151899) (lf 16846151899)) (lf 3244301)) (node (node (lf 270367) (lf 7527109337371195686940) (lf 270367) (lf 270367)) (node (lf 178125984563269) (lf 9372063014101892137072) (lf 178125984563269) (lf 178125984563269)) (node (lf 1777873) (lf 7453376395475658784780) (lf 1777873) (lf 1777873)) (lf 3178821))) (node (node (node (lf 92919001391241) (lf 3383707) (lf 92919001391241) (lf 92919001391241)) (node (lf 11611234469) (lf 7527172394363048755240) (lf 11611234469) (lf 11611234469)) (node (lf 14027432133) (lf 1157516374034399258) (lf 14027432133) (lf 14027432133)) (node (lf 136905641074869) (lf 9224480007033692536858) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 113810124955787) (lf 9150485859658302554128) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416639143) (lf 7379508373079091216430) (lf 12416639143) (lf 12416639143)) (node (lf 1745093) (lf 1125993373518610465) (lf 1745093) (lf 1745093)) (node (lf 138555311210682) (lf 9224480015829785559082) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 1515673) (lf 7822230218754297856024) (lf 1515673) (lf 1515673)) (node (lf 16980091037) (lf 9298140900131284402234) (lf 16980091037) (lf 16980091037)) (node (lf 14832853197) (lf 7305676339897124077576) (lf 14832853197) (lf 14832853197)) (lf 3490073)) (node (node (lf 99517145063557) (lf 9150341752166807830558) (lf 99517145063557) (lf 99517145063557)) (node (lf 1468220762757857351) (lf 765686706262515720) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2023655) (lf 7231862345302922264590) (lf 2023655) (lf 2023655)) (lf 3293515))) (node (node (node (lf 13624270987) (lf 9297843639466133225488) (lf 13624270987) (lf 13624270987)) (node (lf 96218744414351) (lf 8855364989270316662824) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448463) (lf 1157516374705487908) (lf 14027448463) (lf 14027448463)) (node (lf 69826975031351) (lf 9002893903664964468772) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 82208726765350394861289480) (lf 7526974227183351070744) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825541145) (lf 8855337970971087274030) (lf 3825541145) (lf 3825541145)) (node (lf 2023639) (lf 1157559257941311558) (lf 2023639) (lf 2023639)) (node (lf 14093889002893577273406) (lf 9224471026222716846154) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 10404369013426501156891) (lf 7600977376260437671960) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12819292319) (lf 9150548940839411433544) (lf 12819292319) (lf 12819292319)) (node (lf 8523604047) (lf 9002650696090946486284) (lf 8523604047) (lf 8523604047)) (lf 3260709)) (node (node (lf 100617059377319) (lf 7896107270340352737310) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 725157614727577612) (lf 1646665) (lf 1646665)) (node (lf 7181262891) (lf 9002776797980024717326) (lf 7181262891) (lf 7181262891)) (lf 3408225)))) (node (node (node (node (lf 13221798021) (lf 3441009) (lf 13221798021) (lf 13221798021)) (node (lf 792726454291169416) (lf 7822194198753371848744) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 58829174317131) (lf 725164211931660302) (lf 58829174317131) (lf 58829174317131)) (node (lf 16174932143) (lf 9002749782979330211866) (lf 16174932143) (lf 16174932143))) (node (node (lf 95117487743109) (lf 7527028265980833103888) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702673) (lf 7527055302971760164908) (lf 11879702673) (lf 11879702673)) (node (lf 7583965201) (lf 882796797234806822) (lf 7583965201) (lf 7583965201)) (node (lf 9445854497302812229816) (lf 7453367402570055188518) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14295474309) (lf 6420223625954293252120) (lf 14295474309) (lf 14295474309)) (node (lf 12685107355) (lf 9371864822732938641460) (lf 12685107355) (lf 12685107355)) (node (lf 16711885001) (lf 6272532570977943535624) (lf 16711885001) (lf 16711885001)) (lf 3449251)) (node (node (lf 12684861595) (lf 9371657643955939688476) (lf 12684861595) (lf 12684861595)) (node (lf 2105533) (lf 9372081009808703979598) (lf 2105533) (lf 2105533)) (node (lf 729169) (lf 9002758782482003574796) (lf 729169) (lf 729169)) (lf 3359023))) (node (node (node (lf 1188972293469110281) (lf 3449251) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 95669055742090) (lf 7822230227550390878248) (lf 95669055742090) (lf 95669055742090)) (node (lf 51132458688581) (lf 909805195020738574) (lf 51132458688581) (lf 51132458688581)) (node (lf 8255365235) (lf 7453367395972985421850) (lf 8255365235) (lf 8255365235))) (node (node (lf 43433863667727) (lf 9371765723749927010320) (lf 43433863667727) (lf 43433863667727)) (node (lf 1515701) (lf 7600977387255553949740) (lf 1515701) (lf 1515701)) (node (lf 1744981) (lf 882798996258062378) (lf 1744981) (lf 1744981)) (node (lf 69827243630651) (lf 9002893906963499352106) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 14429905031) (lf 9371720692151699734552) (lf 14429905031) (lf 14429905031)) (node (lf 8389107765) (lf 8855337977568157040698) (lf 8389107765) (lf 8389107765)) (node (lf 16846119067) (lf 7305649318299359805448) (lf 16846119067) (lf 16846119067)) (lf 3211535)) (node (node (lf 1319071) (lf 9371783744745506291740) (lf 1319071) (lf 1319071)) (node (lf 125907840344261) (lf 88521021857818) (lf 125907840344261) (lf 125907840344261)) (node (lf 1712289) (lf 9224281840953506480140) (lf 1712289) (lf 1712289)) (lf 3293509))) (node (node (node (lf 6198790635083801870468) (lf 3539327) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879686309) (lf 8043681228427855724584) (lf 11879686309) (lf 11879686309)) (node (lf 8117504253868195217548) (lf 882794047985975322) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135043461982617780) (lf 7453232293481722200100) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 113811198828687) (lf 9150512881256066826256) (lf 113811198828687) (lf 113811198828687)) (node (lf 16577454263) (lf 9371756733043346669614) (lf 16577454263) (lf 16577454263)) (node (lf 16443416773) (lf 891820487016497220) (lf 16443416773) (lf 16443416773)) (node (lf 68727731888189) (lf 9002920942854914785348) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 12416393353) (lf 7600878297068635340824) (lf 12416393353) (lf 12416393353)) (node (lf 8523341883) (lf 9372026955618059157562) (lf 8523341883) (lf 8523341883)) (node (lf 16980353237) (lf 9224137723566407106568) (lf 16980353237) (lf 16980353237)) (lf 3293467)) (node (node (lf 125906229436549) (lf 8043555122140730982430) (lf 125906229436549) (lf 125906229436549)) (node (lf 179226167328839) (lf 1157532865501102088) (lf 179226167328839) (lf 179226167328839)) (node (lf 16577781927) (lf 9076536752677232869390) (lf 16577781927) (lf 16577781927)) (lf 3490125))) (node (node (node (lf 7453250302387237781643) (lf 6862891436130552741904) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452175) (lf 8043735271623384268840) (lf 11745452175) (lf 11745452175)) (node (lf 14966972619) (lf 882795691481792545) (lf 14966972619) (lf 14966972619)) (node (lf 13798732086116386258998) (lf 9002902910864219226148) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 79724190736521) (lf 8855139800492854706200) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639145) (lf 7822347324439237607470) (lf 12416639145) (lf 12416639145)) (node (lf 5973401685) (lf 1157559258209747018) (lf 5973401685) (lf 5973401685)) (lf 17114783967)) (node (node (lf 102814874558603) (lf 7896134288639582126104) (lf 102814874558603) (lf 102814874558603)) (node (lf 17114325151) (lf 9372026963314640552008) (lf 17114325151) (lf 17114325151)) (node (lf 14967070927) (lf 7231817308207136849932) (lf 14967070927) (lf 14967070927)) (lf 3211559)) (node (node (lf 819750800968704134) (lf 8043699237328807100446) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 4899528713) (lf 1157515273583230988) (lf 4899528713) (lf 4899528713)) (node (lf 16980517069) (lf 9224254820455253835790) (lf 16980517069) (lf 16980517069)) (lf 3514795))))) (node (node (node (node (node (lf 1138823) (lf 3260771) (lf 1138823) (lf 1138823)) (node (lf 22542605918217) (lf 8043744273325080887326) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 882782497342234636) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980222125) (lf 9002920913168100835342) (lf 16980222125) (lf 16980222125))) (node (node (lf 42334217805837) (lf 6641539514444890226704) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719401) (lf 9150566937645734903848) (lf 3288719401) (lf 3288719401)) (node (lf 14966972559) (lf 1157533966891794468) (lf 14966972559) (lf 14966972559)) (node (lf 1144050661371723990) (lf 9224281854147646013476) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 114910844559501) (lf 6862900447727854010392) (lf 114910844559501) (lf 114910844559501)) (node (lf 12416524441) (lf 9372080992216517935150) (lf 12416524441) (lf 12416524441)) (node (lf 5973385241) (lf 1157562559563251828) (lf 5973385241) (lf 5973385241)) (lf 1056889)) (node (node (lf 120409073901723) (lf 9298140881439586730008) (lf 120409073901723) (lf 120409073901723)) (node (lf 466977) (lf 9298140910026889052236) (lf 466977) (lf 466977)) (node (lf 14967038111) (lf 6272631652368769122316) (lf 14967038111) (lf 14967038111)) (lf 3424553))) (node (node (node (lf 1171591) (lf 3178869) (lf 1171591) (lf 1171591)) (node (lf 32438747504683) (lf 7527055300772736909352) (lf 32438747504683) (lf 32438747504683)) (node (lf 1486246157188972619) (lf 1157515273717448718) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 139654084739246) (lf 7305658335394219212826) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 112711552966797) (lf 7379472327789397770256) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686353) (lf 7527082324569524437036) (lf 16174686353) (lf 16174686353)) (node (lf 14027432137) (lf 1157533967026012198) (lf 14027432137) (lf 14027432137)) (node (lf 69827377979499) (lf 9002902911963730853926) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 116560313417880) (lf 7600815246673852039192) (lf 116560313417880) (lf 116560313417880)) (node (lf 16845889723) (lf 9371900851529957670964) (lf 16845889723) (lf 16845889723)) (node (lf 67626341195851) (lf 9076437670186895654920) (lf 67626341195851) (lf 67626341195851)) (lf 3178761)) (node (node (lf 10551960982613844549658) (lf 8043537106642709839900) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 2105521) (lf 9372081014206750490710) (lf 2105521) (lf 2105521)) (node (lf 1827033) (lf 7453250294686092181516) (lf 1827033) (lf 1827033)) (lf 3375425))) (node (node (node (lf 92918464454791) (lf 3375485) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941055082509) (lf 8855256902879259574312) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432139) (lf 1107974028549603342) (lf 14027432139) (lf 14027432139)) (node (lf 68727329169461) (lf 9002902905366661087258) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 87420906365067) (lf 9297996761853464100880) (lf 87420906365067) (lf 87420906365067)) (node (lf 16443154597) (lf 8043708252224643252268) (lf 16443154597) (lf 16443154597)) (node (lf 14564368581) (lf 909820588183601185) (lf 14564368581) (lf 14564368581)) (node (lf 140204713140411) (lf 9076689890457726533674) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 117659959279750) (lf 7527055291976643887128) (lf 117659959279750) (lf 117659959279750)) (node (lf 12685107357) (lf 9371864826031473524794) (lf 12685107357) (lf 12685107357)) (node (lf 6241820749) (lf 6272640657369000624136) (lf 6241820749) (lf 6241820749)) (lf 3457297)) (node (node (lf 29140078370853) (lf 9298140883638609985564) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276964864197) (lf 725164211529007112) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1884388) (lf 6125012664882062114830) (lf 1884388) (lf 1884388)) (lf 3260743))) (node (node (node (lf 7379454317793767399556) (lf 6641512492847125954576) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 34637770743847) (lf 7600977385056530694184) (lf 34637770743847) (lf 34637770743847)) (node (lf 12322848423588720623686) (lf 1098966830100152346) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 66528440377399) (lf 7305676355290286866468) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 7600842271574581174406) (lf 9372080975723843518480) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1515577) (lf 8855274920576303972398) (lf 1515577) (lf 1515577)) (node (lf 14564384967) (lf 1157559257807093828) (lf 14564384967) (lf 14564384967)) (node (lf 16980549853) (lf 9224480030123436720196) (lf 16980549853) (lf 16980549853))) (node (node (lf 3959660571) (lf 8855274908481676066840) (lf 3959660571) (lf 3959660571)) (node (lf 8523341871) (lf 9150503904843137646664) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 9224281838754483224584) (lf 1826911) (lf 1826911)) (lf 3359007)) (node (node (lf 1026919682631049348) (lf 7600896314765679738910) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 118211393151111) (lf 909801900177178632) (lf 118211393151111) (lf 118211393151111)) (node (lf 8120770601) (lf 7453232281387094294542) (lf 8120770601) (lf 8120770601)) (lf 3424597)))) (node (node (node (node (lf 11074084997) (lf 3211625) (lf 11074084997) (lf 11074084997)) (node (lf 2751782921) (lf 9371927861033094037534) (lf 2751782921) (lf 2751782921)) (node (lf 7969930299079227113608) (lf 891801246301208588) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 138554572898476) (lf 9224470993237368012814) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 86321394720907) (lf 7600770206279531741200) (lf 86321394720907) (lf 86321394720907)) (node (lf 3288702993) (lf 9372026945722454507560) (lf 3288702993) (lf 3288702993)) (node (lf 5436465225) (lf 1157560355171254308) (lf 5436465225) (lf 5436465225)) (node (lf 1144050110474928310) (lf 7231889380094826070054) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 7674638256168252833928) (lf 7822131139562495524888) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1531963) (lf 7527172400960118521908) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 6124949611188743929864) (lf 14564384981) (lf 14564384981)) (lf 2105593)) (node (node (lf 981886983952629915) (lf 6641539521041959993372) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 96718788214909369626001440) (lf 9372081008709192351820) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778333) (lf 9002749775282748817420) (lf 778333) (lf 778333)) (lf 3244331))) (node (node (node (lf 1630343) (lf 3162487) (lf 1630343) (lf 1630343)) (node (lf 1342130966965354539) (lf 8043564134837543878696) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 120410416439435) (lf 765690004797399054) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974385) (lf 9224119719063502241818) (lf 1974385) (lf 1974385))) (node (node (lf 7527046286980976582794) (lf 7379481334988652527632) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1523892) (lf 7527109346167288709164) (lf 1523892) (lf 1523892)) (node (lf 14027399313) (lf 1098969579348983846) (lf 14027399313) (lf 14027399313)) (node (lf 68727732068411) (lf 9076707902657212792870) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 12282224793) (lf 6420241640352802766872) (lf 12282224793) (lf 12282224793)) (node (lf 16845856923) (lf 8855337975369133785142) (lf 16845856923) (lf 16845856923)) (node (lf 14832853147) (lf 6272586614173472079880) (lf 14832853147) (lf 14832853147)) (lf 3326217)) (node (node (lf 12819095695) (lf 7527055294175667142684) (lf 12819095695) (lf 12819095695)) (node (lf 46734412161093) (lf 9372063002007264231514) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810641) (lf 9002893890470824935436) (lf 1810641) (lf 1810641)) (lf 3506497))) (node (node (node (lf 92918464454789) (lf 3506557) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318390292621) (lf 8043618178033072422952) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832738507) (lf 738675003700289562) (lf 14832738507) (lf 14832738507)) (node (lf 139104933028053) (lf 9076707896060143026202) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 113809185431687) (lf 7822320286348798918672) (lf 113809185431687) (lf 113809185431687)) (node (lf 1499191) (lf 9371909854331165917228) (lf 1499191) (lf 1499191)) (node (lf 16443482325) (lf 1157559256062263338) (lf 16443482325) (lf 16443482325)) (node (lf 139654890217658) (lf 9224281857446180896810) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 10330573028833030774792) (lf 7379508360984463310872) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16980091061) (lf 9371873833230728282170) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 9002758780282980319240) (lf 6241755165) (lf 6241755165)) (lf 3408153)) (node (node (lf 160532187643941) (lf 6346436652957855711262) (lf 160532187643941) (lf 160532187643941)) (node (lf 1026937276964839556) (lf 747672307484598280) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16443547845) (lf 9076491716680959082510) (lf 16443547845) (lf 16443547845)) (lf 3162443))) (node (node (node (lf 13624254603) (lf 7600743184681767469072) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510351) (lf 9150503887250951602216) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448523) (lf 1125988427864424474) (lf 14027448523) (lf 14027448523)) (node (lf 69826975260759) (lf 9224137738959569895460) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 44531361898509) (lf 6420169582758764707864) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825639465) (lf 7527172397661583638574) (lf 3825639465) (lf 3825639465)) (node (lf 1827031) (lf 909835981346619425) (lf 1827031) (lf 1827031)) (node (lf 2089087) (lf 9076897071433748742214) (lf 2089087) (lf 2089087))) (node (node (lf 6107160603) (lf 7600959361861928157208) (lf 6107160603) (lf 6107160603)) (node (lf 12819325087) (lf 9371873840927309676616) (lf 12819325087) (lf 12819325087)) (node (lf 6376054863) (lf 6051171644292049518604) (lf 6376054863) (lf 6376054863)) (lf 3178789)) (node (node (lf 161631296618535) (lf 9297996769550045495326) (lf 161631296618535) (lf 161631296618535)) (node (lf 1035941177416278150) (lf 1107974028146950152) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 197920146653224) (lf 7231889366900686536718) (lf 197920146653224) (lf 197920146653224)) (lf 3473751)))) (node (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (node (lf 97318121808009) (lf 7379472340983537303592) (lf 97318121808009) (lf 97318121808009)) (node (lf 972891882211803272) (lf 1157560353560641548) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16175128751) (lf 7231862351899992031258) (lf 16175128751) (lf 16175128751))) (node (node (lf 112710479093899) (lf 6346436645261274316816) (lf 112710479093899) (lf 112710479093899)) (node (lf 7583703057) (lf 6641611587432091074604) (lf 7583703057) (lf 7583703057)) (node (lf 5436448785) (lf 765703206922960934) (lf 5436448785) (lf 5436448785)) (node (lf 113643749955258445950812216) (lf 9076563787469136674854) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12147957893) (lf 9297870665461944008728) (lf 12147957893) (lf 12147957893)) (node (lf 67624193450011) (lf 7600977391653600460852) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564368585) (lf 9224002615577585745928) (lf 14564368585) (lf 14564368585)) (lf 3318163)) (node (node (lf 85837127663781805736280076) (lf 8043492070646436053020) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548473) (lf 9150666037728258162766) (lf 1548473) (lf 1548473)) (node (lf 761937) (lf 7231871351402665394188) (lf 761937) (lf 761937)) (lf 3391789))) (node (node (node (lf 40133852274697) (lf 3309943) (lf 40133852274697) (lf 40133852274697)) (node (lf 102815948431499) (lf 7379508369780556333096) (lf 102815948431499) (lf 102815948431499)) (node (lf 119860593516682) (lf 1157532865903755278) (lf 119860593516682) (lf 119860593516682)) (node (lf 16174948529) (lf 9076563780872066908186) (lf 16174948529) (lf 16174948529))) (node (node (lf 25840603766799) (lf 9371729694952907980816) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325524299813) (lf 7600959372857044434988) (lf 64325524299813) (lf 64325524299813)) (node (lf 1753300) (lf 1125991177113255974) (lf 1753300) (lf 1753300)) (node (lf 69827243696219) (lf 9224480013630762303526) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 14429905049) (lf 7527046284777389129752) (lf 14429905049) (lf 14429905049)) (node (lf 4094124061) (lf 9150666024534118629430) (lf 4094124061) (lf 4094124061)) (node (lf 14967070875) (lf 6125057697579801018376) (lf 14967070875) (lf 14967070875)) (lf 3293453)) (node (node (lf 270365) (lf 7600896313666168111132) (lf 270365) (lf 270365)) (node (lf 178126521434181) (lf 9372081028500401651824) (lf 178126521434181) (lf 178126521434181)) (node (lf 2105561) (lf 9002902897670079692812) (lf 2105561) (lf 2105561)) (lf 3195205))) (node (node (node (lf 110511187435657) (lf 3441023) (lf 110511187435657) (lf 110511187435657)) (node (lf 12684992683) (lf 7600959370658021179432) (lf 12684992683) (lf 12684992683)) (node (lf 14027432077) (lf 765696601867165722) (lf 14027432077) (lf 14027432077)) (node (lf 139104664330421) (lf 6272640672762163413028) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 113811198697611) (lf 9371846788543219826704) (lf 113811198697611) (lf 113811198697611)) (node (lf 1515703) (lf 7527082325669036064814) (lf 1515703) (lf 1515703)) (node (lf 2007253) (lf 1157562554597195818) (lf 2007253) (lf 2007253)) (node (lf 139654822838458) (lf 7453376426261984362564) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 1777817) (lf 9371756720948718764056) (lf 1777817) (lf 1777817)) (node (lf 4228341815) (lf 9371927876426256826426) (lf 4228341815) (lf 4228341815)) (node (lf 16980353243) (lf 7453250292487068925960) (lf 16980353243) (lf 16980353243)) (lf 3522841)) (node (node (lf 125906229469349) (lf 6420241643651337650206) (lf 125906229469349) (lf 125906229469349)) (node (lf 1468220762757857351) (lf 765700456466169864) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1892551) (lf 7305649321597894688782) (lf 1892551) (lf 1892551)) (lf 3342667))) (node (node (node (lf 11476885643) (lf 5829873768000938803216) (lf 11476885643) (lf 11476885643)) (node (lf 11745452199) (lf 9150512894450206359592) (lf 11745452199) (lf 11745452199)) (node (lf 122609439695047) (lf 765702099425329185) (lf 122609439695047) (lf 122609439695047)) (node (lf 13798732086666477846614) (lf 9076680879959936892964) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 82209907429036952849072140) (lf 7600761203478323494936) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639529) (lf 9150485876150976970798) (lf 8120639529) (lf 8120639529)) (node (lf 14967038151) (lf 1157560357452955718) (lf 14967038151) (lf 14967038151)) (node (lf 14093889002893308837950) (lf 9224480033421971603530) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 87421711769739) (lf 7896125281440327368728) (lf 87421711769739) (lf 87421711769739)) (node (lf 17114325175) (lf 9150566955237920948296) (lf 17114325175) (lf 17114325175)) (node (lf 6375989279) (lf 9224011624975863758860) (lf 6375989279) (lf 6375989279)) (lf 3309861)) (node (node (lf 96218610196615) (lf 8043681222930297585694) (lf 96218610196615) (lf 96218610196615)) (node (lf 4899528773) (lf 725164211797442572) (lf 4899528773) (lf 4899528773)) (node (lf 16980517093) (lf 9224137726864941989902) (lf 16980517093) (lf 16980517093)) (lf 3440993)))) (node (node (node (node (lf 9597689991) (lf 3457393) (lf 9597689991) (lf 9597689991)) (node (lf 828755251310133384) (lf 7895981175048344272936) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 58829979639883) (lf 1157509776159227918) (lf 58829979639883) (lf 58829979639883)) (node (lf 17114652879) (lf 9076536759274302636058) (lf 17114652879) (lf 17114652879))) (node (node (lf 95118293082253) (lf 7600815242275805528080) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686313) (lf 7600842279266732589100) (lf 11879686313) (lf 11879686313)) (node (lf 14027448525) (lf 1157532867514368038) (lf 14027448525) (lf 14027448525)) (node (lf 1153058410315055288) (lf 9002893904764476096550) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14295670941) (lf 6641584554839210524696) (lf 14295670941) (lf 14295670941)) (node (lf 16845873339) (lf 7822347327737772490804) (lf 16845873339) (lf 16845873339)) (node (lf 14564270233) (lf 7231763262812585050120) (lf 14564270233) (lf 14564270233)) (lf 3482023)) (node (node (lf 103914386186381) (lf 6346436651858344083484) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515697) (lf 9371909876321398472788) (lf 1515697) (lf 1515697)) (node (lf 1056857) (lf 9076545758776975998988) (lf 1056857) (lf 1056857)) (lf 3391797))) (node (node (node (lf 1188989885655154697) (lf 3187075) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 102266125508746) (lf 7896017203845363302440) (lf 102266125508746) (lf 102266125508746)) (node (lf 42336231399437) (lf 909815644944941070) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007157) (lf 9002893898167406329882) (lf 2007157) (lf 2007157))) (node (node (lf 1215997190170869775) (lf 7600896307069098344464) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16443187381) (lf 7822338316140471222316) (lf 16443187381) (lf 16443187381)) (node (lf 64327403610181) (lf 1157532867782803498) (lf 64327403610181) (lf 64327403610181)) (node (lf 69827243499579) (lf 9076680883258471776298) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 100066162573446) (lf 6641611576436974796824) (lf 100066162573446) (lf 100066162573446)) (node (lf 4094009373) (lf 9150485882748046737466) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029609626) (lf 7453223270889304653832) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244303)) (node (node (lf 1319069) (lf 8043699236229295472668) (lf 1319069) (lf 1319069)) (node (lf 112713432342661) (lf 725156514947497992) (lf 112713432342661) (lf 112713432342661)) (node (lf 9445732885817342951584) (lf 9076897039547911536652) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3342661))) (node (node (node (lf 7379382255801213173892) (lf 5756068777307456864272) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879686285) (lf 8855337967672552390696) (lf 11879686285) (lf 11879686285)) (node (lf 1695823) (lf 891801247240732698) (lf 1695823) (lf 1695823)) (node (lf 1117027413064843444) (lf 9002758795676143108132) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 6420178585566483398790) (lf 9371873810140984098832) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1499303) (lf 7600896323561772761134) (lf 1499303) (lf 1499303)) (node (lf 1761367) (lf 1157533969039278148) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658288700) (lf 9076707919149887209540) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269787) (lf 7822239225953552613400) (lf 1269787) (lf 1269787)) (node (lf 4228309039) (lf 9298276008120105762874) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 7453367386077380771848) (lf 14832803997) (lf 14832803997)) (lf 3375389)) (node (node (lf 810742502202318980) (lf 7379481342685233922078) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 118211393167559) (lf 891801246032773128) (lf 118211393167559) (lf 118211393167559)) (node (lf 15503777959) (lf 9224110705267177717774) (lf 15503777959) (lf 15503777959)) (lf 3457359))) (node (node (node (lf 1155085) (lf 7379400270195359711248) (lf 1155085) (lf 1155085)) (node (lf 11745419407) (lf 9371900844932887904296) (lf 11745419407) (lf 11745419407)) (node (lf 122609439694991) (lf 882795697723179044) (lf 122609439694991) (lf 122609439694991)) (node (lf 140204444672215) (lf 9076689887159191650340) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 97316511015053) (lf 6198817661073102192664) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622839) (lf 9371873826633658515502) (lf 16711622839) (lf 16711622839)) (node (lf 5973401673) (lf 1157560357721391178) (lf 5973401673) (lf 5973401673)) (lf 9445881521099733975230)) (node (node (lf 120407060603019) (lf 9371873814539030609944) (lf 120407060603019) (lf 120407060603019)) (node (lf 516153) (lf 9298276015816687157320) (lf 516153) (lf 516153)) (node (lf 17114587355) (lf 7305604284502109274124) (lf 17114587355) (lf 17114587355)) (lf 3227943)) (node (node (lf 1035923583082487942) (lf 8043708244528061857822) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5973286981) (lf 747686058225090572) (lf 5973286981) (lf 5973286981)) (node (lf 16980517037) (lf 7453376396575170412558) (lf 16980517037) (lf 16980517037)) (lf 3539297))))) (node (node (node (node (node (lf 9262121092) (lf 3309923) (lf 9262121092) (lf 9262121092)) (node (lf 2751782949) (lf 8855419026968287068190) (lf 2751782949) (lf 2751782949)) (node (lf 114912455598217) (lf 882794047046451212) (lf 114912455598217) (lf 114912455598217)) (node (lf 138554573095116) (lf 9076707889463073259534) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 1206988891270283277) (lf 6862900443329807499280) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 3288719377) (lf 9298140890235679752232) (lf 3288719377) (lf 3288719377)) (node (lf 8191291231262545068174) (lf 909817295487451172) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144050661371723958) (lf 9076897052742051069988) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 7674566190327676371080) (lf 7379409281792660979736) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622825) (lf 7527109350565335220276) (lf 16711622825) (lf 16711622825)) (node (lf 8120901705) (lf 1157562559697469558) (lf 8120901705) (lf 8120901705)) (lf 1056881)) (node (node (lf 120409073868939) (lf 9372026936926361485336) (lf 120409073868939) (lf 120409073868939)) (node (lf 1056825) (lf 9371927886321861476428) (lf 1056825) (lf 1056825)) (node (lf 17114587343) (lf 7231862344203410636812) (lf 17114587343) (lf 17114587343)) (lf 3457321))) (node (node (node (lf 11208351879) (lf 3195253) (lf 11208351879) (lf 11208351879)) (node (lf 58827831894059) (lf 7600842277067709333544) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410416455883) (lf 747675606019481614) (lf 120410416455883) (lf 120410416455883)) (node (lf 131956832059566) (lf 7453232287984164061210) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 6346382602072256233604) (lf 7527046280379342618640) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8855234388183685070992) (lf 7600869300864496861228) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948557) (lf 909818389160312865) (lf 16174948557) (lf 16174948557)) (node (lf 69827377979483) (lf 9076689888258703278118) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 116560313385092) (lf 7822176175558769311768) (lf 116560313385092) (lf 116560313385092)) (node (lf 138001528610971) (lf 9371909858729212428340) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626072629275) (lf 9224011622776840503304) (lf 67626072629275) (lf 67626072629275)) (lf 3211529)) (node (node (lf 86441664369572614550798350) (lf 6420241642551826022428) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105505) (lf 9298239996915272777818) (lf 2105505) (lf 2105505)) (node (lf 1827025) (lf 9224137725765430362124) (lf 1827025) (lf 1827025)) (lf 3408193))) (node (node (node (lf 110510650499207) (lf 3391869) (lf 110510650499207) (lf 110510650499207)) (node (lf 11068316686594672508964) (lf 9150404808059149271080) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 114912724082829) (lf 1157560353694859278) (lf 114912724082829) (lf 114912724082829)) (node (lf 13724936103172250681428) (lf 9076689881661633511450) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 96216999387275) (lf 9371783738148436525072) (lf 96216999387275) (lf 96216999387275)) (node (lf 2007221) (lf 9371873825534146887724) (lf 2007221) (lf 2007221)) (node (lf 16443449557) (lf 909820594022334506) (lf 16443449557) (lf 16443449557)) (node (lf 139105067032763) (lf 9224263843047671382058) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1253401) (lf 7600842268271616311320) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 8043708259921224646714) (lf 16980091067) (lf 16980091067)) (node (lf 8389369941) (lf 7231871349203642138632) (lf 8389369941) (lf 8389369941)) (lf 3490065)) (node (node (lf 1315079681447624741) (lf 9371927859933582409756) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 954875284611965060) (lf 738665108095639560) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 2007269) (lf 7231817309306648477710) (lf 2007269) (lf 2007269)) (lf 3293511))) (node (node (node (lf 9597722763) (lf 6862873421732043227152) (lf 9597722763) (lf 9597722763)) (node (lf 25841409253391) (lf 7822338313941447966760) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322848423588720623630) (lf 1157559254988521498) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 69827109511255) (lf 7453250307880231714852) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7600842271574514024582) (lf 5829873772398985314328) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3825655861) (lf 9150422825756193669166) (lf 3825655861) (lf 3825655861)) (node (lf 16577667287) (lf 1107993268392067105) (lf 16577667287) (lf 16577667287)) (node (lf 16980549821) (lf 9002920943954426413126) (lf 16980549821) (lf 16980549821))) (node (node (lf 6107144219) (lf 9150422813661565763608) (lf 6107144219) (lf 6107144219)) (node (lf 8523341855) (lf 9371864833728054919240) (lf 8523341855) (lf 8523341855)) (node (lf 6376087639) (lf 9076897037348888281096) (lf 6376087639) (lf 6376087639)) (lf 3408159)) (node (node (lf 1368103) (lf 7896044219945569435678) (lf 1368103) (lf 1368103)) (node (lf 127007486173319) (lf 1157536164036034568) (lf 127007486173319) (lf 127007486173319)) (node (lf 197920146980936) (lf 9002758783581515202574) (lf 197920146980936) (lf 197920146980936)) (lf 3539285)))) (node (node (node (node (lf 13221568645) (lf 3260777) (lf 13221568645) (lf 13221568645)) (node (lf 2751766537) (lf 9372026940224896368670) (lf 2751766537) (lf 2751766537)) (node (lf 936859236700815496) (lf 1157533965281181708) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 138553767592108) (lf 9224480000436622770190) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 95117487743115) (lf 7822131135164449013776) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583703085) (lf 9298275998224501112872) (lf 7583703085) (lf 7583703085)) (node (lf 5436465169) (lf 1125990077601628196) (lf 5436465169) (lf 5436465169)) (node (lf 2039929) (lf 7305676356389798494246) (lf 2039929) (lf 2039929))) (node (node (lf 10537345157) (lf 8043492068447412797464) (lf 10537345157) (lf 10537345157)) (node (lf 67624059232299) (lf 7600959377255090946100) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564384969) (lf 7231754255613330292744) (lf 14564384969) (lf 14564384969)) (lf 2105585)) (node (node (lf 981886983952621706) (lf 6862900449926877265948) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564857) (lf 9371900865823608832078) (lf 1564857) (lf 1564857)) (node (lf 778329) (lf 9076536751577721241612) (lf 778329) (lf 778329)) (lf 3309867))) (node (node (node (lf 13356032135) (lf 3211639) (lf 13356032135) (lf 13356032135)) (node (lf 1342130966965370923) (lf 8855220874082240544808) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 119860593524939) (lf 765700456868823054) (lf 119860593524939) (lf 119860593524939)) (node (lf 1657395039200477232) (lf 7231889373497756303386) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 7527046286980775231620) (lf 7527055287578597376016) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1523894) (lf 7600896322462261133356) (lf 1523894) (lf 1523894)) (node (lf 16174948497) (lf 1157559255793827878) (lf 16174948497) (lf 16174948497)) (node (lf 68727732002907) (lf 9224281855247157641254) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 14429708441) (lf 6641602569237720039448) (lf 14429708441) (lf 14429708441)) (node (lf 9224227824150619963546) (lf 9150485880549023481910) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733373595) (lf 7231817306008113594376) (lf 121510733373595) (lf 121510733373595)) (lf 3178765)) (node (node (lf 8191210140627843104910) (lf 7600842270470639566876) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1459212463857270853) (lf 9372081016405773746266) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105565) (lf 9076680866765797359628) (lf 2105565) (lf 2105565)) (lf 3522881))) (node (node (node (lf 110510650499205) (lf 3539325) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879686315) (lf 8855274917277769089064) (lf 11879686315) (lf 11879686315)) (node (lf 121509793849485) (lf 738678859909857306) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104933028021) (lf 9076897047244492931098) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 113811198713999) (lf 7896107262643771342864) (lf 113811198713999) (lf 113811198713999)) (node (lf 65424767508519) (lf 9372026947921477763116) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810645) (lf 1107978974740693025) (lf 1810645) (lf 1810645)) (node (lf 1144052860663316666) (lf 9076897056040585953322) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10330573028833030774792) (lf 7527082313574408159256) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12684992669) (lf 9371900854828492554298) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 9224119709167897591816) (lf 8389369885) (lf 8389369885)) (lf 3424537)) (node (node (lf 160532187676709) (lf 7379454321087469649950) (lf 160532187676709) (lf 160532187676709)) (node (lf 1630279) (lf 747686057956655112) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 6125057700878335901710) (lf 16443547813) (lf 16443547813)) (lf 3195211))) (node (node (node (lf 10403045515) (lf 7822104113566684741648) (lf 10403045515) (lf 10403045515)) (node (lf 11879702699) (lf 9371864816135868874792) (lf 11879702699) (lf 11879702699)) (node (lf 114912858300559) (lf 747687700647411745) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826975260727) (lf 7305793448880598712356) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 44531361898505) (lf 6862891440528599253016) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825639449) (lf 7600959373956556062766) (lf 3825639449) (lf 3825639449)) (node (lf 16577650887) (lf 909835987185123398) (lf 16577650887) (lf 16577650887)) (node (lf 69827243728959) (lf 9224471024023693590598) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 50031738740763) (lf 7822320290746845429784) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325179) (lf 9371900862525073948744) (lf 17114325179) (lf 17114325179)) (node (lf 8523604055) (lf 6124958620587021942796) (lf 8523604055) (lf 8523604055)) (lf 3195173)) (node (node (lf 161631833489447) (lf 9371783745845017919518) (lf 161631833489447) (lf 161631833489447)) (node (lf 1035945575462789254) (lf 1157560353292206088) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8255266891) (lf 7305676343195658960910) (lf 8255266891) (lf 8255266891)) (lf 3318163)))) (node (node (node (node (lf 1351813) (lf 3375473) (lf 1351813) (lf 1351813)) (node (lf 6789194545579406164104) (lf 7527046293573482151976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1663051) (lf 1125988426924900364) (lf 1663051) (lf 1663051)) (node (lf 17114734799) (lf 7305649328194964455450) (lf 17114734799) (lf 17114734799))) (node (node (lf 112711552835723) (lf 6420223621556246741008) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702701) (lf 6862972516317008347180) (lf 11879702701) (lf 11879702701)) (node (lf 7583965257) (lf 1157518573862993958) (lf 7583965257) (lf 7583965257)) (node (lf 1153058410315284696) (lf 9224137740059081523238) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14295670937) (lf 9371657641756916432920) (lf 14295670937) (lf 14295670937)) (node (lf 67623924883483) (lf 7822338320538517733428) (lf 67623924883483) (lf 67623924883483)) (node (lf 16711885013) (lf 6051171642093026263048) (lf 16711885013) (lf 16711885013)) (lf 3350935)) (node (node (lf 10478164998020239958028) (lf 9150296715071022415900) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1548465) (lf 9372026966613175435342) (lf 1548465) (lf 1548465)) (node (lf 1056861) (lf 7305658327697637818380) (lf 1056861) (lf 1056861)) (lf 3457325))) (node (node (node (lf 40134926016521) (lf 3342711) (lf 40134926016521) (lf 40134926016521)) (node (lf 102816082649227) (lf 7527082322370501181480) (lf 102816082649227) (lf 102816082649227)) (node (lf 1679437) (lf 891801246435426318) (lf 1679437) (lf 1679437)) (node (lf 7986913395) (lf 9224137733462011756570) (lf 7986913395) (lf 7986913395))) (node (node (lf 43432789811215) (lf 7379508356586416799760) (lf 43432789811215) (lf 43432789811215)) (node (lf 1387172460931514421) (lf 7822320301741961707564) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1786068) (lf 1157562554328760358) (lf 1786068) (lf 1786068)) (node (lf 69827243696187) (lf 7305793452179133595690) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 14429708423) (lf 7600833261072361553944) (lf 14429708423) (lf 14429708423)) (node (lf 4094074925) (lf 9372026953419035902006) (lf 4094074925) (lf 4094074925)) (node (lf 16846119115) (lf 6272631650169745866760) (lf 16846119115) (lf 16846119115)) (lf 3326221)) (node (node (lf 270361) (lf 8043618171436002656284) (lf 270361) (lf 270361)) (node (lf 178126521466949) (lf 9372081032898448162936) (lf 178126521466949) (lf 178126521466949)) (node (lf 1777825) (lf 9076689873965052117004) (lf 1777825) (lf 1777825)) (lf 3227973))) (node (node (node (lf 110512261177481) (lf 3473791) (lf 110512261177481) (lf 110512261177481)) (node (lf 11611234445) (lf 7822320299542938452008) (lf 11611234445) (lf 11611234445)) (node (lf 13758931085) (lf 765700457674129434) (lf 13758931085) (lf 13758931085)) (node (lf 1135043461982748884) (lf 7231871364596804927524) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 113810124955783) (lf 7600977371862391160848) (lf 113810124955783) (lf 113810124955783)) (node (lf 16577405111) (lf 7600869301964008489006) (lf 16577405111) (lf 16577405111)) (node (lf 14564368581) (lf 891820483057057825) (lf 14564368581) (lf 14564368581)) (node (lf 2072701) (lf 9076689904751377694788) (lf 2072701) (lf 2072701))) (node (node (lf 12416393353) (lf 7379517368183718068248) (lf 12416393353) (lf 12416393353)) (node (lf 4228341807) (lf 9150666026733141884986) (lf 4228341807) (lf 4228341807)) (node (lf 14832853149) (lf 9002776794681489833992) (lf 14832853149) (lf 14832853149)) (lf 3195163)) (node (node (lf 99517413499013) (lf 6862963501421172195358) (lf 99517413499013) (lf 99517413499013)) (node (lf 179225630408775) (lf 765686712101060616) (lf 179225630408775) (lf 179225630408775)) (node (lf 1892519) (lf 7453223274187839537166) (lf 1892519) (lf 1892519)) (lf 3391821))) (node (node (node (lf 13624369291) (lf 6198808649475800924176) (lf 13624369291) (lf 13624369291)) (node (lf 105015105904783) (lf 9371873823335123632168) (lf 105015105904783) (lf 105015105904783)) (node (lf 13893198023) (lf 765702107411333156) (lf 13893198023) (lf 13893198023)) (node (lf 13798732086666477846582) (lf 9224254832549881741348) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 82209907429036952849072136) (lf 7895909108658213191704) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639513) (lf 9371846805035894243374) (lf 8120639513) (lf 8120639513)) (node (lf 16577650887) (lf 1126008769299300422) (lf 16577650887) (lf 16577650887)) (lf 17114816759)) (node (node (lf 102815008792731) (lf 9371864807339775852568) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819226783) (lf 9150666034429723279432) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 6051225687487578062860) (lf 8523603999) (lf 8523603999)) (lf 3326245)) (node (node (lf 127004935774343) (lf 9150485867354883948574) (lf 127004935774343) (lf 127004935774343)) (node (lf 40136939708425) (lf 738667307118895116) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175112397) (lf 9002893891570336563214) (lf 16175112397) (lf 16175112397)) (lf 3473761)))) (node (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 828759099802173576) (lf 8043555127638289121320) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1486237360290627659) (lf 738668406630522894) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15503843503) (lf 9224110711864247484442) (lf 15503843503) (lf 15503843503))) (node (node (lf 112710479126669) (lf 8043537100045640073232) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686289) (lf 7822203208151649861676) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 891803990382395425) (lf 14027448521) (lf 14027448521)) (node (lf 1153058410180837560) (lf 9076680881059448520742) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14295670917) (lf 6715371531134182948888) (lf 14295670917) (lf 14295670917)) (node (lf 138001394393243) (lf 8043708256622689763380) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711884953) (lf 7305550239107557474312) (lf 16711884953) (lf 16711884953)) (lf 3514795)) (node (node (lf 12684861581) (lf 7379454319987958022172) (lf 12684861581) (lf 12684861581)) (node (lf 1515681) (lf 9372026969911710318676) (lf 1515681) (lf 1515681)) (node (lf 663585) (lf 9224119711366920847372) (lf 663585) (lf 663585)) (lf 3424565))) (node (node (node (lf 1188989886728896521) (lf 3219847) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 102266259726474) (lf 7379517376979811090472) (lf 102266259726474) (lf 102266259726474)) (node (lf 12249052440094493458444) (lf 1157536164438687758) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 68727597867093) (lf 9076680874462378754074) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1216014782356914191) (lf 7896044212248988041232) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1548469) (lf 8043699245025388494892) (lf 1548469) (lf 1548469)) (node (lf 64327672045637) (lf 891806189405683745) (lf 64327672045637) (lf 64327672045637)) (node (lf 67627146502203) (lf 9224254835848416624682) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 117658348617862) (lf 6715398552731947221016) (lf 117658348617862) (lf 117658348617862)) (node (lf 8389107741) (lf 9298059835337991585850) (lf 8389107741) (lf 8389107741)) (node (lf 6241869909) (lf 9002749773083725561864) (lf 6241869909) (lf 6241869909)) (lf 3260687)) (node (node (lf 1319065) (lf 8043708243428550230044) (lf 1319065) (lf 1319065)) (node (lf 125908377215173) (lf 1157502079175065608) (lf 125908377215173) (lf 125908377215173)) (node (lf 942187) (lf 9224470992137856385036) (lf 942187) (lf 942187)) (lf 3162439))) (node (node (node (lf 7379454313395251101828) (lf 5829855753602429288464) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11611185293) (lf 9150485872852442087464) (lf 11611185293) (lf 11611185293)) (node (lf 52232104534087) (lf 1157533966220705818) (lf 52232104534087) (lf 52232104534087)) (node (lf 1135041811574325428) (lf 9076545771971115532324) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7600770206283894702214) (lf 9298140877041540218896) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16577388711) (lf 7822257252446690033710) (lf 16577388711) (lf 16577388711)) (node (lf 65427317907527) (lf 909834887673495620) (lf 65427317907527) (lf 65427317907527)) (node (lf 14020102025499227422780) (lf 9224281871739832057924) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 2080612379) (lf 9371765728147973521432) (lf 2080612379) (lf 2080612379)) (node (lf 4228309023) (lf 9372062984415078187066) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 9224254817156718952456) (lf 16980353229) (lf 16980353229)) (lf 3391773)) (node (node (lf 1026919682631073957) (lf 8043564129339985739806) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 113812943986823) (lf 1157533965012746248) (lf 113812943986823) (lf 113812943986823)) (node (lf 8121098313) (lf 6272640660667535507470) (lf 8121098313) (lf 8121098313)) (lf 3490127))) (node (node (node (lf 24740957921293) (lf 7600761199080276983824) (lf 24740957921293) (lf 24740957921293)) (node (lf 7010555477762724118670) (lf 8855401018067335692328) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13893197967) (lf 882795695575695396) (lf 13893197967) (lf 13893197967)) (node (lf 140204444672183) (lf 9224263839749136498724) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 97316511015049) (lf 6346391613663047041048) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416622761) (lf 8043735274921919152174) (lf 12416622761) (lf 12416622761)) (node (lf 8120901719) (lf 1126010965704917025) (lf 8120901719) (lf 8120901719)) (lf 2105473)) (node (node (lf 120409073885339) (lf 7896161310237346398232) (lf 120409073885339) (lf 120409073885339)) (node (lf 516129) (lf 9372062992111659581512) (lf 516129) (lf 516129)) (node (lf 14967070879) (lf 9002704739286475030540) (lf 14967070879) (lf 14967070879)) (lf 3260711)) (node (node (lf 1035927981128999046) (lf 9150512888952648220702) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 4899512329) (lf 765688905285771276) (lf 4899512329) (lf 4899512329)) (node (lf 16174915757) (lf 9002902898769591320590) (lf 16174915757) (lf 16174915757)) (lf 3162467))))))
set_option maxRecDepth 524288 in
private def p28529 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x242c05a89469e0b1e9c1c649f18b823c141154403893e100c2de49dd93e202e405b89dc93e327c405a8aee8f4b1e941c64fc783a20882201c403090d3f161ef80069f8701a40534fc18e421ff27dfc5a10ebe21243f94a2194920d94510479590921e52052c1bd0ac202940d14fbd8fe61f8e42487e28ff31c7c3fc85a09f77169424347db8ff61f6a173c2e70ce60e3437a87a58f4a214642988509f7321243ce4fb785720e343ce88490f4d3ed66408c7d07512fee48a864112252fe65fd8bf907513ece14e834903a20982647cc8f19220ea23b0c19705721d8441d879e992f325464b83a89f6300bc0034f099e123c6a7d7c2c302413eb62108f439e8608b27b0c5c11ec207b27d5c5d50b893e8e19f8fa29f53174c2e2473d90621cf27d3c6f70ba61a327d2c32b047d1bd638086f49f471c0c2a7838d032e1e9c7d0c8490ebd3e561c6881d103e1eaa7c8c4d3096d20663eb884910313e3e41888409efb01ac12880a69ef7214c3f44f5183ce1c2c38483a50742070c103821914c61a945304f4f8b720e9c1d280a102112e86385870917421ac435d86bf175d293e387870d14a2292c2ef8a4e97431c2c38487118e222d54357c6af16c11c4635c86a516a5036e0f3870f0e161c241d283930d961b34290830d06562e84311862508ba098c13f80db01b2120c23f85c50e223d442f98cf10b92172c6718f3f1e9d3d4666185c90b9632f477c8f4f87ea3df2789cf7b07ad1c563f787c68e231c546648cc3084a1f3c388877b0f823c4a38ac22f0f161e3c38887150ef61f043e9842519e23c4e1ed81f109ba0b340a247138e263c4a7a6c267045d300e78d8c669743174c2e1870b0e121b34195830d0d9614843878f8d1742334467e85f318063d347a5c70f0e121e2c3c787110e2a1dec3e981ed084a31e6131845d0c51300e101820d040e2fbc646800d0586078a5d0c70b0e121b2c7c68f4f0b861b3418685210e1e1c347c7862904c6300c63c878b0f1a1c44389877b0f82200c7c881f103da3d2c7a885e307a22ecc5d0866f0962170432b8f949ea33d3c38587090d9a0c342e1870f1f1e18a41318c0318f21e2c38887c10ef607c40f68f4b0f1a1c4c40185d50e1a16e42da83d909ba19cc33884b516fe102c2e084d11f293d2e33585e507b131e6387870b1e9608a2601c70b0e121b34195839303ce0e943878f8f0c5209fc13185c31e9e3e342ea870d18063d443488ccd1e92196463c8ef91f3f0ac47cec1ed039a3e6e7a987789ea3019c0f3870d0b7216d41d283a1004a3d64003840b197a004c1fa8ef90432297a601c5b90b6a16bc1d3839b03463d446668691180600647cd84d308260f2a601cc0319921c342dc85b50b5e102c22d8cbd07ea2d9621e8b649f37003c2698f9982a2048a7c7c70b0e121b2c29086cd0656170c7a78f8d08ba3e3c6648f930f9e1c443e083d707b60fd426e8cbd1f2f134c25a4f5980ce3d627c9c70f0e163dd420f4f8f9f1a175422e870b0e121b2c29086cd061a170c7a78f910e261e347c98f8f1f2b1c2c38486cd0656170c7a78f8d0b5e175438785b9074e0e6c2f98cfb0d22181c3048f9504be068c22d82c309a63d5a7cac1e70e1a16e42da83a507420e6c10c8f3f04c2115c2058ce307ea297a7c9c30d03ce1c3438585b90b6a0e941d08f490cae1964268821909620aa42058f8f0be6338c79f83f514b2297c3358a3e9f231f0c40183d707b60fd426e84b51f223c6c7c7878f0e2a1f4c2128cfb09a2338a7c8c5f309a6338a7c7c70f0e163d327bac4370c0d1e46387870d1ee91c5e38b87909f1b1c2c38485370d953d3e38587090d9a0cac2ea8cc30ba633d42e1830d0d9614847a78f8d0be614dc6784f8d845e1e2c3c687110e261dec40181ed1e36081c6798f4919093d3e2ea85c30e1e1c2c384826304ce18a461c845d08fe33c42f98f4f08493e2e2f98f89884a3d0c1174f879e620f5a7c2c7170f053e0e3c183db1f031c5c3e4473b907e1cea7bfc5b90b5214dc24384f1005a05127bec3d703da3dee3e387ef0f013de600780069eef005c0034b358e1e1c342f185e516693dd62f185e517413dce0078f1e9e8f3d1c2e04f7190621f423bbc7170eed3dbe2e485c49edb1c3c3858f5e9ed7073c7a987889ecb1c3c3858f649ed3047c0034f67803e001a7b2c2530c113d8e2e08f618ef620fc4004f5f8892181a7aec20703993d6e1fa83d69eb300540034f57802e04a27aac4d10cad3d4e41e876c8e5f20f43974f3b9e76108a781cf030fa13d46386870b1e453d3e3e987150f1e3d361168f4b848218227a4c70d0e160b1432c4f47900e3d042124f4590063c6a796c4231e5a0eca7a1c78f1e831fbc3e94f3f840e322279ec20719013cee3e985c10e2a201a79cc20719153cde388877b1e4f3c9c1574f358052001a799c42507b63cc678a87ce9e5f108c1db8f2d8f9a3cae41e87b29e531c3438484ef0d093c9e16681f09e4b00940034f23858e1962790c0671e3f00740034f1d80ce001a78dc6370b813c662e083db1e2f200478ac83f0f813c4e3c6822c9e231704782822e9e1f20c43c64f019e0208ba786c7131e17200c2e04f098e2e2022783c5c11e0b1e34781c83110053c060f88eff8f163bf641f877a9df71c3c38482750c492ca6387870d0bca178c5944ef9840e31e277bc3dd0815) (q (ReplayFast.packedGroup 6 0xe9c1d2812f026a283c02482eb06be0e340a8810d11c60a441468a8d1f8e2b3a0c8c233000d03ce384870d0e1e2ecc3a680f3130e1d84384870d0e1e2ecc158819101e216e41d383a50742054408688e301022e243d49057043e088401580171eae001c2698c1c8f5316e42da841500320ee409447618e121c343878bb305e21c2c5da8641067e153c07883a507421d840a881c3177e08841078a8c81e70bc40da850b029503c638587090e1e2ed43868bb300fa03c44c381b70a160bdc3d4801101e640fc0034fa38e1a1c242ed90728f0f207c3c3414f836e053a7aac70d0e163d525c3c83b0e9d1ea64e4854f20ba2e1c0a547438f520e320fbc6b3175103ce07980250b720e9c1d2801f021503ce00f80f283eb1c3c7f040f381e61c3c1d283a1043e07d40fb8fe082571c2431140f38e121c3c4718005000203c44c381b700fa2a340198291003e413c7d1871b0e8603e4079848f01662e5c7e2812a9f4700cc384870d0e1e2ecc17b850b036e409238fc74f10761d0a24ccb9f023a2caa095c7090e1e16e41d283a70216238c2da85a9091e126424a8b9716f62e24243844b081903c603e870b0e121c3c5da870d17661bfc2dc83a7074a1c7c095801f026204cc0129055141e01243448ba3021627240d982eb06be13fc2b8866b11c6153c19f8fa31f7e03c45f7471f80fa004438787090e162ed437f8007207e27240da854f067e41743b1871f109a1b8482dc70b0e121c3c5da870d176618fc3208b9f022e2caa82ac70b0e121c3c5da870d1766044c82a8b9f0c7e1c24386870f176604c409980490d122e8c3358d02a07f1c2c38780950126183260ec70f0e1216e42d783a7074a0e6c22d842b00e601dc2148ba90212068c7ee8b9711c6272450780b702c630723a9c7fb0ea5405e2d7905b17be16d438485b9081a2f6c3868b7f0e1e1c2c1d283a120ae088410f80170b9641d43038609202e3f1c12f88d51626116c3208c1301d6310c039903ea0eb1c343848b7f17d619041618b12a0b71c3c38687090b7216d42d483a5074200642e484130792112482d8bb316fe178c548821f0bae41dc2438622a0b7172400c85b90b6a104c1e484490b520e941d09075090e416c83bc70f0e12175c13e8624a0eb16e41d285b508261c3c38483a10c46175c82d507385c61a1a82ec33f032d406e320901a97b741745ed83fb19b941c6386870b0b8e195a82dc21f20af1c3c38490570bbe416a82bc70f0e12415c5bd4fc7874a0e847e3506f8b4241b63a7883b0fe91d1625d81228e3b1c743a2506b902e1d964298764a0d301e400350678b9240c20a7c14f170e065a417c83f105d418e1d38201027a03448315065874e0fc409f80d320c705d47ee506185ba0aaa5efc2c717bd417e0a88142a0bb0ffc5ed4a4994920ed282dc5e5151941662e781e2a0af178453150558e1a1c2c08981110cb5414e38587090e1a2edc3878bb50b7216d420a90518bbe2e02827c70f0e1a1c245d98a8d0bca2dea826c2e30d11412e0158006a0930edc823ca4903994116086810900e23c7a3a4c7210e91410e0048006a07b3c5c2e04761836a1d827dcc2b91f721d3280ac5cf0596005c0f24f038e161c247f64b8b8b823c0c2104b899712171c7f54b89a0860ac4385870f0c1a0904384870d17162e345c485b90b6a40f431f90451fd6170c2e486910bbe2d9c2058f2919d2405464650458e16410c38790450c1940f6821870b0e1e1834384870d17162e2481e904583b2181a821c70b0e1e1c243868b8b171a2e2458d8bdf0c8240f4820c5cb0c0d40fe0138006a07b1c2c387860d0482322c7f585c919ca177c2f0903b876640e652481ca97bf1c3438585c70cb12e1e3af88490e99207638e881c968b2d143598b8697b72f7c1fa8bda8f97207c3e55037808a001a81ac3a50742086410f9033801a3c7a818c019079940be008902d805a001a815c011000d40a603b8006a04f1d0c38d90258e9e0532811c3d920430ed480fcf2b0f7d407622d860ca0370cec37050199092211a783cf070459405e2dc83a7074a02840864b3996720eda80ac3af16731ef43bb81ce966f3e6c0f74a498eea22ee3f787ba80931c243878b370e1a2ce42ef8b310bc2292437f85b90b6a0abc15580490b921054018805700b222ec4af81b9052a126c809c2f70a1601460a7874f0e36206c31740498e1e1c2c1d283a10c12181c0e88221009201440038235012e3eca3aac7210ea940460378f248f3f212c38d879f056d403e1d9900d8b821ecc805c83d0ffd402619682aea00f18ec2e050058b9e3d22801c06f031d400617086869fff174c3114ffd8baa0fc27fdc069000d3cb621e8f2c9ff316e42da8015001210527fbc1ed007e1de4392c83d0e493fd638587090d9614ec06d4f818f063e041ec4ff3874a0e4c017802904fd3fc627883f09fdf01bc0034fed86561b327f5c70f0e16181a7f4c7090b0e16f27f3c55702fa068a7f2c36d030206ba7f1c5430ace3efa7e6c4a51f993efe7df81969fc31c243124fdf9b42099c6ca4fdd872616a40d74fdb82f6001a7dec5a11f7a130a7ecc5a10dea21443f84fd7837a0d141b483a89fab02e405b89009f9b0ee42064403893e15ec7e684030b7a109c7e9c51507993f466038c0b07513f3e1dc855908b53f362a8855307993f2e21384869f93) (ReplayFast.packedGroup 6 0x1016202868987420e94384870b0e1a2edc02485e11526087c34486ff85864182344c70b0e121c345db8049074a0e8411087628b37176479442e3a0720ed20c0c2612039053e008806b000d04be16e8144813f004409340518b361c2c384870d176e01242f08a93009204bc1d283a104421c24385805711ca1d1c04f80310e1a2edc02c89890a160bdc37f81b900a104be38587090e1a2edc0249051025e1c2c38483a50ec21c345db80490742087c3b1412f8e421c8c3858709002e001c3b580490b720e941d387610216239424d81b9029e2f7c3868bb70dfe16a41c9812f07ba2e9427f82e3035e05d40c0812d0306272c5b08689175e0cd43ce80eb1fc50b8e391870b0e1216e41d283a70ec2042c4728bdf0e1a2edc0248a11028a0b8c3ce80b5160a07cc3b1412f829e177439087090e1616e41d283a70ec2042c472872317be1c345db8b9b07e204bc27b8a11016e1e766218691188d1c86391870b0e12005c003876b0b720e941d38761021623940a78989006a00cc5c08a930f3a177482987a907ba1c840f990630f4d1ea683287a7824604841dc8fc701ad1e76384870b0b720e941d38761021623943b5803315260e8410f476b8ec2053c5ef8beb0e161c243868bb700920e941d085e10d222a4c5f7821f09ee41323b0c70b0e121c345db80490b361d8402b87638bc22a4a3b0c59b013e1d1c018870b0e121c345db80490dfe23940dc85e11526016480989888ebf172c7b2474f846618220a7c5b9029e16d4209859b8e121c2c3868bb720a201222cac5b5081a2f6c5c042f5889601b4054414f8e121c2c024870d176e177c5c085e11526015c47280590e8e00c4024849b0e161c243868bb71312142c17b81b70dfe014204fc0310e161c243868bb700920e9c2dc83a50b36165424d849311ca2e34084805700aa028404f807d1526262456889cb05ea0cf40a7474780921c2c3848293052a2a4c02b88e48e47012438587090e1a2edc82885b90b6a007c01684128e431c2438786288e37208438cc7fb0e8d05360db814c8dc3002c00346d1822a001a34ac0692055196e00c80068ae313c409f44998b9a3d520b7c7fb0ec5047e08f89c7137605bc4cd411f823e27bc0b18b5486bf0b1c15643598e161c2436842f18e161c242d785a90d9a14f215cc7210ed507de387870b02f3171c304411f82d20584506410f862e08b2078c70f0e12175431140ed880a0172024cbdf01da007c1cd80f10b5e0e9c384870f00922724076800b03ee068c3858bb5000e3f6c7f38b5b17521acc3688d0481db07dc07880ed021e304a076c0ed01e21c24387804913921c2c5da870d023e05e432d84db183a40b480b41798e121c3c02489c9023a41c208fc70d0e16046408d865a821f03b4384870f0b720e941d380f1021a238c0fb85af073601244e481a30b6a2fac0758c4300de043c4c3803516f6047c000801908b6103423c843502f2037a08fc7090e1e0e9c07885af073601244e490110345043e384870f0092043c4e440ed8e121c3c2dc83a5074e03c408688e303ee16bc1cd80491392068c5ef8beb182603ac62180ed00de2a340198987021f043c82a800681db03c4384870f17be07dc609870b176a03b45bd811f202d07de384870f009227243858bb50e1a2ecc31f86410931047e384870f0b720e941d380f1021a238c2d7839b009227240d18beb006a03ac4c38c43021e01bc79a40ed8e121c3c2dc83a5074e03c408688e301ae0e6c2d7804913922f7c0d1870b176a1c345d985b51f8e2cac3208beb182603ac621806f202e00a400380190829035e387870b0c19012638587090e1e2ed419f854f036a03c43868bb30dfe0e941cd80490e321d7c42380ed0572406c37086df165618fc5cf905b023e064c4c3815d0a160bdc0a5874b0e9e1c8c38d87e90fea0bc4567826103ee001c1ac80d7084e12c45cb8ba30ada1684270848f091a0f3c4718b7b008e405a06bc2b90e161c243878bb5067e012438c88470a9e1bfc36f80ed0e1a2ecc80d8b2b07361b8431f8b9f036a1d7c0c98359023e05741788acf074a03c413081f7000e0e9c5d4843502c6283c06b8fdc86b303c42dc85af09a6116a0fbc6a10e161c243878bb50b5e16a403c823503ed0bc638587090e1e2ed42a781b500921c643af86ff0e1a2ecc423901b16560cfc370905d0c7e2e7c08f82b901e216e41d383a5048201fc4718109021a007400380f30782307215ccb8901da012438c88470ebe1c2c384870f176a0cfc2a781b501e21c345d986ff0b720e9c1d2839b0c1a406c3708261165618fc5cf811f20ba020482288e283ef2d6c29e81f6852301c400340f38e161c3c30440ed8386012438c879d0e161c243878bb5067e1c345d980ed05862caa077c073000d03b632082f105710126384870f036a1c345d9874d0092261c28582f70295012607887090e1e16e41d383a50092238c0a8810c80931c24386870f17660d7c5d184ff0fe61d9c3858bb50a9e06d407886ff01e60df41758049025a054450785710b4206a407780ed177d03ce41c87090e1e03cc595870d17660d7c5d184ff05221e9c3858bb5067e06d437f838d20b61a543358049025a283c1ac82a916b50a46387870905220a345468acf02a23f1a1afc7090e1e03cc59587a70e162ed419f81b501e21c345d986ff0b72))) (q (q (ReplayFast.packedGroup 6 0x117401281ab000e318c1668c6b055219646668f1b100220fc3e0877b07ae07bc1fa8ef9003632f2635c2f1023304641564c6385e2001c155811502791f463e8822694e729cc53a85df14a93166386870920ae2a425d9c0250356039a35bc6b7045d2cae7c181f08fa3175c2e98a8d0fa2098c5958d01195633f42f8863b17652a062ef8a8097672ed47b04b2b8fa2098c54685d30bae170c387870b0be62cac5d9822f0f161e3441f88310ef6200c304900705e232cc0f881ed059a081c10682ab191a2fbc0eb8f669743340c24c8ce8965717cc2e985d7074a0e841cd8393196e341c62c8ba1061a2cac1174c598bae32dc2e98d070be6170c1d283a107360e4c2908bb1061a08bc3c68f4b1062081c4018c8f1e363d246824bb185e22ec2601c8090b811f462ea8a8d0ba6175c38787090c5211743e88d0119fa33c42f8863b1806307478c4c3f9002170260ec4dd0971300e6808cfd0c7617c4655852117662ed45dfc5c10c762004401883f10621f043bd884107b607bc33986c2976b0bc479f820d20662f9a5d9c2f1061a2ec61568025174b06ac5bdc007023304640c447d18e1e1c24314845d0baa174c2f98b7b0fa22e925bcc4dd07b52a2e5d88a8b0bca2de25d4c2f10b7216d42058f7308252e962e1870f0e16181c304843704821d3a3e8c5f30fa22e8e35e86b300a12e8617881ab031d1f4621287d11062200c2f985c30e1e1c2c3038609086e090435b874e9737004c0f046b78b821ab635b86ad00a12dee2e1870f0e162dec7ba842096f733e43e787d1107e20c43e0880307ae2dec507c3f519d5089e2d785a907360e4c197853d044e283c66a8cc918b22e8429385c30e1e1c2c2e98cd10c76181c21b8f3a941f16bc2d4853d07360e4c19785c30bae174c5078d0118c632ac67e8ba1062e08bc3c5878d107e20c43bd880303da3c6c79f8f4919f5283e2e985c30e1e1c2c2f98b9b0c0e182421b824104561e3c3c687ef10621f4c40184230a4e283a5cfc0091ecd2e6e2f985d30bae170c387870b074a0e841cd8393196e341c304824104562cae3c5878d107e20c43bd880303da3c6c1038b2b1a092e2621b84229657401464742278b5e16a429e839b07260cbc131822719aa332462c8ba10a4e170c38787090ba617543148cd1198611747c987cf0fa220fc41887c110060f5c78d83f5199a126465e42278b861c3c3858a8d044e181c30480a305e23c92507d00718d5272e1038a1e844f098c38787090c5211742d785a90a7a0e6c1c9832f0b861c2c2dc86070c1210dc22d8241044e1d3c6808ba1173d1d3e2f98fac844f0e941cd85c30e1e1c2c13187090c5218241308607086e11742e982271e922e2440387ef0fa61084680831718c50bc617880b30e9e170c387870b151a272c4e342f18b861c3c3858b2b05e22e6c03780730bae32ac06d8609173601cc03385b90b5e1c3c2e1870b0e9e0e6c303845b048201bc59582f118c6283c2d48393065e14f46808ba1062e2e7e116878d1062200c2e98cfd1e36126467d4b9b96560bc42e1870f0e16272c61f42f188ba1d3c20b8a8d00ce01bc2e1870f0e1618242e9874f141e17cc20b85c30e1e1c2c1d2839b04820984303843708421f443e988310fde200c3c7822d061a0bc47a48b8997120c5c6838f1b1a092e266018c6a96572cac5c4807300de318c3a78a0f0e1e1c242d785a907360e4c2eb86291956098c06d832f0a7a34045d08317045e3cdc3c54b898e9e271a5c0c3f507652cae2e1870f0e161824120874f141e17cc20b85c30e1e1c2c38485b90b5e174c546862900ce01bc131822b0c0e1e3c3c6843708b61fbc41887d31006108c29086cb1656149c5bdcd071e3612646824b2b98d63c6c24c8c66911722bc46b80bb11151d3e03885b900f2170c387870b0e1216a42ea84870e9e18a2568c0b70172277a079c5c301e5283e38785c30e16181c5078449199210dc1d283a107360e4c2eb85d3151a325c668806f18b2036c66a85270bde108c3e8883110063c6c24c8ccc959f170478b83d6951b16e42d48a8c941f16e42d48a0f00da019c546c9c70baa121a507c5c30e1e1c2c2dc85af141e116c3034a0f80e6271c2e1870f0e16272e21486069393277446549c78e1e1c241d283930c52188c4c3c5d704fd0196032800100c5238e14f8108908f0b64157836d0279104625782a50215103e20785b3082120e624e8fca8fd312942a985bc8f5312b408447a7851218ba32ac6550ab61baa3b5c33f0dbd1d8e2e483c88ec317241e647478a1e160424f85bc88830eb424884408e47009406e47218a060eb420046898a02052a0cbc1b9010215340cb4595836a0cf403f819681e3135425b40598b4241b40a5405180a21a2400e805900e21b8202cc051004a01640088f1d00a10166078800b0b5e16e402c859508b601440398f1f01e11656385870f074a0e6c2ca860c81e31c2c38783a5073603c406b8595a0820982078c5b900b201442d7845b0b2a11e407845958e121c2c2dc80590b290d667c081ee80b3016400c8723000d01661ac805101661c2c384870d176e01241d385b90b6a16bc1cd806700de068c4e581b50bbe17845c08a930826015c018874700b223944c4849b05ee142c81380f6880b17241e543598e161c243868bb700921014828427384e608fa178c2f106b1) (ReplayFast.packedGroup 6 0x4ec5bd446580923fd406d86670cda119467c8cf10bde1702232c70d0e1611841e88d01167a1aa45be406381b602cc3b685d50c3e098c17885c30e1a1c2c1d38fdd1df228c423284dd13ee08f415782ad059a04ec09a81f1000e1e045e187ef00c61f1c5b4843516e612c45ed865711a60f643488cf296d30bc47fa85af0b5214f435b49f7950e1db23f6c6910cf1119606d80b30eda187c7fa8ef9009228c42b983a71fba0bc438685af0b5219bc25c86670a7a105c2188a87047a3d3c46983d1091a13f423284e10fba207c3f648d393ee02dc4694a318e1e28c45b585e50bc22da25b5c70f0e1a2e542f18b6a8edb175461c8bb50eda174c659476d8eda0b3406d8bb505e208ec059870f0e12174c3148cf508ba2efc64784dd026a04ec1ed80070f8e2f0c3f780650f022fbc623c20d03dd1db65da82ab05620bc411d82410e1e1c242e9862919ea11745df84dd07b6323c3df8a45107a07a43b681c983921d7c6464bbf81b602cc2e185a9177d310e29c8434976b2ed461ccef90fa52ed62ea870f0e1218a422e82f1047e08ec06d80b30b861c3438585a91e062ed46528cb70c76310c16682a90cb232bc3488c3907b619e43e28833902a20ca621c0db016616a422e82410b8630e415582b1194a0f6c3df883d0eda1d7c0e78c72908720544214bb5874e036c05982f1047e0ca47ee870f0e1218a411d85c30b522ed461cc4dd177f12e441c8fea9143274c05a88a0976b036c2dc80b30b521c3c3848629090e0bc42e1870d0e162ed477c8bbf059a04d4154813b0cb2001c5e1806316e62f6c57a869119e62fac615c20d06b12f0e1d385b9074a026c0844bbf8092036c059870d074e16e41d28a4503d219a44e980b51142042c00f8c62976b3be43374af3991e1f4a539c021000d1f4e38687d294631c3c3868a728f1b1c343c68a4e8fa71f4c5798a310bbe288a542ca850bbe296a52cc20d14451f4617883a5074208643e8821e8cdf1c343378a589763170c387870b074a0e6c13084510c0d2a0616182ac8f231aa4547466f8e1a19bc3c88a8095eb27dc57a80b511a52dce2e18f6c81b7175c06d4a598cde2dcc2f08a589753073c5b8c5c120161db23e0c00b0829074e158865881b7175406d870b0e123fb406d81d30ba61f0259dcf1303e12a1e11880f294ff00947b44a2f9dfa1ed23e0c7c109720bc438787090b5e16a413d8629047e11fc41bc3290a79200680683b68f830bc4012800709ba1c3c384827b1df218a411f845d08fe0ca43e08cf919ea33c462f863b0bde149c7a347c18b5e16a429e84b705e240d441b87c118a632ac2f785271e651f061ed87c1107e1f3c4008049145e1ad435c85c0945f012451785c10c76109467e4a2f8e1617bc3528bb5150d21062f78527084920de25d8d0107b61efc41e87b3003200446758c19087a0eda0e9c5d3189620dc623863b03a5200e361879d9e1a21020e9cc2b1872036c2e1870d0e160e9c0e983291fba28bc16682a91762200c32c81ef0f3a1e0c3d188130bd928be25a82ab044f045c0a041d3988e30ac38682ad044e074c77c8bb1100631643338a5e906f311c61c8c2b09ba1c3477c8bb110060d6416682ab03a601243348a5e90070bc41fa83fb186a31ac5e1422781b60bc411f82af04c60b3411381f08fa71c3c3868a2e8f1b178459e4499804a2efa113c7830f4620dc3c087ef0f8e311c1ec867907ea12643ce40db844e036c2eb87090e161b341d283a107360e4c59d8c9681b7174c2eb80da8cdf1c3c53f40db844e2dc4384870b0d961b3419680db196614dc384870b0d9a0cb406d85d50d96148418682f10b861c3465585f3175240d4024878d1e3632bc32c82a90b8219bc522478d8be61c3c384880710061fbc41887d30f1a109463c822e96e31c2438582270d9a30ac59dc32d01b52c0e024870f0e1a2a2c3548a4f16ae179459d4a8b8e1e1c343858a8a94ff29fc3c88b7080931c34384804920ae31642f18b7e95e717842f18af4945f2c0c51785e515e530c629c84b8977f06ac0a24b3585c20aba596c2dd055d1ade7b484b6844f089c17886b7186211fc21a85390e1e11fc1788431074a0e4c1cd85c30e160cbc1568025000e182422881d704c1271e35886bb00a11ade11382f1138e11fc21a85390d6d201640285c0948b1c3c3868a45166a2cb42f08b2e8d6f0bc423f85d70e1e1c2431482630862174c1cd8393065e0abc1668025000e1adc65b8c53196617c418b863b1e211ade2ea843703e21e043c1877b0fde1e8c41f87bb10121e2c5df85f10d6d2efe005801919d62f6c1d94a47991a00345f749c78bae17542e98c4b188e30ac61c89c70be2117452382cd176207bc3c087830fde1e8c3e3880907ae3c6c1fa8c430933126461a4a478baa30e42e98c470c76175c615870d0e160aac157830d1762074c77c8c59148a19a454786a7177d2916387870d148a291c2ef8a3e9df31754647c2f10b7216d4205841318d7003c7b341d38bae0bc41d283a10432087c0e98f66984b3d8c0f74bb185e2081c1068c2517861f460068f66844f089c3e88c3119aa33242f785c30e1a1c2c1d283a107360e4c2eb85d3192e33446358263176200940d58c63059a0aa40f886590f063c246664c6b874a0e4c1d0839b0bae325c2ea8cc30ba6334417885c30e1e1c3438587090c52)) (q (ReplayFast.packedGroup 6 0xc347934c8d8ed20e3263cc521084931ce22e8f3298c7099c0f842d185a20b3c3d74c5f80320f2262cd03d07b1314e0a88c438016018261ccf0b04ce3c3c1154bef87ea0f625e1c26704552efe33c86750e020d84418c8310de52ed61fd83d88427084c0ee4bb38d22192a193c1ab0e450c7618e82ac863f0c7c19383a897630c34116408b81d6022a5d4c2b10cb92e561fb83d896f731ec3d74849841e072a41fc263107b18b4313483b8d2230fc417867890631fe442c48298ba20f32412c32d0559207e116830d055a0ac40e7481588c20f6a406c199002204a23fdc62f103a1fd2173c36105cd1fbe0da8fbe8fbf3f547e441d781ae075a3d3c7070f4d1c8624887208d1306dc34444418a8a11023b5c7030ed506560da8194832706d40c946f18e021bc2379c7010de503e60dc80f881eb06e407a414b836e052a0a4c1b702911b7638186dc8dbf1c0c36f462f8e0e18ba3d1c7fb0fbd1da63fd87688e6f1e8c39b472d8f461cb23adc7ef0eb51cd63f787348e571fbc39547dd903e1f723ecc81f0fb11e5e40f87968fd720ec3f547e590761f923ebc8490fad202e40a88288eb320543ac473390621cca403c83f10191c9e41f87268ffb20f441247f7907a202a2e0c8070b8116863fe85a08feb1fdc2d047f38fea16823f8c7f30b411eb63f885a0871b1eb41c647ab8f560e32095c70f00c604aa0d2c1b30349069e0d981a681ef06e407b41a9836606a241cc57b10711956385865491c7070447147a983821ea217ac01505e92dd60168ff096e714547e64b6b837a3f9a5b4c1bb1fc92cee2528fce95e7004c7be410d83820432083c1c1020d042e0e0810a8213070408441a3837a068a546c5f308451a7e386869e8d3b1c3434e469b8e1a1a6a34cc70d0d311a5e3868696835f06ec0d746fd8e121bf2375c70b0dd51f4e03587d28823070420840a5869e0292543c0790869293e06b8cc2948f175c77d4a45803e417a3c2c83b0f091ebe1c685a11f821eba3d8c38d0f621eba518c1ab01bd28062ea848300520fc24ffc20703dd27de0378bb290a712ec1da479b90a61e6a4e3c01d0dc1236e1eb88d39e2a1dba450cb7103951ffe3ff85c084e701c4139480980ea0ca411f412f805604ba3e9c25704791f4680f83d88f8f3cc421247bb86520aba3d9c3f50f2340841eb478da03e0eca3c1c5e3149d1db60f78741859a0aaa334c0630e1a1c24800446580c617121dfc07104790e9e0048ffa85e30fd41d740d780c61c24387862504f6035c2dc86230b52121c0c7c079065214e415784b90272063a0ecc0630e1a1c243438685059a137459540d78e12018c386900101ad07563f7874081af018c2dc87090e1e188c2d4862504f6121c2e2807904c6117477d80d7196633d42e48ce907ea0f5c3e387ef0f0207b4103820d148e3d9c5f740d780c616e4384870f0c4616a4312827b090e1714781807904c63bec2da83bf05e2329465b863b0b92102c64e83f501ae090411882ad056207540ec8b030f1a31cc4e38ba885e316e438480630e1e188c2d4862504f6121c03c8efb04c617141df84331e060e9c7ee845d0e16119425882f10eda19a41588f690586045c00f814117b618341668b3b048233e4642863b1ea22ea2334c0630e121c3c312827b0b72188c2d4848700f23bec13185c5077e19a4156477b80163d9a3b6c4d308cb018c384870f0c4a09ec2dc86230b52121c03c8efb04c617141df8f0308ba16d425a84dd08ca102c3b682b103aa1dec67c863b0cd208f412081d9190a081c5d489c7149d19a6387870b0cd11dee131870f0e162cac1668669055d1db603187090e1e189438582ad0cd308c43064465803216e42da8f6708260f1a1dfc5a908ba10dc41c84b9096e137425d83c1077e329464e83db07ea1efc79583ae877f12ec26e83bf05560b340f88b2b0f0233743f787bb076d0efe25d82b11ed20b0c00f8bdb077e0f546428cdd040e41221dfc7bf0f8e20f43f787b30f020ebc79e81ec83ab0e941d081d504310bc62dc85b5077e102a0ebccc307ea32f20e4ca01016a237208dc9ff016a236a06dc00b042d018e03185d70fa1018e2eb85d502360e941c9806301b602cc13f85d319a232cc1338af28237018c06d80b3151a17547c683a50726018c06d80b304fe0bc40eb8c310a7212dc64787d308ca072409c813b0316046c00341c9991e012429c80630b861c3c38582ab148a19a4337876d039218223b6c2f10a7212dc7b384d317b519be386870b16fa1a9c5ba41d7874a0e4c03180db016609fc17883a70b720e6c7ee832f191e1f4c23281d7021603cc7b3446599aa099c65b41d78fa61c3458181d70bbe178c45041d796060124386870b0cde2bd20e4c1d7176103ce1d385b9074a042c004810880c7175c06d80b30eda018c2ea8ca50c3e0bc4386870b074e3c0c77c8cb7009228c42308cab0862310c7ee8a87047a2c0c7a780f30bc6177c23240f396060124386870b0f05018e7fa80db01661db42e980631a0e175467a861f04c60bc4386870b074e3be40248a3108c233f42188c431fba03cc12082311e9e0abc1568b03059a0ac40f8877b107e1dbc0e4878391a619be3c685e10d5229820e4c5e3039111963c88a5080c71db42ea861f04c60bc4031832918860abc15682cd03e2323c3c18a310f462024232866f0272) (ReplayFast.packedGroup 6 0x1ab423281d90c7217bc0288cbd19d21d7c3488c3f100e17b45238f3d19390146356846503b2014435080c103ea1c3438485af0b521ad47f98cd103021a445bf866f0d2a14f235ac5ef03b218e435080c10e1a1c2c38485af0b521ad43488b7d16fe1aa4337883716791ad6387870b0b8222ec1d98437087a183412b8c148d5b076431c805103ea018c11185f11fe60fb422e8f7d0d590606060870f0e1616e42d7845b20820602356c05103ea3fcc23281d90d420304386870b0e1216bc2d48cfd0d222df45bf86a90cde2cf429e81870d2a3ddc0c041d980a203045ef8cfb1a0617bc31d81d910ae33346018f0b0ffe1ddc7b88f2b0d5a1ad467285c917123faa35ac70f0e160ecc21b8beb208a1832356c1f50e1e1c2c29086b50462183430484370b9212dc3568ce48d6b2e8c38587090d69215e645875f19991ad65a086a7167d014623280508d5718ec5d041d98be217046018f410e2e1aaa028c0c101ae0764028863b0d6a332465e8ccd0bde171c386870b204a195a35ac5f1018207d413187ff0b82300c7958f410e2e1aac6718cfb1fa21c3c385860d20e210dc356c4bb075d1aae2f881f504c61c3c385822b045e09045d18b890c19014606b80c103ea098c67e8cd10bde0a4c7be86ad00a23e22149c0630e1e1c2414941d981ae0304031870f0e1218e40ec8cfd19a217bc7be829388ba188a0ecc0c10d421c3438485af0b521a445bf866f0a7a035c06081f500c616e42d4812b1826121c679818081831c3438587090b7216d463381d90d6a035c2058c0b01821a844f88c0f0be233443488b7d0d4a2dfa060cc6703b21ad460586ab190a04ac22e85b50b72102c0fa82630e1e1c343848f8d1a0e1a4423f8b7716fe312c1eb87bf0f861fdc39e85ed0186030414983670aee126c37988570c5d2cbe16e8b2e990b3e3467c46ab8d6a319c7c686aa981707d435a80d71f46302a607c1d70be21aaa605c0630e1e1c241d2839304fe11fc31149f183b218e463386b503ea098c387870b13e2172c3038609086e09047b649f183b218e46058c670d6a07d4131870f0e1627c4306843708a2403c3ff8f2b0766303c64282431ed9403e0eb900e93e3076431c86a118ce1ad406b863d03ea0e941cd8261200e11744f88a4f03ae405a4f8c24104c627c2640c3f5159d302e63386b501ae07640fa82630e1e1c2c65e8c0b0c1a09046408f8d19d618e44f84cf381b21a52640c0d7197a17c48274c0b99e6319c64086b501ae32f40ec81f504c610dc2288c0b048640d4827cf8d19d540d606b8cbd0c7217c47b64cf380c6304a33ac6910ce91ad6031870f0e1211dc31141d9825611dc095845d18ce1ad45ef8ce501ae33cc66683f50be207d41318acf0c7640d468181d9195d413638a83d6a08b09040e5503580c61c34384863b20e6340a35acbdf1a0a319c67281f504c6018c387870b0e1240d4666862308ba11dc67983f507ae1efc3e18f2b1e1e411430682410d6a08a2822cc6719ca40fe21b83b2a06b40e481e8427206940f60fa870f0e161c2430682310d9940e638587090d9540d629b8a868fdb18dc3f6503389763d42816c02307dd409e12b806b0475166e68286370b36341a36dc5b90b6a1b6c0c050258976403680683b4a03f2f7c6664f7d8b823d0460187170e1e1c2c5c58425086e2e8c7be860c904719dc4198804902f13dc1f846db801a1052144c2890f4e205c410882310a21ec43fc86db0de5407659b81caa03730fc40385ec9f0f3e1c210501799aa333431c8acea0271cb43e44fd1848208aa42bc81d10ad33c65c3814c88cb17242324a0f99e20fd467146b5861a1b32355ca0f19f1014635586b500a10606387870b0b7216bc1d2839b030132161d283a107360e4c7da83f51909303e1d283a107360e4c60783f51fa1402e1fa903aa00f01b422884309edb035c78585c11e1e22ec1158cbd03ae0eca79cc2431141319e2e48f6c8f1b0fd43c683d69827172c2e24bd1841e081c5e841f580c607d25f5c1c304063ce41078caf17d604ac031802f03fa098c609847719f5304e22e870f0e1610dc30682410e12401c6098a47001233342f9822b0f1e3d0421285210d9634142938ffb18cd401e21b843d19ca17247f5500585fa1a721c1c1b90fea1fcc38e8b8701ee0e0c0a65001800a000c0848107054201827f8c1a30696049a7f6c55d1fcf0d140d14fe58aa214f21bbc377035d30d66198c350b793f8e34885e89fc30a6c08641fb85ba07ea7eec00d03c91cde39b87d49e9f12ec7a74fd5817203da7e7c4dd1f9b12ec25a4fcb897612ca7e4c53b09713f1e2c481ae86930d2414b83a89f8317541f64fbf8d2217b2324c6910c913eb612089f09f2705440934f7d848208b27bac7a50de53dce17f821e9ecb0b141554f5780263c7266eccdd0fa902c625d84b6815b02c400180ac9eab0bf434d4f5189e212d27a7c521096d1dc61f9820320751c4e38987709e97019c8154c8f84ce323c7a64f499e1617047b888bb08463cfe29084b709760eda79bc4f109713cd627883ee9e67133c25b4f299e1a0f6a793c4dd09693c3626e8f0c9e3f14ac29985bc9e37132c25b4f199ea632ca78bc4d109693c3629084b89e131c9c01e4efb833a062277cc71507b133d639b87bc99bb1c5c1154cc385ee1eba659c2050395329634885e6991f)))) (q (q (ReplayFast.packedGroup 6 0x50a335c53708650eee77e8f1507b219ac0f74107821a041c14d83ba967b1a047aa4b298a221a72581c4f309692b8e183869e832b153c80c8fa10f2a1b7c0ca831704910a3e147862e951f160c1ba86830df92a2e224843094a30a940864191841a17b40c881ee8a3b143c28e8142949f00440904817805a205a523c58516d128c628f869e941f14dc25b49f180d608ec1b5823c93b7154c2ac84b693b302bc0548349853e042a024c0490691275e0248f1e863f012418f47e980921fa23a3c0490e8d100e0248402938b01247eb45bd809216f21d4c049075126f6127823a935317c478848a1886e215e22e84308d471a8c505483795d22bac3538ae2906b080c45047138e26073a3e0c8bb10551e763ce86c08f07411c1da476580da40ba3afc3670de51d762bb83670f5d1c3e4de89fb02c22d0a2efc5df135105a64c589db02d2275a386c0b7016a08ca385c0fb00b91c2610681ec8db711747a346d1862e08ba35ac06f14611ab631d85c08d472d4c0b089c48bbf058c4ec45b9840e3d822d7c2dd027916a603580aa8b373d043ba44659ea607321f6cb7103990eee038823a874b22ec1da43a180d20664057439b803a3fba1c9c20506b107de03b8539086507d635389ee834b01e411e418180f208fa095c06d089610c208ac4d5096903ce039877a81af11847c340cf804a3d5a060c2511735018e3ae87650349017e01683ec80a31ff43ff40498e1e1c2c0fa80c100a20fcc02f80cf01e63404031860904621194024818116061aa43c14063819e035c031805107e6030402f85c919c60ffc5f380231e6903ce78180cf80be030402883f303ea018c2e285c901e6283a02fc0cf00c601441f981f500be03ce7f98f3480bf018c7b780f30ebe0e941d080cf00a203042dc85af07360e4c22d806b00be3ed41ff866f1795017e079843700bd03ce028875f074a0e84523821903020fcc02481f50e1e1c34385860d207a08c41dd8b030d52178c2ef8a5080bf07dc2cd8a47025611745c585ef022a03cc02f8c9d1fea33aa079c1f7195e3fd4682405f9e560edc7a980510ebe0e941d08a4704320604067812b09060fcc2dc805f0c8a042408580f3039a01ac01180610da22ca208aca47025611740fa82630ef21f3420f85212072075c65b405f80a21d7c1d283a1148e08640c080cf07e63d4c79583b70c8a07345e88b290046017c08a80648b3701443af83a50742291c10c818107e6012406786a31e06166a0ebc20703d906061f9870d0e162a2c2f185df151d033e02880d703ae172c2e48bdb03020024095805107e603040fa85b90b520e941d08487019e1ab406c821900bd075e0eb812b0d5b03042dc85a920ee121a0ebc0d700a207d4131870f0e160e941cd839304fe04ac7f580d90c12117406a8437048208cc0eb845704c2006c00346ab8f860f5a334c6370b8107de060870f0e1616e42d785c703ee181c2dac25708b511963af83a50742291c10c40518cd201421f2c45d165508ce2f98232877709040fa82630ebe291c6488cb70527081c0e581d99f3607b20c8cf8510250146028846503222f7c682419180a2119468381d903ea098c387870b0c6e064466a85f31e163c3c11582410c1a10dc1498b8a832301442328d070d22076406080630e1e1c242d785a901ae17142e48191077601ac3e980110652001c29e84b907ca188a1ddcceb0e1a16e42d78c1908b62d920c8c0d703ea16e42da86ab082a1f4c011800b03220eea232c1d908ca0764384870b0d9a0c340fa82631e061ab403187090e160e6c1c986cb0a763fd438785a9074a0e8464b862320ee06bc16e8f7e8d5b17cc788446583ea098c38587090d9a1b2c18685210d5a3c0c2328cd08d5b18dc384870b0d961484366830d03ea098c5ef8f03199a11961498f8a83b303040318cfd03b218dc67d84218b8e17120ecc0c108ca338c0288d0119fa07d413180630e1e1c2c3848ff50d9a304c655830d191217142e38cfb0d22076445d83b3076a10dc25d860d207a12d41208cc909ba08a43c58789105e3d4c33c81cf077b0b3413ec2b105550766348830d018207d413180630f1e204441588350bda080c1078be70042002c0ff8007059a08dc33c8cc909ba08a425a81c509762eca028c1d900a217c42e483ab04fa07d4131870f0e163eb4304423399ba1082028c1d900a216d42dc840b044607d47f98233000e1a8406080630e1e1c242d785a9030201a429e862307ba12e2119c0c11ff21b6a0ecc05103ea16e42da81d901ae1aac3e983bb04661ab43e085c9077a3faa356cfc502550eee060870f0e1616e42d7860d0c120eec22d46ab81ae03040fa870f0e1616e42da85af046e08c430686090776105422d866f8046410a1efcbab0d522d4213ec6390d5507660288cd1203e18ec0608cc90bde07d4031870f0e1216e42d4869103b2188c22e83df04fa121c1ee80c1199217bc78588051ee2202c21285210d4e3f2c32343df88ba0e941c9827f090617048268a4e83b31a440fa80630e1e1c241d28393100a170461f88330e2a201c33b85ed059a080c311845d03b209fc24183d7149d076638480630e1e188c06081f50b7216a413e81ff07be121a028c46503b218e406081f50e1e1c3438587090d5a01446718cfd19921a445be8b7f0d521a9459e85c1046222ec81f860c80a3) (q (ReplayFast.packedGroup 6 0x6ec0de818d18da0d7c4c349b988fe10d24d4c69116b9261e632863904c626a24b3c0eb178925962d5839111c31a0c37e41938cc206ec0de818d18da0e642d8835f0dd6064c18986a9141615dc0d3876910b21bd20c9c1bb037a063463289e9136e2d4c1b385770a9e1b640c946ef87460e444c34693852a18ba32ac5c7118206ec0de818d18da2cb45a289bb0ad21a9c32a88e10b8a16dc1cf85d30d3a1a4a32ac1bd0732150c32a89b88d2706ec0de818d0ba631a44608bbb036206fc377896712ca1a4c3fd46ef9182088c5ad81bb037a06346368bbb0b6e0e7c0d883a30722174c634869d0dde2a5c13f80b315ca27ac5ab81a7052a126c835862e95cb06c41cc850b0ff619545ac4a9795ca2a5c5734b5b918206ec0de818d177616dc1cf81b10732098c31285d30d3a19545ae8b59152f142c3fd48e198a207040dd8a9711c2099c60d80e3169b184c2e24a978c2a1712470cae90bfa17ec4708a9693772eec2db839f037606c40de81bf13de26ec4b4856b0a8617142e9869d16be142c3fd8b5b0c2618545a6905315d51fee14a849b0ff52d160dd81bd031a31b435986bd165a31441cf839907460ab432a82c51527313c10c8207152526ce2858cc291cb01b4228843291c309040e081bd015a2fd4041807f1365237e19c806291830e640dd81bd031a31b40e088c10caa2312460c1bb037a063463681c1073216c446088e10d52237c1af86ea8cab0ab432a84b6918b231435986a7118d231646286bd11c91d9e0dd81c10e451d163a283b68327069c0c9876696872d0c5c286bd17192d0e5a286a70d522d0a82acf431f0d402e103900a941b1184133823283eb07d435986a9141907d60fa89e8a0a7098c0e081bb08ba038c82941939f42064a829c0b918351d7e2bb875e95c714140a549958ea614244ca46538b6e06ec17982ef13a227843298ae2a08f16dc1cf81bb10b6213c37886610d3618f432690468cfb16dc1cf867d0d3941460dd81bd06aa0d6c4f1867f023d413e2db839f0d3919fe2db839f0cfe1a72823c6dd1415265601a814c8fd705ac4ca4683855e1a0c25c44e38fe61fac2714a098eaa052a4e1c9c302c22822822c1610a9e282a821c1bb037a06fc487816111f141060dd81bd0d7a1aa4351503f85be0aba81ec5150b790c6e18d82aca0730c6415650358486072a02ac1b5037206cc43a8055132131661fa8c58a04b06d40dc8086979b083c1038bcca043155c0d1501f8606194c34f5019853e043280bc4490865403e13d823e9fff3ff43f48fc08e270fbc24f83f08b7f16fc3894ff991c6128c257862887ab40841ea4ff58866127421a46d38dc61b4a7f9c8070edd3fbe2c586fc9fd709dc13683a89faf0ab417c82ae98170da40f28c0b20b12dde24e89db09722ddc25b4fd18766106c1eb4fcb899213a425942db864a0b6c1574f2180123c827e2ca8b0af610ca7dac02901bd3ebe37b8ffe9f5b0b340a04c358b6216ec2d585b7186a01f4004841517820ffc0f54fa3838206fc0048a3f00b93e6e01280de9f1b16dc0e085bb037e016c032800f081511e60e081bb005211e406f4a3f804616dc0e085bb037e102c51f80649f1314e462e41d9840a07646594f87840a40ea7bfc53917e93d0e62e83f71789301e1fb81ea8ae306ec0df857097f333041fb8bd4977b2a342f98f4280c7018c0c94a3f873e0e8c1108021043107ae00881eb000216ba0f5c019180e00041cf81c103760e641d18391037e2ff406d8065177a005c5fc82051132273c51f8f7f1efa07aa7bfc1bd037e1e043bc88bb1ea60ed40e684bb1eef0ac40924a3f8002000c0e081bb1eed22e60e081bf147e255c01988b89efb0b3409e4f7784c602d406e8bf281b70e7c1d1801701b53db61ff83f517b93d5e17f82f903fd340e1ff8691076a340c2f640e58026097c0f240e381c600140724f5580b6018425688e29e7b0aac1a082ae9e3f0be42e581e28e3f018402d850f095a16f207bc14d0e3e03da78cc2fb053207cc10f4f039e060abc1b681af1a0f13b46834f0386e604e40d78d078afe12e228ac5150a1a0fba682c34d0ca9340e45d88109a0311fc2184cfd8a221a5a67dc725007d33e6009845104be02aa355c73d0d5533ce1bd858b035d0946251810c8183094411d823d13e20302675c57d0d921bf2674c37106d20602672c3750df91fa62bc87e899ab10f41d94cbd8b0a0dda060c01304a2030465e8cd503c9338e03a823c99bb098c11d4cd586820a641d44cd18e4e1ed41da4ccd8e5e1ce2664c3ff076532f6128801301820bfc0f24cb781d600fa657c4f7028532ae03c8430842700341094c9d8d0e1a34288869e99231cb43de4c8b87ee0eca5c4cb890bd932262bd85810971321629b84b8868708fc1a1823a98cf175c3154c4b8a5216f260cc833101d1fa628787e8982b0bf4210869e981f0da4605c2fb17d70a741a183a88b5f06ec0df85ae97cf06ec0de832903112f7e00b81bd037e3eba40bc5d9102d2f6e1f9806497a33c643bc4bcb8032048a5d1c1bd037e048a414c01b069a17ec32a882897431824305834d1737157c3754b8b87ea17ac1eb8b898e2a20425bfc00b0b92134c81883cb096a12dc20485790fd12df600f8ffa96ef14345b8c5810b792d962e986f70d092d060008f150e4e3bf41ec804103de137459fc147059a) (ReplayFast.packedGroup 6 0x224419a81b10c3209cc24d80f902d218144fd80810a9a0a3441087190fb61fe407a843f08c618844fe428d838206ec448828789361a4a07cc49b00fe09243cc871901f207d601880331e3227420cbc1c1037603b413a8161112206f4383870304e6282c2fd85fd13f602b40408bb882df07040dd80ed04ea05844488287052a277c1398619038206ec076827502c2224414a8273037a0a340b485ff13f617f482281fd066a07d43b5884d02de065a0cac1bb01da09d40b08335208606c40de83990b6206542c785930a0214142858a051406069c33e8653023e1ec482386a1208219343754195837603b413a8161208606f40ca82e905ee0bbc4f181a713c219fc08f83b903fa4114820876b108a21441ef856f140a1a0482743df8de2198482743b9873216c432786d50dd506560e081bb01da09d40b08891066a410c2db81b1037a16ec3d587b11e0a0e3440e884f1f421d4c4ca89f5032a0f7c29287af0a9a1524387814d140600c41dc84148a4b03b413a81610376070444883350b1a18bc139852503fa1b7c0fa86170c322b444fe4525838206ec076827502c222440de85fd0b2a05a21efc1b104ea0cd478281950f56207438e81c1037603b40b08891037a03d403f808102d21c3c2ff869304e506560e081bb01da09d40b08891066a06f424a849b0e1e09cc2fd85ff03fa05a403f819484eb03b40dd815f13d109ce0dd81bd1382058450341a781da069c5a841fd81da06ec0de86a2834f06ec0de89c2832706ec0df8001027d03b607681930dee1b520c9c1bb037a063463482af059a0ab415880ed0daa1bb40c981bb037a06343698c65097212dc26e84bb0cf62ecc3fe882c832706ec0de818d01da1b4c63286370daa1a0c63440ed837606f40c680ed07be3142076c1bb037a063463681a718d218ec0c98c5701da098c0c08239047e31841208253000a17bc62785d7106a07f2076c1bb037a06340c98c5704e616ac1c881a70dfa1f4c5fa8c6d073e07042dd83a3037e09d42eb8c67030208e411f8625090e31841298003000a17f42ff81fd106e2d0c110843d01da316a1efc1bb037a06341ef8c1b037606f40c6819318ae148e038900e87bf16ac1c881a70dfa06ec0de818d0326315c3e98bf518da16ec05983df18c216e429285230baa317424384610ca9149663080b303ce1f4c5fa85ab073e07042dd83a304c608e411f8253000a175462782191f1a31742438207178a1184075889c8a473184291852501662eec2db85ab073e07040d885bb037e175434e8c5d090e118435386bd15ba2d2c4b088bd0c2a142c3fd8b488d4f07040d881bf15fa23744be8b990c2a142c3fd8b968b7306ec0de818d18da0f7c63085ef034e31a431d85ab07221bf40c98c570b721b6405981e70fa62fd41cf81c1074606fc1318239047e094c00180050c4a08642fe8f5512ce23122dcc1bb037a063463683df18c217bc0d38c690c7616ac1c886fd0b72098c36d862a8b7306ec0de818d18da0f7c63085ef0326315c3e98bf5034e16ac1c886fd0b72313c12985cb047a000c0f281e1040607b43c08f41084a108c22e8437087a188c307882918b516e60dd81bd031a31b41ef8c610bde069c634863b0b710f7e0dd81bd031a069c6348c6d0c7616ac1c886fd0326315c543807903020694219845d04c6094c3028477189e31741ef86a70e221ac435d8bae8d4f1afc35c86ae834f06ec0de818d0326315c0d3827518a2174c1318c6d0d4e31842f7842118ca18e436ccc130b72313a353c079034a10cc30185c48cab07040de88d917262d1c4df86a900fe02045c88ac50c0a2e0a1efc1c1037e30fc7b08f15040608141eb8bdb17890c4e27984b8834f06ec0de818d0326315c11c85d30d0618942fc85c483270d7c0dd81bd031a069c63685b70b560e7c1cc85b107221bac632819318d21bf434d869107be2eb20c9c5d30cc206ec0de818d18ca0e642d886eb034e31b40c98bbb0b6e0e7c1d183130d06230431282870d3e1954112903f182617146288219189e17e44e54655837606c40df89e912c62d4c5aa8b5106ce15dc36c86f505ee1e92189c5d3037606f40c6839f074640fc6098c51189e08641038a2c834f0e642d883130dd6069a189c5ab0722195437e830f8ba610820d3c5ab0722069c47088c0834f064c0dd81bd031a31b42d5839111c21a9c0dd81bd031a31945dd85b7073e259434f8287037606c40df896906260c3c359898914222edc2b580b5130a069a4b4c287037606c40df89ef12d22d845af856b016a0d8c0d386d9130b0bdc64646a7837606f40c68c650b6e0e7c37686bd0ad21a9c41b89ed06ca02d40d3876910b21bd4330869b1351259641b86b31609064e1cc85b112ca0d7c3758987037606f40c68c6d13761af435485b7073e064c34f8baa83270e642d8896506be1bac4c381bb037a063463688c113761af40df86a9130a0c3c1898bbb03620bdc0c98ba7052a126c7ca8692832706ec1cc85b112ca0d7c3758987037a063463688c113761af43548a0b18ca186c5c880b70d22064c63449bb837606f40c68c650b6e0e7c4dd8c690d3627ac3598691175927ae0dd81bd031a31a43488bb6937706ec0de818d137640fc1cf83a318a2174c6098a92937706ec0de818d073e0e8c35982af05be31442e98c130432313c1038a88930f))) (q (q (ReplayFast.packedGroup 6 0xabc0ff8201032a1f6a057c27505620ebc05784891baa378c6fe8207039a1dbc7a98efd0ffe17cc1f78dee8913122405784bb096a137415884bd040e0fd40e688d307b11886195823c8c2f06cc30b44bd897612d426e8dd7097a31642f986d8897b375c2408ddc891302bc25d84b5096e148426e8c271852379c6f284bd097e18843508b0309d237a44eb86910912115434185f31bbe18c412b87d30d8e1832341c8051e8e20cc22f8bbe8c4337946f584818bde3162057c4bb096a12dc26e82b10a6e12040578de31c06081c0e6876f1ea63bf43ff81d70be2098c8138dee815f12ec25a84dd096e14dc24082b1200e117405783db0f7e09367a98f5c815f401c22e845100da0ac46148deb07ea00441e987bf1e2a3d4c61f81cf0be209046ef80af13e209341a586ae890301b46108dd51bba31642f88dd104ae1f4c12689f110310ebe13a82b1075e37546f18dff0c4237f41038783209207341ff84370ee63d4c68f880b0ffe00242c7864b0bde17cc700868f1c0637bc240806b04ae1f4c12682f9138a02ba310cc371bc60ac4036866b1c06081c0e687731ea6202c3ff858f0c9617c4700868f1bde095c31043af84ea0ac438e8683075d1ac6035877a875f373c6ec8dd7075e0fd434085f31ba2409c13186b1076920661a086af85760ea2310c06d0b8608ec0d282a90d161a1c2c184e70c42111c21843ed840e0fb2240c5c309011a0e33f86af0d461a0a3fdc77b1a451fae1b880488343004422c81a1015d113e1b483a8888f111c22744e58b86139228ac6c70fd51396272851509691fae1a386ea8fb70a6411047b38a4e3cea3d2c4351fea2dc23b5c5c30c4617d43654693837e06f4090410b8536042a33dc4f30d1518be644848684eb418413a454b9ea63cac3fe81cd076a179432544818dee1a1a238c4a3090d0fbe3499026862315442ac843284eb0c4431782750a9605c42e1867b07de310423843ef82e2152c31782750cf612043b584f107dd1dae2e18c2908e11d9628b86968903170c622847196ea00b42788f3708e2120425a855120790fbe81785c3000a0fbc1f983b50f6a201c1038fbe8ebb17cc212467b9bc637f46ff8e01040e1a446818d1f173e01ac6f785f3100a300c61f880110161ddc40384370c8e072c7f186d7048218b4306462f8cf609d42a581710c5e1dac3ae87651bfd1d762e1875d08ee2dd23aec06d173e1d723b6c4e9099212d23b5c7651c011d7668f82051a0518be0368c290c5e378a13ac54b02e20c4413a467d8e5a204a33dc4bb0cf619f425a84b70af213a4625467d80da11b42238430862312ec00884b5024e04d415542758cfa1c7413a820707ea0ed43da8807062109d613a8e068e3b401c22e87b28e370cac15647118482337233ec5c31bd2379c1fa8691076a1ed4403882f0bce17b4316820f1a320aac16686790cee137437686230c4a12e42928151003e15ec1bb813e8a9705c46ec854b1baa40cc6ea87651bae19f42f785f31bba1b663518dd08cfb170445d84f10db118be23b8431086a00b47ff454b9b9e376c1fa8691075e12ec7e6801109ba049c1ec87bf0fee05442f6820d1a2d0ebe6ed869107ea373c1d78dd7076a170c3da88bb1e2a201c2e083d907ae179c2f984dd08ba18b46e886230fa60c5425c43af87ea105c33e87bf1e561fdc3fe83af0bda179c3238209092618bc2a58819087d19ae29b866b0e1f2ddc21a470b982a1bc628b84b48dbf15442de45a998063e143b643e980d609342e183b7076a10dc1f983ef07d200040118471021616a236dc5ef0b811b662e1828d076a345c1f9902c8da70ca415646bf805a0fba35ec71511763f4235dc1cd0c8617b235cca2f07691ac63da88bb1e2a3bf42e083d903e217bc26e82cd1f4e377213ac2070e8209d2357cddf1bca17cc34046a78bde17cc6fa46a386561f4a349c26303ad1a0e6f28deb0bde1a061fa900c8cff081c1fa87828cfb401c22e8f5a8cf706fc0de81248cab0fdc1028782889f113c2de46538a6e2392126c24d04de08ea324c1b71365185e380875c85cf1c0417345dd83721fea14bc5cb052d16e600a8c348b2b173c60545938c6e19222c7c6371765065e14a81968b1b0bec78f457188923f12292c00916f9041e80c8106843b0024385421b843a0e7410d43a180220e82280c06d19f105862e5816088f3145c80f43df805a15c21dcc07308f103962e580e486f70dec7f7437d80ea2f9a1abc30914610d562888b3c866b12bc528431586de33aa188c3f505d30eec2f6429784a6077c0f28003001a08ec78c82aa851b0ffc1da427587ea07bc3c08efd0e2a22ec61f83d708360eba139c4a3021107f603c843283eb17742e241f386323faa0d3c545087d065e24d80f50e361a4a0cac00502a22914523813c82e30b84155416f8aaa1baa0b3c29704fd0586009825f03c103e614c837103e609fa076c0ed01f205c407c80ed02ce05820b4c14d09861f8c3a6416181da03e40dd81bd02da263a08fd06f029903e60de80f9136e03b40dd87ea81f303b40dd8275208605840b78197032a0df418a9051034e142c07c81fd208a1dac4258b87029a03b413a816103760704448904302de065c0ca835713be0d540fa89e281f303b413a904302c205bc0cb819520a2069c28581bb037a0d6c08f835713be0d544f183110382) (ReplayFast.packedGroup 6 0x140018643200216b425481a3069e0d4c3064643836606dc0dc885f0846015c3d48f55072e068c2b085630c19190631f80430ef601c4035807500f200140018151036e06e41b98cf3035e168c2d3857f0b123fc40d18fed072e0d4c08488730d9e0174438886d10ce1acc59d8cff083221aa31fc0430ef601c4035807502a206dc0da81b90366239c42e837319e606bc21185a70b1204242cac29b0c51133e20c8cfe899b016c17d82ea895f3fb4005812689273f6c7f64423895e274218dc2c513950bae1a783a9053a0a7c02d417b88461cdc044410380da1dea021c04302060aec15f817b02a20bac08e9021096d0bae0db81b5036206e40d988e710ba0dcc78180ff075105ee0db81b503663c84781817b04b30544473417b836e06e40d980310222217c04682ea8207002c7c9804304b20ab41b481b503661354665810309720d542498347099a06dc0d9831b022605ec481431b801606d40d881b90366048443a815b1095040e15684cf063613240db81b1037206cc1a28113065e217c08189d6863706d40d9831a899f06cc0da82ad099b3fb418dc17b13190966156800b02723c0c25a8f211fda0544090404384b20ab418d8825008603c425c84b71e66332c1aa86eb0272124e0da81b30926044c4c689990c82265a249c1b703662fec4814259836e06cc15f82c70552332c0c6853b02de334c12c8493023a044425a890d122a0d5431f8912892706dc0da81b311ce263c4cc81170d5212d4547899a84b3060c3bd418d855212e425b811d0272063210ac4cd096d012e0db81b5037206cc473804b10e905ee15882ab055a16545e9800b09260bac16a815118ea049c09084cf068a05ec4e281a3042a09640ee459585620aac16682ad0362124c0b882dd18ea333c6498017140a16542e88ccb19721a441ff8190830f04c40034043801606d40dc81b3030e05fc0c280070242010c43a449385620aac16681b7036a06e40b882dd199e324c10381ef0f023bf439587350eb600ec5e98493104a14946698bff0c76022421b8c3f0bde07dc662449385560ab418681b7036a06c40dc81b318aa05cc290800b02a212e425b87a51f963ccc09081390b7a3fb4081885e85d71dec5e942b7840e0fd43c68b8b07ae1e4424987bf0f923d4c3fb8f85039a17b40f781ed066e0bac32182b70f4220743d3444f85f2113a3f5c6331741188617c86210fd63e9216bc2d714230aec1554a0b8e5622ec02083b5028e12ec0934a07803e002c0a88f548abb0484093855d0345281615582ad03c6303c0f24a03840a3e724fec1851e0526de13c89b68f4b13b425c431186221e924fdc553084e14f24fac079047527c658184f305c2089c0b849ef8ba6189a4f6c01703b90c0616a8301027927ae0c489e986e60aba4f1c563034527862b186ea93bf158c81381a283f700ac0fd49d1854a04224e5c5950559270e25a80010b9a26ea066c0a9094603344ec49c18c16181c1a8855b0dd51c3e38784328f4b14343d245518aa214342bc85bc937726ec1e549bf887a108a4ddc3cd0fd212da381c2cd14890e4e1fb8392805f01f401742e78ade0b9a2eec7070bb919d631b8674821f17c408746d18be21b4210ec01d043916be01585ae85131c0c144471980ee01e471040f58e3203d24dbc26f075126ce37186ca935328bc146499587fe083c65b4989840e40724c3c2532029030603580c0930b3a042f98e6892d31b8c3074967866a03824b2c2530dc61822357c71511761aba4b1c6d70482183a4b0cfb902991a8e1fa820706b10e961fa83a50eea1e0435148e191ba3bac2f98ec691bb17c42f78ec091b33e1435148c585420862460c25708a2182a45ec6e30cbd228621e82431779216e36b860e8cbb401432e48578346049237ac68f17510ae637a81a90572216a427c527084503a6074803a8caf197c32b8303165121362e184f70d15212e08083a887d311541f446a3840e1a8a422c37104fd20662e48818906f0bf434f47c788c21f1c40a48358b92172c73848298fb21fd2410c5c71d3920662e38e3c8fb7172c2e48d868f07172c2e48e148ee311745bc471d840e40d236cc6d90ffd1c4602d87a900c11b667958b808d7710dc42b83d68d5f0f5c4508b808d47072c38881d68b730ac40e644ef841e1aea23ac5c91a7111ae1fb83d688b30ffc1d7c20f207509d602e877100b502be14d83a8805f09d4057802f075d0fa622c85bc832b15ec7f2402f87d200bc2e1819487d300bc81543af815e40cc13a80af075e0ac42e184750d460fa401182070f060fcc79a43e9840e1e0c0e686d90eea1dcc7a988bb10161ffc2f983ff1a46346c2c7825707d213bc69243af80da114480383af0cde11ac0de85b913b11a8e1588c291bce0ebc351447584ea02bc15885c31b9e376461083af1bae1abc68b80230cde139403586831ba217cc3ff87fd0b1e376c2778685096a12e41f887130aa23fa21d7d00711ca14a47a8847509920eba36cc3ff1a411a8e6f2854b0ffe17bc2f98deb0d46377a357c20d07fe0a343da8727100e00fc353c1970bd5111e0cc8122875f01b422385bd08d610c2057c275075e02ba341c3030d3d02ae3068411015512261ff8488897b1a9c70485f11be112261078782814f06f40e080a687df1cac3ba43af8022170c015904b032b3d5c01585c305ba)) (q (ReplayFast.packedGroup 6 0x273c4cf8a6114be2264147850b0a9e036452a85750bb90b2e0b3828f053700b47b642958bb21712147c1c1037606f40df8a5d1242273c4cf8a6114be22645118707052a153c19f849b06c619242b58575150a109c52a41d180020e8c1cc826103a20b2c0f141d180020744349427583f60eac1d1839904c2180c00f800d0b6e07040dd85bb037e017420585c507c204fa139c26703d908ce165869283f72f7c0fd421393ba084c45680bb1111084e0e081bb139107ee04b80a3042610dc22881fa84270eac2dd85b1082e116c0518097209616c42dd83ab082e116c2ff860304ae097c12084370b560e44109816704663eac2434233875616dc2dd86270baa102c7d1823304e617cc147822d061a03b42908a8d0f9a3cac13a428f8f1e22ec13acf6d076508ce6388c771842283464142138b6216ec1d5841708b6025c0e081bb1f3610dc2dd85b10756105c22d825f04ae028c04b824108ba120c3b38263046631dc1098273873e0e641d1839117aa325c5fc8f86842709040ff41fb8482321c0ff8c8703f63ec45f18cef07ee0eba0ffc1c1037e007c13a41fb97c6321c65483ff1f0d078626b84d90b7907760168cae83630a343e0858e833b0a7410f40ef803a03ba0cdc36f065d05f61fa902282eb0db44f4412d8d3a2ca4378411383fe0a641004101868e0cba07dc5130a3212d2068c5110d05031e2058413001e1d82057c50f1ded02761b9814281330d343754091835e023e012814280a71b1437e404d803e04f2023c3d108d1010e0a88042808b172c0f04043808a014c0da81b70366239c09c88f7009a0dcc0dc885d003e001c02188eb053e023c08482730f52169c25488f507d623c40d788f307a201dc0c18ced083223e2021c01f036e06d402281b311ce010c029804d000e06e442e8099095a02442118109053623b411288ef16d2162c0234091836a06dc0dc804510ba026402b801f0366239c0218053009a001c1b9822302021494048806d035e23cc2bf858911f223d420c8c3b013a23b416e827e813b098c13381fb194d026600f81b7036a01140d988e70086014c09c88f7009a001c0dc885d044623c403082a101f223b411288ef16d2169c2bf8589021223e447a83eb012201b41e888f3083233b2026c1b5036e06e442e8009009a013c21188e911e2178c47d4053836a06dc02281b910ba06cc47380c50ef50116022837300a602741a581b105f20ea404c80ff015e05d43bd40af835e168c0d1409980160264022834b036e06e402182a906e606c417c83a9015e0a6400f805a815f02bc063409d8132011402181b70372027400f8113068a03ec09680c701a21b82096c12d01f7044c1a28397013a007c04c8053008a0dcc0218223036e06e407d80f9018e042402685a7000e05de0ba81ae81f7026402980fa825b007c02280c50dc1044e022801f0132014c06481750dc103ee00587108193002c2ae40c790c621841128866813b0264029804506e6010c11181b1069e027400580af803e0baa052c5c30c0d02761ce8261001a163204cc12d00890236253845a80a70114096801f00123c74029808d173d014e00f8009008a0dcc0218223036e06c40dc84cd00b6218417d80f910c608944338177138a33cc0d782a3008f162431440458086088c0db81b1037206cc029815110be011c004819d013a03ec08088ff013200844228901044a24142278045036606dc48188ff11fa07743214099808e0e9c0294047836e06cc0a88047001a16340dc885f013223fc14f81b1069e0ea41ba80a500a640447fc4099808e00340dc81b3036e054442f80530086088c05780451fb6241404c863e815f0904023800d008616340dc81b3036e054442f8053036207741a580a5120208940578904808f014c0cd80468133011404c80f8808f014c0a881b3036e031c00581b910be03244e28fdb05f6011c08989068193010c0298151036606dc11180c7019223fc00581b910be06c448282251202029417d8113120e011c3d480998132400a089c1b3036e23f40dc885f07e6178c0308911003a108a064c34f04c1031e0dc81b3036e054442f8043053e0a6c47f8901044a24140058053015f007c7ed40a586e202ba04cc17d000d014e02989c70131014e04c8043036e06c40dc81b300ce014c0a8885f01fe031c4808225120a0d1422784ae80a702640338043036e06e40d9805310be220c1a7811280a7026403980670006010c11181b7036206cc07f80c904260d3c052826116d6068c2c685cb0ac627141d483750d9e014c4858909121e245448286b3099d014e029811103c5084e0d981b702a223fa04cc1510131044e1118599070a0e040dc81b32042068c08881131122158c442888f11261914147888706d20cbc3508212851f19142cc838507021acc109c79f0db902660db81b90366217c04c834f013a19042d681a2813306e40d981b710be010c111859f07120e141bf8591036200c447f8099120a089448080f906e20a6c13f88fd03ce0b4c1d4834b1206071410887850426313442a881b062e1bcc14789170c32244204cc1b3036e23fc0dc885f0086088c1b482a9120612bc04c808d0202001c539804504fe23f40ee89010c87071460f826718dd190604e88e28c7f08944804043808605443bd807500d601c431f8641036606dc0dc885f0846) (ReplayFast.packedGroup 6 0x16dc2dd811b004a03540e88c0d00ce3c847ac80a7081a0db40f541d181aa046c01285f307be14840e081bb03a21c8c06f800704c6117430f84251f1617143ea830d0e2e0ab411581db0486320a0e8c1bb037e046c01281d1027d035606a81bb037e046c012813d059a04fc25884dd0be60f7c29081c10392000c1d2833f18e6038a19fc26303e21e0438a83d907e610141b641c9804a07040dd8723067e037a06ac11b004a0f7c04b85af194203545fe80671e423d640538bcf07ce326a06ac1bb0b5e06fc08d8025027e12c429081c901aa062413a40d584c617cc22e80d50c3e10947c580070b8a1f541868717055a08ac0ed824318e107260dd8025038203740c4c0031745046e2f983df0376025c2d78521038206f42dd83a3072206fc317827f023606240e48ca118a211843e384dd032604fc002801f014e2f3c5fe80eb10fe057c44641c98be60f7c29081c1037a099c0e48363151a10dc13080ad18190d8e3e787d51dfa07d638b8c8e839314842308425051e1f3a0c4c11b07be025c2908c3707c630cc0c48bf300f610f454687cd0ef63cac6458bc0831307040de81bf015a10dc54687cd1e5600443a2411b86c6025c1d183910b5e09fc08d8c49037627c4622863b03ea3c541c282cd012e06ec4f88c450b5e30a478a83851dfa0d8c624863b037a07bc101842703120aa40e44427838206fc001800500b6311c5e0438587be30dc0dd81bf028204f402684dd096200045e083d9172a0fcc2028c3283eb17cc61f41c987be30dc2d78c29037627c46228f151dfa20bc0f781c909ba0f642f286788393080c2d78c29032627b47b38c21040a2f0208dc5ab072206ec4f883630dfa16ec1ef862f0be616bc29085b7073e07040de85b1037e07d40c4830d084e064c0a08fc31ece0b34214844f08c23e2c13381c919622f3c5fe8667070a046c22d8f170d35113e650834b86963d32214c5f303821f1c6508c0d17ba099c07588b0884f17cc1ef81bb037a16ec0df84dd0f8e32847a682670f161e3c77e81f11e820b34546813d009a10dc130800113b230320fac1bb037a06fc001800503e90f9e2db85bb079e0f9a0fdc1c1037a029c0fd80a887cf103460341d1800607421f2c1c10376226405b89ce83f307040df81f887c706f40df84d317950f8623088151e62107a1e9c4d316050ee6224876283a306f40df81d0875f081462743a780160e960e081bf00b601741c4c20307e60d621bfc1bb037e0dfa1c2c1c103760984075888a84c307040dd8261070a0e2404288830176228a1c4c1c1037606f443c80bb10e90e160dd81bd010602dc040898a84c30e140408260870b07040de88a9010a21fa1c0cbe3070233ba1b6c36d1eda3362115c5f304550e062db85ab0b760f3c1fd84870826084a1bfc2e102790dce348819086db3db41fd8bd886c70cb429d80ec869b2f0c1a5ceff18c50cfe13183e4851f06ec0df8f151dfa0f6c0f884dd1f5909860dd81bd135e02d44c941f9803e0172051c1c10376120c7da409797be025c1d1839904c207040de80a3000600140fc422184ce0a4a0fcc1bd037e048c0dd81bf0d2604f409f82a9096203b20fac13f03a312c409140a3802202a204bc3a307320984120843701b2180c051809708ae31f40e88bd90b5e326c1028fab1976337c0fa830d01da0ab429082b1151a166c0e341f599b232ec66f874f08ba118413a8c3283a316dc0e085bb037e074401081f5081601720e8ca3f073e07041d181bf0432016a06cc0d903a208840fc800b20d107e600f81d181b20884129843703a2109c0fd8603051e16bc0fc83a3075616dc1cf81bb037a16ec10b841507fe08cc175c9cf02be267a147c0d904a6088403c81bb037a06fc5e485af07be2f3c5ee828f024612d400084dd027a0b34351428f89760e9213ac1c103763e6a0fcc1f906fa313a0fcc27506fa2fd412081c1037617140fc80e31836022c3988727132907e61208231055e07e41ef8c51178a4154627427586fa2f12110c0d9075616ec2d885b483a3036412b80d901da08d411882530482180c30285ff03a200941104233841e0834638422183a22a1c22e83ab086e16dc1cf85bb07463ea42e283e7081a3db4110869d051e08cc16582750f1a30da13ac1c1037609d457a42cb8f1a2f7213ac1c101d6178446842338f1a30320e8ca87037610dc0e080dd20d2171435b8fa90b6e0e7c34e83ab0b76105422e81bd037e049432c84bb097213741f18f6d03d60a6c1d887b50f6e3c5439983d3011630da06cc3ab037606f41cc85bb0b620e440fd845b0c06181406c842708520baa06cc399074607ec13080d9002e08ca06cc3a3073207ec130801701b1059e01c886e81b3036413a85b10b760eac0fd845b0bfe181430185b7073e001c03985c50dde105434f85d702ce3f047b64167873e0e8c10f8167051d036601581fb0b6216ec1d5845b0732180c3028275000a06ec0de839101b20744165842705d703b40c5832f0b8a0b4e30e86ca85970eac2db85bb082a00940b3c39102ce084c614820d1781084e0e081bb04250a6e2db839f0d3e07040dd8bc117da2fa43488af483a309d414d40d9874607ec301839f04ea087c2d885bb0756116c30285ff03a216dc34f841507220b2c1cf83a3043e0eac2db85bb082a07040dd81bd037e0ee47b68a5d1242))))) (q (q (q (ReplayFast.packedGroup 6 0x2fca031c5af01021dec06a80ed00c606ec0df802502c604f2040c1bb037e036c0318025027a0b3406a80ed061a0374131818901022f8c5e785f31e0102060c480dd04c6036c5ef80d501da0c340408ca918e217cc121822f0f123d4c424408183120e8c5ef839f042e06ec0df8063004a04f406a80ed02c606ec0df80db00c6009409e82cd027e13745ef809701aa06f40c582750146072422e8c8304860814040418987460e440dd81bf00c6009409e82cd027e137406a80ed073e0e6464b82a90452028c0e48cc081bb06ec0df8063004a04f406a80ed038203740b1c00307090206076830d038206ec0de8a1f139a267444a808102c61d3c630406381b62f7c04b80d501da0c341cf81bb037a0e8c1c881ff0312018c5e08c21185e16bc12185f304fe085c614822d040a1e2450f89cd133a284c7a9856b02da150c13288df038d018e0c48bdf01b6025c06a839f038206ec0de839907460e442d7827f042e098464b8bd518ee0814075889f10ee220444b88950a860cf40b1856b04d2018a130c3a317be0e7c0c485af042e0e4413f81ff01b6025c06a80ed061a07041308c711792099c075820d112d09862f981c1037606f4121822d0f123d4c1308bcf04ce228c4ea89a701021c32130c243109106260c48bdf073e07041d181bf003e003c02d85af043107fe5ef80db198e30f464385af04860884654418980fa2f7c06d809701aa03b418681c10b7616c41d1839108b616bc13f81ff051e062422e82cb0536331c6548be304c2321a14dc43d05350b2e0e08cbb19362f6463e826184ce098214dc3a3073e085c0e0829b18e22f2463b826701d622ba14dc39f03820e641d183910536325c5ea820501d6226a14dc2430e9d0a3e1d1839f042e16c42dd807d08b6025c5e08c21185230bc61e8c330486081421e8a1683ff0e8c1c885af04fe16c42dd80db00fa116c5ef809701aa03b418681c1037606f41478c21185e30f46198243114210f40ff88a71536177c3a780030316414a147c1bf0376036c00f813f07460e442d7827f0b6216ec03e845b012e16ac0c4848707ba08ce00581f881bf17cc23082671e9a0a3c3c540db97be16dc06d802d0b76007c06f800501aa0e440dd81bd031610cc21a8413073e16bc1d1821f08ba10dc13f901706da0b2c11981bb037a273c4cf8a5b0536058c60d42cb85962f6214dc1c10376288c4e780b51131036e06a80ed037606fc09e82a901b608a6001869283f71f1441987ec81b703540dd81bf027a0b3409f84dd06fe0e8c1c880df0b5e09fc0038433086a117423b84b709760f0c078877b01b62dcc1b6829b03f632841ea8c9a83f707040dd820d06b2226451189cf016a30da06fc1c10376037a06ac1c1037603540fd80df804a01cc23f80de83f703542d781bb07320e444f883df0a7214dc19782af059a0cfc1c081fb000a000400f813b045107ee2d780d507be14dc29c839107320cbc15782cd067e0e040fd83a507260e9c5e0439397be0f8c610839318650e960df81bb027e12c41c081fb0b5e03541ef85370a720e441cc832f055e0b3419f83a5174614e41c883990a6e0cbc15782cd00060f845ea8bdf07c631dc1c98cba87c3099c6318b2b0f021df422e87151e1e0f641f086d11e860f9e5458c5a87c30fec5f843a5870207ec2d780d507be14dc29c839107320cbc15782cd074e0cfa1c0c1fb0b5e035429b853907220e6419782af055a0e8c13f8c29192a314465a8317070212c409d83a5179e1dec0e081bf000601b4215842d00b62ff47d98188874b2e8c18b81c1037606f41d2888702be21ea1d2c0eb00222ff21c0c1c103762b844f380b5117d07ee2d780d5037627c41ef85370a720e441cc832f055e0b3419f82ad037e13740c9813f000a007c11481fb19610cfe6608f89186e33dc18b8380845314e41c883990a6e0cbc15684b51a0a12ec2d586fd074609fc1148bd507c612d425d82b1197619545ef8c76845314e41c883990a6e0cbc15782cd055a0ac41148bc105eb2f7c1f18c210caa30ca114c53907220e6429b832f038206f41338c630efa3c3c19f822905ea0e945f88c6d01d6059443c43a583820c5c5e280eb11661aa445a42f58a6e3dfc3688c168453099c0e081bd15d62ba445589ab1e9a08a4352807f182d07ee1c88399065e16ac37e81c1037a30a464a8bcf18a232d418b83a517fa0bd40fd8c9a874b16dc1cf81c101d6231c33382c70d36230a1c2c2a90d250e0667b85f1089d0cfe0de85bb08a22762130c0eb0486228a115c2430b7d076e133870883a308140e34189838206ec0de82611116046c54d807f1359046e05a80b913f103562d781bb037e0f7c06a8cef1952046c0dd85af07be03546778ca9198e07041d18391037e09fc61e818909ba074409e82cd18c61e043bc87151ea60f641f981db03f200340328009190e080c81a8c1083b70e0461e41d187be03541d183910b5e09fc0c484b100022e8a0c4cc3d037606fc09f801f070103561ef80970b5e14841cf81c103760e642dd83a3072206fc06a8cc1192e0624317827f185e11840e8841f07c21f3c26e8f151dfa050409f83d7059a007c0f78bd5006e00e443641d1838206f421b8261015a30020c4c391073e0e642d783a3192e0f7c66081bb037e046e012813f027a137425882cd0312072206ac3df012e) (q (ReplayFast.packedGroup 6 0x2741b644ff803e314a272c01f0016054426c44e380f2099226cc06100b612b420544d78a6e3e42267c4690db513361fa8468896711a42e044af87fe083c0e68ff30bd9126e2e1867a890f2cdc0e644698e2a22ec233c3d909ba3f341da44578bde3b42227c4610f190fc630086cc87671e043bc87150e5622ec3fb83d707b200fc02083b3076a17b42f5856d0a1615142ee42f7987e1b6478a86ba819b00040664287987e3d843938f1507f60fc41eb414b841e0fec0e6876f1e2a1c9c40383d9008200fc2f585ed09fe0bdc0a58287103a1d421f2c53907ca12e2214c5c10e2a3ca47a344279f9e1fb20e3c4f1038d0146028864a883f13cc2788ee888330fd43e88b80881b3fc409144058b820fec77c43e58a7201dc1f2440383da0fc605c803e819b066406641c7838e12e21f4c09f10ad0f9e2bd800110720f1c24f8487096a14a40fc43e5855212da1f1c1851e0627c21f0c2ad1fae01221efc3470ac6068c0058fda87bb1bdc31243d58a563c6a023c48d008d0f264ef832f07170da415542b98aee02ec15c4375864a1b541ba82ae835f01a403381ae86f30de437e43878a1e07421c1c34703910bd617a8f6481ef0e0c1c3838b01ed0f0e28183ad1f790a96152859487632e1c34443af804a3d2a1d4c4f109650dbe2b384e2814312a405040478ada011a029c36f00a50e9e0e28fb6874b0d041b581c8874710f43c641eb9516172480b81eb07710e7e26281d08537134414d43998d8608bc37682630c550e4e2ea8b74872334ec1fa8d38870b29e42a28a68870329240e7409d813a06ba1bfc2ef02990df6245841908cd0dc61068bc6869f006426982ea831b14ec804818d1049032603a87bb0da60ca440482bb047a0dc40244093800605440908093069e03220c2c9f109e62cd40c284b882fb12ec26e817c86db054409f4195896a065425c433f89a20baa18fc39505fe1572175c2eb09690c6e7c181ec86230834681406380c6281217ac06306350bae03189ba8597018c4db41e180c60782154c06306210a6e03189c2851f018c387427f80c6188213ac0630aa109a603183e88183018c060426580c619aa0f9c06303e50986031871e8467018c7f5422d80c61fa2114c06316fd085e0318bea8093018c024421380c6275a0ffc063063d07e6031874683d7018c20141d180c616f20e4c0630751071e01680630b860fc42bd8713096a139436f41c1859a13743f641bf800610c20dec07313710286050901883770cdc3d841b18b92112454580030791064e00780ee80bb001402e418989aa0b1c32f41638a4203620a0c5c712d104ee3bb85b881db01cc68040df88c2413206ec00b0245036621e8a8c81ab3dac5e140a7861a16fa043c15f010d0116129804481030cac157406380c602041ef83e306d9020603183f30465018e040806306fa029c1ef8c5c814f0e8c2d7839f014e00c45ef8217010216dc0dd81bd0b760f7c6508c83040a0f8c20682ea814f02041ef80ed17b9020605381bb037e0204166813d028213741ec87bf1e56000402683e31746214c5ec40a7837e06ec04082cd0b5e04f40a084dd07b21efc7958f5305560ac40008bdf07c62e8c25d80a7076a036c64d40a7876a31f2040c5af01b2029c0408c28814f0e8c2d7839f01aa00c406c8bdf042e0f3c2dd85b707c6103445c80a700c607040dd81bd01ba04ec0a781c717f9037606c85af07c6326c06a80dd1962064c25a86930976135415881b11959036606a81bb037e037c26e8193027e009406c84b509761a4c15882f481b30f8c06a80df09ba058c3e483d708c206fc0dd813f000a05040c98031079e16dc2dd840d08ba00c42d78063073e0e8c5ef8693042e0aa41f2823d040a321c63e80d90861058e0df81bb027e00140a0819300c60df42d585b11f0a07c41318fa5097214f41c2818081bf035401883cf0b6e16ec1ec87c91f0a07c40c480df02c607040dd88cf016a27ca06fc0df0725062606a80df072616dc1e783d90f923e140f8826301aa0d6406f8031014e018c0e081bb037a16ec0c4813b07c61034109862f20d207ac0e3c0eb10fa057c44441898406035401883cf0b6e16ec45c816387c6103206ac5af037606fc06a84dd032604fc25a801f09762f3c5ef83e30d262f245ec82b10cfd03561e780d501db0f8c00585b70b76102c0fc40d58b5e2f3c5ef83e317921a8c5ec40a78b5e0f3c031837d037606fc62880a7178a007c026813f059a13741ac82031f19029e031837d037606fc05384dd028204fc25a82cd000a009425d8c1b01aa1e0438a88bb07ae11742308c61195610dc1d883e681ab16bc031837d188e3142053c1bb037e035416680a7000a04f206ac06306fa16bc06a8c50814f018c1be85af18a2037c60d83d90f7e3d4c39281bb037e0b34155813d0562000405340df80c606ec0df802500e23df40e440d581aa0d6206ec1bb13e1036e10281cc814f029c5fa80eb007e03565ef83ae814f018c1be81c1037a2bcc0538c4f04820742051c0790ef5025e7c081f08103018c0e081bb00e209ec391406381aa03b40dd81bf00c6000c00283850279018e2d7806301b6025c06a80ed061a0f7c04080a7181a2ff46088c0101be3c945f9408187be036c0dd80d50b5e018c076830d037e00040c9813d09ba0b340088c0d17fa304460080df0392) (ReplayFast.packedGroup 6 0x18b430985fb0bfa184430a85d50bae0f140ef80890a2206cc0b38a7d145228ec50d8a7905060cdc1738a4305fa04b20b3c3090a3e06cc28783030d1e059c51b8a251246285c5378a6905de0a0c19b870106ca0ec43a14167892215141598245150628745158a3d14e21c041b2857302cd09162a2849105a209141e88a1914ee289c51c833705060bbc2f04245875a39bc76b8e9919b617a440987771f0a0912168c56d0ade29da122c545075a12442df87f503961f2c0e68337048a10041688c46856715141d68491123a249448c892b123624a42b98283066e1c041b283d10fe61ebc73787e50566130a0d9c1b7124a249c4918929075a0f4466b40898612147c28783030d3a1a5c80282e50c7a1b940e8851b092202241ae81b3036e166447e891f124e24ac2c283ad095a24a2044c7010b2e29f449583ad01120fec66d435d8922159428783c30aca0d7453e8a291476286c19b8283070a1eba287c5030a12249a1c2c5450a1e290c2bc82e70709146e2b2835d14ce28dc512892314ca285c5208a6f0a0606dc2468283066e0b9c38087af14d215e428740c78ba6147c28d85fb0baa031a10fc5d30606170c15185fd0bae087a2f1c5e30bf6294a2f1c5d30612248428f8a570a0a06dc18185450c2617f430886150bc5147e326876486070c0c32786988613147c184869c843f0c1c10f8fdd0431178e50a8a5514c6288c51a89210ae6122c380836502cf0a0c17781668bc31c041b2856f0f5d0d76510836106ba28ca2efc491078715141e145dd866e07145bd45bf8a8a140c3fa87d9088116f672b83f51cb1059e19b87ae806f00dc0b388cc806f00dc019896e8b7729f40f48b3285730d9415c45b59cba083c6a645af800a050a296c5f50b89143e28785410a8a29ea287ca6b0a7e299a256c56f0e020d843398ce71fb1119e01582dd0439108e2c189b286ab171c45e431d840e121a154c51708f24014155420196ca0c3c7d482011f4d09662e9868a843b0aac08982ae842f14c414742018b860d543854113822608047ab83a4836b0afc18e417b8332293a0b9c4b102fe04920b4c07304c9056626581d0825f00642e882c3042e0aaa05fc5cd069d022628281688097170c3458651055500f61fa8466807700f465c804b17a600ec0db81b9096a12ec1ff85b4809700ec2dd403d89a612d401dc03b09e232fa01dc08900760964616403b80762f4c01e83f300962ffc0a8821c807b022401d8bd300962ffc01e81b903661aac05f408980762f4c0448cc500962ffc230803d9e4230b201dc03b197206dc0dc803c81973f3c1ec4089807632e40db81b901122f4c01ec3f7007a1c9c39287b50f7e119a044c04b02062ffa02ac4e902b2050a025c03b1972012c6168055019602245e9804300fa06dc0da81b9055e002c3bd815101de013466280c5087a21744358fed0ac23fc2044c4dd0076022465c412382a20132065c04b185a01bc02a84dd007632e404489c717a502261fb85bc80ab012c616803b197206d40dc84b50972148402a8c550a723f246628cd3087a17bc0bd4055836e06d40dc81b30112047408b805511ce031442e4089807632e40db81b5037206cc15582ad00860c345e9817307ee3c243ab4055823a045c7b4885d0196239a025c089007632e412c845d009612ec0918cc5036a06e42588055085d04461618062811306e40d9803b197202cc0918cc50096044412c845d011202f4131807d036a3214781812f05560abc1a0819b1fda18a42118874825f00ec65c81b70372010c5e983f7025e00f4649872b0b5d022662a81b5037206cc39c873f0e5e1d640448437085e10c47818521096200140b9813f061a045c1564259807632e40dc81b3017e1cf43e183db08d613742dd8bd28223012c01d8cb90246331429c8077055212e202ac437011233d41db404b807632e40918cc500960fdc5e98055008602cc03e81b7036a06cc25b8f0305560abc1a0902104b1012e025803b1972048c66280b300fa06dc0da81b300aa12dc78185291322241c0d18111068a0ab2091c1b5037206cc21e84610112333405f40558a7212da025c04b0a1e12d2025c04b00760f3c207404b80860fcc059807d096e0aac15784ad068227f481080550096048a256c03b197206e425b84b50a7214b429a822d198a07e40e8843d08c212b446b403b84522f4c2df85d118ea083c01d85d989ba3e5a2dfc5bf17fe134c00a82ea8b7f2f4c0db81b5037216fc1f9803d0e521ccc044843709a640c22dfc4d300320f2a2dec1b703720f64809803c807706dc0dc8bb5202600ea2ddc043148916de0128f588b6b334401e45b1858e0aaa2d7c781059a311a2d5c2ad05560c34166834a8b3f0b0c0b840e5858603922cdc5f318b112662bc853c84bf172c803845104be140423f84110c1507fe4fb8771093103f62d98fba80cf019c0d580fd039207fc77d40fd80ce09c407e87228b2b0a2c19b838c8b230d140bf89e28a93152403f833d0fdd13863d68f7b09c116362bd849d03a1085e1b481e503c60bec10b43dd8ba60f722c5c46107ad159e1568567055d162681388c10c36401a2bac4b7096a14a427381d08ad718dc348901a8acf0be40c081a519d201222b1c5ef0f6515461fd88db1091153e22480ec8a87080c7df43b387ea0eca285c1510a1514ee2798c848a17))) (q (q (ReplayFast.packedGroup 6 0x4e637b819a826b020408fc27f0e350436005839a8123063416d8b0309e60b840b889f10972045c2bf80908213045416382ab026a027e16382ad022a13540788125013e05cc2ab8fe681ef14dc21740f5889217247e983b8818f17242248a8b0ae240c462f849f03c1004e036801302c240dc28040b987f6413435640a184f601c411d80a101c102260148fc0810b1ef43bb87b51dfa01960f783bd0399017637181788073054401c40598006011e2e6833e80870bbc2608a090fcd00e6001805c806f0a8c10c40338a5a170c2e983030a3e087c06380890c66184c2fd85fd0c2218542ea85d7078a077c0198043036e0bcc2848039008e019402c8aa515562aa401b8aa680b30c0c28f805900720bcc28481b70a3e0c0c1848125029a1d2c3a68751170e1d5442887d70fc61f2c0428ac1158e2b2c1d685450e42130c1e8863d19fa2b32042c365048a0cc404280b9155a2abc2488545037102e638080b9157612442a284410fe601f42b48591158902e61a9848d0ae606e437985450a7e1a8407b8abe810b0d4c55e8ac3156212442b981b90de6150435080f71591019602383030a3e016401c850905e606dc04281c5066e16f41c88065017233c412240b98a3e16ec5c782fd16521a645ce86e707a207241b48239169e0894732408580721424179851f06060c240428b17164a2c7424883650ae61c040db8125029a0d4c3a58753170e21441c687f30de60ccc2a086a1161603dc59140858072142417981b70a3e0c0c18480850e961d343a88b870eaa21443eb87e30f9604941a980b906ca091419980f5162a2c1c24681b90ae614fc3798b190d4203de0bf83c881eb1c042488545088206e43f9807d161215a42c88b1e81732c6c59083ad0a8a1c8426183d10c7a33f459340858072142414140478606147c02c80390a120bcc0db8047010a2b6c56c8ad515ae00de3808491006d021601c850905e606dc28f81c50722019457c8b0115f612442b9814d0e020cdc0e2874d0ea62e1c3ca85950fe6092c1ad85410a9a01f456f8aff0b2226c2032c30900ca0cdc0e280f50e9a1e5407b824a808f14240db804680b300e428481b705160a14023ca9f15362a7454a8aa101ea12442a287550371010e184804305160a1449640438a3e0c0c1848043129224f44a58945125a251c28182ed0e0212441d685450ae6177402c85bf06c20d6c042893f128223b417e89c48087147c1818309008604245e680b9038a24d402389388173254c05c894e821309ac1ff8390817312441d6826b00b2011c0e2895512a21c042b985bf00fa020c0868864808f15142488503125e24ec49b82ed0e020d942b985df056a1eba021c51f06060c240328043125e24d449c893b126e0bb42488503075a151438083650ae601642df87af00fa0ce4198810911d624c400e83de8087147c18183090086254c4aa894f12a20eb438084910ae6011c2df805998f6081c64c404781ee0192021c30905da0cdc0e285bd03d202e402c898112ba25e4380836505fa010c3d88f0516521f843ca804712fd02e60f481c5066e0bb4184897712e62564380836505fa010c1598f0516521e8c3ca8975008f011c133824680b3140c1848491075a151463d8e6f18fe01644af897d05fa0f44594898280b30d9430b85e10f5e15cc4bd895b0272242a019c21f0b86174c18186330bfa077c063851f0bf60f142eb85d50c2a1844309808906121b5c347803300620164176811f0172250c499896f12e225b44b58337038a15142b9848b037631bc02181b283770d943808309048a1ebc3c284f9042240140d9c1e912ad047e1458285153102e60db83090606147c018805905da02e45b18ab316ce2bb407a8337170e091205cc1b706120c0c28f803100b20bb408f80f5170e02e45778b6d156a0cdc12240b981ea1d542a28505036e122c05c81b915ed02e607a87510f0e14140db82ed017206e455c81c50366084431e81e90d320bf459841b98e0215cc2d0411f80ca2adc0dc80f780fa042400e8c42817306dc3aa80b901ea2dbc55b8365037503d6282837e817316741bf4059962225345898b0f161a14140db82f30e02122c01bc5730a8a047a019c037162225345698b1315462c3c5868505036e0bcc14283650e02122c2b985451fb21fc42d087af0fea1fe43eb874906661f7442c86f30c7600cc45b8335082201f4059843f06fa106c3ce4033850a00cc7ea40378c5a03d402c80b9051600da05ccab7114a2ae454c8ab51566141401980b9091615cc2a280f6806f0cdc0e2826b006e34ec2f388110e2a3c9c1ec4037836e0bb401b803305a2141446a88ad1196232425f870106ca122c2b987ae84d734e41068e5680b30cd403e8059051606e202cc1b705da2adc55c8ab515661414380848b0ae6151402c41b985da0cdc0e2824b0f321e5c3a981b915c62dba0dcc1b70e021eac1b28af115da2bbc2828545091615cc3fc40f585da250c499897112da25ac1428365066e071438080f510d20cd4208807d0166092c3c987950f363c141b8826a81eb122c14282ed037202e404180f50b290b46176803311aa22b4452870106ca0cdc1d342b385da25dc49a894506ca165209fc09d027d0a0e179814c848b1c041b2874283670bcc19b81c512c1059e3808f748113174c184851f043e031c2f183030b86) (ReplayFast.packedGroup 6 0xfae01183ea88830064094440b894a102a0acc50d02b10f2e0e482cb0c6a189a116c3cd045a0f2a203c40703a110fe2bc8581085d109e052862288232d3430341bf878a0f3424f81be8803114c203800f0ec50efe2e4834e877313440b943b783a2084c3d2426b82a2027a0facf8503e905360a6820f04d50e9615782ab02721a0c34343938e1220fc168433f945e332219dc47707250ace29882b28623113422281d085a308342f542778ba60dea136c3b716721edc1588f0f17620ab2105c5b30b4e0b42104c3210391071e0e385c483bf09b413b8049074a0efa0d3c5c30c4a189c2c386fc82cf18e431d8dbc81a70ee42e18c1301a60cfc6c140d38772170c609816701a6363a0b3c3b90fb6170c60981c71b120fd420083ab0d22059c16681a7097612d426e8bef0f7e1fdc2f68203041a0db468541a787720aac15881c71b1210043ed83ab0622163c685882704fa069a0b3c5c318260ee40e38d8908021f6c0fd84dd1f9a0ee43ed84010b86304c0e38d8903f613741fa86910322342c31b81df1b16059c17986770be617bc4168d851b221ff438d82b10c95059e2e18c1307721f6c0e38d8907ea100434881911a1607ec26e81df1b16137c5fb84cd0c6e1a443c0882b0cd207bc0f886470c9617bc105820906ca0cec0b341df8972007c1f2853103bd07ee0fd8bee88030ee42e385c31826363209dc13b05550f7e3fb8f5307fe083c2778d0281bb054406e438f8d220e3c2f643d18ffe300c7a98f8500c90f2631d85ef1805077617081dc8787081c1338f608773071c1be43b185060eb64698bb486fb0cfc06240d1841e0fec5c48bb4818b031406885c90b8e366c6cb8d9507ea034c6ce8691071e0df42f6438f9022203c45d8833084e0ed21bec203041e0d861b68d0c81a7171c16b876d0d3e0b8424d40c581a2031406989fe85ff0c64038821f937a0722069c2070ef21dfc7a987f71066072c0e6824105620ab406981711b6d034e2e38db50b8618dc34887ed1fc619dc26e862d0dda12d425c84c90422188c10f860c818b03444ff87810e2a22ec01e80d113fe1dfc41987790ffa1fdc3c087151dfa081c2e1837d0b920bfc26e84b509760d846d786370d22163c7f18677187e031432385ed056218b437682d90d4a0fec1568db11a1e188c196877b01a609121b0c4dd096a132431e85c305ae1a7c1b042ff86fa2ed43f68d0f1b5e1dec0a882e109e616ba0bbc079051d034616680d11b2e171c2e48d9b1b2a05dc6c982ff1b3e18e42f8830798b23f3c34042ff87ea0aac15885c305fe18dc6ce8b03097611e481184dd0d150bfe17f84bb096a283c26e859b1b310bfe1fa854b0d021efc2f983d91b321374642427d84060db20bbc2ab055e0d041958d9f0b8e366c2e48d9507ea18e415884cf1b3201e43578775039e090411d82bb05950346166820702ee171c06882ff034e1dbc13e81cc85ff36d415782ab06820cac19082b11b72073431c876f1ea61ffc77e85ef1b6601e40f68263137a0aec0e440d1859a0aac10385c3056207343b78f531dfa07b40d38db51b46099c6b882a11b7203446db86370ffe05a42f98db2854318e42f887fe834f3bf40f68263100e3c542e183f507ae17ac22e883c82ef0b34062c207018a000c00285c905560ac40e6877310161dbc41788071e2a3d4c6d48c09180a0df431e814b0eda343c1838a45093613740f48dae818b17246d482ab0562052c3bd8d0e80c31ef43e483f507ae0f645c08fd1076a15b424581a70a8a13ec414403982a2007c01c80610542031410c838f05fe05dc09043578c721202183c3570d3e0c1c26c41dd83ba0d5c42643a7856e15421cdc4ff00720b54462438d8976408a1c2c20707ea02141da438389ba04521adc20706b602141bfc7c900790df62e385c91b590dc62f885ef1b49099603b826486df137429087c686db1db4272436b800a000c1618127055a124c0904367836a020419582d905aa0bc4165824f04710d86170868a86bb080437b8faf09ce1dac3188212817b090c40f4087848603ac65982670ede1dd439d8735010e02f21adcf850eee019219fc02b05ba0cfa1aac2b120c10cfe2e1821c86730dac1c14333804a039a198c56d07a213f4270432393de0c5217dc2fb05fe0aaa184c45101d90336066869486073d8c63142fd86420b5c0e442f38d2218dc41140d18dee3e9c7d480d10d0d0bc60da81c905760bb616a82aa85d311f40e842e788f60742172c5f10be63b7a168c2690c190ad63bb88d8856714a40e842a38baa1082148c6590cbe145c802428b87f6083440382e8850b081424340d381a63f1a065c3f501960bc2141c20f0399034632880d0836f13ec0db41e183c20aaa13fc6371075010e2828042819b01a4066424b80520a42088c0170221091e19189ea83530d9c0d44055803e0152122c01f06d9089e2e48f5e815f127c05742258af627ea044c4830111087e2a9858c8423155428a41e98c6e1fb42c786911fc6164c33a85ed092e151c1b0850307b61ffc2b986a51061078601284b51e06089a0efc00b01de142a0e2c5f31d5d06ee2c085830c4506a62bb81a8837314640a141b78a7e0dba0d9c8d30395066e24f82990c4d05fe10984b882f33d8c4ff403594aa227401a892482e70b1c1aa41618fbe21b442f80bb10c5053613582071a8d)) (q (ReplayFast.packedGroup 6 0x17bc31d83c9187e3e1478a8c471a52071c70b83f503e232042c5826308ba370c315801f00e20dec07340db818a053c00681c705fe036c2f78e4907ea081c15582b10842044c728414f801a171426681c71c2d047e012814e80870314006811f05ba38447168e210c7630fc60187ff1e2a1c9c3bb81631c4a0fd434086d90b1610f421d8dc51af23c8469583df0506083c021804082c718ec0b1435587fe0a0c10782b114150b761aa82dd059a0bfc08f817886ab0b7408f80db05ff108409040db98061ddc06d42dd823e387c31d8c3f0ffe3cac0e38e17190211841458dc31a523c846bb843d1701058e2e08f4116ea13c422e86bf0eba0fcc290900d09760ea2090c6370c76394208fc5ef0be638da062c0c51c4638541038e3f02420b340b182dd1c7a071c71c89ff0ef21fdc7df83f307f634bc1cd811e85bb171431e881882c738541038e3f059a003471785f308420b7471e40c582420b340628e1d1c56081c0f787810e2a22ec01e81c71c8d0316090800d02c6108417f83550b8a0cac08f81c70fa601c471280c51b8a0fae21e844e86ab0484006816308420bfc1a2c2cd065605641564303887a3d2217fc163059a0bfc7148e210c6e17cc3ff85c104fe0f7c7a084dd1a5612e425a852109761d74340900d08ba38941f983ea85ff0b340e382ff0be605e431b8e4507ea27fc234878085ff38cc718820707ea0e3a17acdc91a623c846be42dd8c6e3092162c20707a1058e1668e1102c6384c19581350fa601c46bb8dc3087a071c2278e1682c7108470d84b10be60c0c13f8f45187e370c26e8f711dfa311c69481279e4212e40b18d768243071c0908e471c3a38ac71f83f505560ac41624121838e00340908e111c4a388c1fa80810556388415885f3084238a4348856b095e080c1b68d2a824300340908e150842171471e8637024e02047174127840e38e42f98f39078630fc1be8dc7051612b2090c00d0242108404082ab0562049c2f983ed0c6e39141fa82c59eba11a43ba41279c6238cc10383f50225048670b84210b8a12c409085f30985029e15582af0562029a06dc0db055504860408e128127000c0358151012604840938fed04710a5e09e8cbd02850a46158855c825f04bc54041dd83ba0a520f4c1cd0ede1dcc7a98f15100e20bc40581e883bf01c4792413b859a04ea0d7c1df047d061e0f9832105fd025600c85cd0b620b1c1af84db024e04a41a29031012a061a0acc2b10639036e1588f5c8043081461f87ff1dfa3d4c00dc1ef077a036a006c01b02b200840068f6715022914122815106d60da468381ae8043006c0f0801b0972056472682911c96008437f8e268043137c7218d3307f600841b942918b9e0b147b282ad05220da436386e7052e0cba0acc01b03c205620bac4b902ea12d20f0c4b9096a0b840bac9f11f4e125a0acc159003612d40f08e4d02ea392c00d84b50976137c72183f5076a1ee440583550b1d07862698e3a82b338647268e2702b2006c26f8e43096a12ec10384d31c76078425441fb8afe09120f0c01b0e0505d600d811482b3137c721801b1a66008425a84bb09c20fec71d8373099d008600d82cd03c212d424d82aa8037008400d40d181a21bd41d8402185ba0082089cfbf1fe60732031c657096e05cc26c402185560b0c70c82af05560ac400d84dd09be390c1d88d330042175c089401b82b2389c26e84f909be390c0ba8e1900360bd472581fb0fda38ec41685d10ffa0bac03184bb0562163a00dc00d003634cc71d83ff185505d626f8e43040e1a8c4ff83591c761dfc1fd88331a661fb400780471c95056627c8e27059a05d47b28e4b09be390c26e82ab09fa38ec2e8801b05d612ec158858f104e13b41458159080234ca0bac4f909ba0b3471384df1c860aac27e8e3b1c32081c27f8e4b0d2203442768d33001e3d9c79e84d31f223e640918b6b02ea06ba27fc2ab0562137c72185cd09a20bac00781cd075a34ca27ec2b117de1efc7a98f5d0586386227dc071026913e62798e4c89cb170c1a744e19352311a146c28d145e1c2226fc5d5038d13662aa853c899f134472544cd9c3e0fd42f785c71c3618e425944c3860e1e0a260cf211aed11e612c8d2882fb12e40be84b6842b14ac10a440988ba0e4a203c409080d08b670a800f096e1e0c1164259832213cc0c884b502e20b8423c82588547174c37b8b650a2e124a0c8ce1d096206441518e1683231984258863b1c3e06443df8f2b09820ee470a44c1851a12ec0b9419187f60f3c018866109622ed426e86710cc612d478b81910552103c5978e10897f1f247c287bf0fee083462386650bd912c670e86371c3512b67908d2e8227044c15544a983de0fd435c449f868a1b144f040958ac202540d1438b87160ab21c3c579070d06a642c876903510b7e258840c843b0fec789870880570b7c2ed802b0439126e08b8142892f341c7f244938d0a20dc346435386a6278a248c61b0c190d1e1a38369065d11be2ba8531096d10be21782e788da0b9a0d8c4a1095606c20fcc5cd09a23c5c0fc83c4844f00647cb84d303f20f1a0b7c5c9044e405c0b7860a86a317244e042e988de0ba20b7c35102dd12062788f9688fb14a478d443f89960acc0e8843f097110ce218843308da0aca23bc0250d690e7e25c84b50a6a0e7a085c4a90215) (ReplayFast.packedGroup 6 0x8c03d40f98046057403dcf3709e2054403d8533013901ee278824480af015c00781e71f220ea4299840703e1015e0e981c102ba002c781803103a6079c0a8877b0072048c12282d906da01ec05782cd05e2080c07c805700fa121c140901d02c20cdc17781490e9a1e541dd8248838305747608f0304ce075c3bf883303c209ac09182451dd207047734047808e0e9200ac5c700290196103806483ab05ac0af89b48187099c2f9822d03aa3d04061816d08490f0e2e483c4877717cc1d8c267040e3e7c2d5414f84ce053a1d2c5f304590e062f98dee86fb0b34158848686f726546488cc886b30cac127826f04710d3629b817c81ef321407b84e909da0c42191c0250cb50c76102901c81430094050431b848608145e8827285db33ec3df414f829e280a050c47f014203b2169c33b1cc90aa61fb86ae845b1e043c78c8e80cb1dd43c0806480371dd43c0801a83bb0df41a741d38a6e3214507850d1e6613b409341bb840a11ac1fb8402822715741588112814f0d340538c3883230c8c31440a58dc6184c052417f8a6e12dc4ed855b05a603da0a7c2b10b55049e188842e8243090c11040d1862217dc0dd40c5840e0fec1d883bd06b1018e038827b0475011e7a0875c8087003c0f840158dc605cc1548f22801b0784021801500c600342eb8046810b0fd41bd40479c5618ec716400d801a010c00a8063008e17bc2eb8e2c808f018c02185c3001a05fc0a7804680c7010c2e1834f002a03440318e410c7638fa031c4af018a081c00a81211ca6391c31c83f51c9e02140314121895e031410380150c760484724808507ea018a068c4af018a081c00a800d058a17bc7298e491c820fd417a83bb0d221ed4728806390a6018a062c043024e12bc70b80151c3e387400680430b86064431d85ef19021ab461f84610e2a22ec1458dc30196130469440158086170c0068015018a03440bfc5d705d903462eb8047065604d4291806b1b8a0fac6bc40c5801a010c00a871b05620204166831d0b8604d42ea8e17045a0642023c5d70baa389200ac1e103a60314021800d02fe005406881dd008d0bfe1ea82ea808f139402341dd840e0bfc0ee83a5095204ec12185b70935077610385f307a103462e1834f1c5d00561c08423002a0f0c2e1804709a23c5c26e80d0808f175c7114015840e120417f8015048604ea00ac1dd008e003c00a8d0883bb077469742ff8be6118417f82670a42307418d4481840e079c018813b043609041dc83fb1c7e12fc0b9805d176a0aa430886630cda2a42211c3810be60b141c583c38bae388c14d8d2a871717cc2e087150ffe1fdc392820f07f600fc79c858b0d4d0e062e18e2f09a2011c78b800f09ba0344696417f83a60314021800d02fe0e042f9838b029e175c71586371c51053e1fa85c10d021c5425d858b096a13745da85d71a56053c6e2438b8be6081c1c583d108c212a409d8243075e126a1c0ce351c66120434882f50bae388217ac3f5040e0f442f686bd102105fe06281d30086170c1fa82150dc605cc25d82a9098e196415883810482050402e84a704260744211817e84db17cc121843d04d9074e02185d3018a010c00684af03a6175c71241d39c6217cc10381d31c720ee424983c300423ce417a41d39c6217cc2e181d309260f0c01084ac83a738c42f983ab0dc605cc0e982a9092e196413382b10912075a257c5d500851226126877883a71b8c0b984bb0552074c2444191869e3852062c043018a049e2eb8e10818b010c2e9800d0086175470b8e1d018a12c40c88d290536003402185d51c2e387406281911a5212c47098e1507ea05cc25d838b076a408c23087b709ba370c7b88126818b384c2f987ff0b8230fc6018f2b0e2a0a2c0fa8d291b863c846bb80cb1c2a03141eac3d5080213141db40cb887a032a176c34f1c450af615e82ec835f01c40c381af055912660c480f1022a1b9424c44ad86060bd2254cdcd0c6e372a250c1f51805126e6bf86371b01125e71c8e3105ea10f41218173097609b2249ce470c6e3912240ce350c6e38ca1d2c3a51c7d0fb626a8172878f1a4410785ec875b0eb44244027804e3d2a031c5c700c50ea62958f32874b18dc71e404388ce010a1c5c3f50be60dee1eb87910f8612ec7b88c79096d0d8e2e68fa88203173426d82c706be0e2c080865e85370a6c02c8f7882eb05d479e84e707490d162be849285470a8c25a42ff88c20d8c21242959e1a205209cc1390d0d07766e38f211af5012e0ee84f705c2012c14a404383c2010a16ec26307b90a0e2fa84a104261b2a0f0c4f303c108b6038806b1b860fac6bb41638902058a0f8cf6700730e6c01c41c782a2103201cc123148a161401c41638032134c7c884b509d213b429e85ad13b6155c1e38f99082504ee4c480a7859a029a08fc3450101010e7b78042818b08b425a4043808638fc71180c51c8218ec00685ef1c2a081c1e4813b1849036e7ae82b10b51010e0218e1d1c56071c1ad8e4680c712dc25a857900c5010e062800d0086036c71685ef0c7630fc78a81631c4a0fd436c858b087a371408f8d7882c718ec70885ef0ffe171418185c71af238a4035866f07be34aa0a7cf21060635e206dc04301b60314006814f059a00340e381630bde27fc724878107ea1af20b1c2ff059a05e20a7c2cd1c3e)))) (q (q (q (ReplayFast.packedGroup 6 0xf940e9800704b20a6c0c9805704d6015c31c83e31d0d09660e9838904b2350c1dc854f1bb90ee611683998e2a17645da425983a60e2431c863b0732083412c8317012a153c1d9cdd906c6376a04acf4d1dfe09ca003c1d300f2025414d800f0326015c00383b90c720ecc74543b99d0e0ece2e9856706420c640bb84d305ae11bc1f383ca874f0f641eb84dd08ba12d41e08430812b02840e983a7012a18dc135409583a6025474443a7814218e431d83e3074b025474343999a7e0d8c6a043899cda18e431d8e6906c639aa1c2c3fb159d0e067f0847686f70fec52c41bf87da06fa1bcc0f91d050ba631c8e7a851f01cc14785290a621db403982e9062210c21b2c28b187d0d7621e837a86a33b242f88ef286470c8c746433f82961c4219bc63b1dc50cc679c80211a1d015e31d80568647006473141c58be2071218fc3711b4d0c1619f8c4685ff17cc2f88ef485fb0de431142f58512399a177c4571d910b7e29482de85c30f8c735426b87c63a2a011cde50046375a0f2c26b1c1e18e4705419d83c606740f242b79dc218e477242938be617bc75f426b8c6e09aa144c5f30bde39b2140c5ef1da509b61368ed10c6e3b4a136c63b0c723b3a135c63b1c19099e2e385b1058e1972130c25f1d6218ec759425f8c7218dc75a424b9cc218ec72f42498be617bc74b42218be6356a0f4c3f3040615aa0f0c45d10810776262843e83b7123419841bf8b8e1262080c3b902010626224835082df11240b7415f86320bf20a5c305063d04ee22181be8227171c4b240f9830a0782058c5ef109d004e009825e8113171c0c4401983860062032c5f1073101861b2828880af18dc744404f8baa092c241808900e209ec014862701c208ec255804f01364062020c1c904e218cc1ee403b86ba3ea200cc1d3031a008c02b83cf06b6006401d804100c217cc0e9818d06b6081c0f0802303ce0fb41d78dad1b5e15ac0af83f30292343a020c061075e36aa01dc35b040e0784121813b00ca26242f98735059a409415582b102960efc15582b11dba33846ae83ed148a03e476d401980ae0d6c01184fb079e00ec00c804100c316dc0ee404189f60ebc6d04019840e074c0c681e10046009427d807d00ca1c543958061036a0fb41d481a30082134c00c84b508823e6426e82b1018a355c5eb81e91ab1010610381e71d7a3aec02080b11aa1010610380c507f60dcc26e8b3f008103e626e81e880af015c26f818d0046074c0f381e101f217cc10381db07da0ebc6da8db702be15ac68883f3029103e601184fb01f20ebc6d140f9804613ec103818d03a6078476281e700fa06d41f683a90eda3b0c34b83b70c6e1a4423980b10436354c53a8021083629b4252845314be0ffc75b40b180160544089814880af008c0e984fb0442015c0c6800c80af057401181d3016203e402b40b18046074c26f83ed07520ebc3b68ee7076e36cc239871d04861dcc14989891016098c1668631055e0aac31482b10d9202c42c7422189be3b020f8c78110220e4a0edc2070be604ee121813b1e71075e78587ff1e1e3d4c05e404387e6010a089c3f3022507061038f3883530b847624067a012209417c82d900cd05b6038832282c301c44e3415987520eda00dc0c3040a006a0a7c43712c500e61368f4f007103e620f8a0080af078477440398be626fc3e687d51ea61c5c05e402383a6008c0069009059a0564412402383a6079c02b8023007200c410d80f902ba0fb410281e10eda1a5c1df8031079e103c6fb8df9023f0fec0b040f9840a00c41e7815d07560fdc20780f91e06273a07cc6a102d605b45258a5b0d92298c0d4875e80731db41f6815d03a6078434b8f030752008c02b81e7007234846928d230436081c31b86910382019417a89d31a363d0468e816d151a134c00c84370ec1037e00785c905fd01861c28fcf17dd008e02b81d30046137c0ae8dfd040a0fb40f08dff1c0218dc0e083810041008e02b802309be347a011c15d00460574781805703a6079c103814903c2048c122826b07e6380416684dd1bfe3efc60c87ec80af015c0e9814f01f201841fd80de81f3074c02b814f00c208140ae81e71e06086c0e083bf040a0f3c20780f904ce09cc3c087790e2a1fdc08f83ed03c20fec76d8fbf1db9047e1fb846b139e02dc7fb40f9840a3ae41fb83b3074e273c05d81d681870fdc234406180c21184061811f01f207561df8d5080c32f945f0811f1aaa01841df8d5c829f015c0e981e70436137c0a741b38d2e05863488a5e829f05840d9815d1e060efc0a7415f8c6e00820a7c3a90eda0edc0da820502ba103c0a781c11d6e0ffc4e7816b02be05b4525899f14b60c94363902105e20974318820a83831c6c1be8080829f17cc0a741b389be0ea40ae81e10eda047c77483b71d82169c110808703b60fb41208db30ef23b9c13483df0c623b542e4860a82c3058426f811f0776354a0b0c4df1ac1052600581f080af0ea40ae8f030072015a090c1d5132605944f240f9840e11841fa82b70366162a01cc1e7048a00e402184ed080d00e600583cf03ce09143bd812306da137401c82cd0711037e06f806480c3099c09083b103ae3e14030407b84321c4202bc05702ba3c0c09a832b0102000c00282d9075209140a882f109da098414c829d0471015e07c80568047) (ReplayFast.packedGroup 6 0x8343588d4284d7137c144800684cf05dc26f8007014603c4110424b82ee398412581f504b317bc05141f589be001a023c17707c6137c0238e591cfa096473f81d31cf217cc0fa8c030c6e0fb473d425989be39642f881f50792001a114c62d1949011e26f800708c217cc02380851cad011e2f98461008d088602b8e8b0c723a1a10fc6391bfd0876700863b1c05085e31b80a283f30dc418f85f31b7507c617f82811d9507ae0f585ef044107ae6b285f11aa907a63de837e83c30a2417a85f11d09077620b85f305dd045603b81ea817702ec80340f1822a0dbc07841d7932a0fbc42441bd8892010a0dbc3fb078d066e10789950cfa3efa05ac5890b8e02d2068c0d1075210ba0c9c8071f7d05f61cb855c8203040425b40658a4e01920bbc5d708cd01960f0806482eb17c40eb416f9b5e3b94121810e82930e044fb411980e23c9419481ab0231011e0fa80470f920a5209bc3f7096502760a8801f09e60c4c12285310139040626e838c81f714e403686950332062c09b8c30819b0fb473940bb88a20332051c4610851016631b83648087134c833403d8892016423e80a2800f001c01e8e7903a639fc2f8809505a500f6003803d008639c41fa80fb020204d4040871b09f60cac03582f907da06d474082cb01f20b6411c8e83025a0bc414e8a070d2202ea080c0fb01f203240df8e811ce20fd474186910eda1a5c05d801f06da05240a882fb006e086414e840b108e09bc0d3860a81f7396c73385f11d0a06341f680fb0b86040437b803b040205d422e84dd09ce0b34595828305b9040607d85c307da3a041d48e7107ea3a0c348876d0d2e0edc05d863106da052417d819b043103ee1f68e81075239c41fa8fa91d061a443b68697076e18c405d836d02920bec10c829d0816182a05dce5b043602ec69e4043807a0eac41a834e807b001c02183e5007a395c1a68e610be203ec72a403d807a395403c817709c614a42248f6f151607e4080403d8be200f2021c043000d02d605a87d2808704241df804302dd05c63b6843282df074c73b809f0eda05bc0be85290a6210ac21682b30c6205c415782ad19ca0264213417184220c54213416f842e04e2021c3e5008603ee2b3831902ee14a403c853102720c840b580fb09920aec1f4416b8596087a09cc3110865010e2f883bf013e398c1fa8e691cd61a443b6869700860db4085c2031f7e11a440840438436103c0218d368203112403c8cab0c2605ba076c4490b92003c20081dd079902ee2078043841a297a003c007008639e205bc01f2051010e021809f87c62c0c0b8807314fd010e02184d504ce03ec04f4043877e074c73f8e7d0c7639f473d86911cde010c1b681e90291010e72c8d3b041a0ffc80d4007800e010c73883f5096602dc1bc4097859a0f741318096816f18ec31b8e8507da3a02021c3791cb602dc2e0871506ca34f426984b509ba010c1ec40b786f218dc740829b1e2e34f426e83fb097e2ed205ad00708a2409c472825704221242059c0731e49025603c81770eda0acc2228432800f001c04a85bd1cae12cc0598dcf02d2398412586390ba6108472e40b381660f8c72f824b0c6e0fb472e4095812a17041cc82291a69028e0fc8a8a812b02541b184d1141e092a04ace5d0c7200f626b8e60800f0f940038095007a028c18380b4814700f405184a1060e398a01ec1d3007a02dc0798ddc816f18ec0798f0313e2376a05ac0f31ba500f60e980a3020208b438a88bb007a16ac0e980b51cee18e431d83171ce639d41a582c10ba63ea4166865102720aba05ace1f0c7218ec70d830f1c39025600383e50436103c0e98095016a02ec08580b702d603b423f84370db234e41fd87ff18060d943fb8f851cea174c1c9416b9ba63c0c6118c1f1bba345c1fa8c5919021b648068317041a0d9424581b71e22200c15c89ce816f370c05b8e14817701e405080bb1ba604ee1fd82f68217374473180b781da10dc36c40b5812a02cc78180b5094202da05ac0b3081e01e405a80bb872212cc69c40b79a6e0834143409583a6025405b80bb0142042a05bc40f03a6042c03981bd01da11fc21b813b07f602dc73b83050d5e0b340b582ae816f08341fd84790c7218ec18b8a4b016e05ac38a838307b105ae3c088110e120b44131862d032102de1fd8e73016e3a1a09dcd430c7218ec69f830f1a81042e6ee863b07c6376a05dc1d31ba239b47318d3700e611fc31d83f51cd602de35785d303e1025620781d301663c0c04a810100f204ec05ac3fb041a273c05b821d14aa098c05a846d04760d2444c40b7841a0fec059845d017602dc655837b0216226204ac0b31e0611e420781d3012a04ee6a1863b07c6350204ac3fb041a02540b589ce820302cc736863b05c1001e114800702760404250854f03a6377468b83fb041a064c150856b0b82300c3fb8ddb0e2a09620c9c365076504ee09d807918d504ee00383e5014201e42b38177027618f410885c1187e1c540c983fb06ca0e9c7d4826a83270eac23a819284d735041fd820d168207aa09dc1770a5202841f183a504d613442e68f1702760e1c22483c284d70d9469f419388921044545410187ca040469b81931e06003c08181511f220b7c1224101841a0fec0808e690ad617043ff8c031cd61c543fb82599f0a174c20483d6800f)) (q (ReplayFast.packedGroup 6 0xb341f98203071d002674882491a8a075c74684df1d1e0fd40f28ddf0b161efc79587f719aa364c1da84bb02e63a4c1b6800904063efc74a41e59a8a3c8426f8e8f1a8a075c7468e9104920fd46c9843d19aa1ed4403841909ba080474a83ed06da150c74941d781da3a4406f82488383056c2ae41b5877e357a0d1c3bf04d5067e1088e6f00323b620c1c319064205aa0b3c8e1003239e2095c2111cca0064763411384a6018a07dc5f100a100260a8801f0012060c7fd84f3062614cc09f40eb8ef6353a06ccdeb03ae353a061c77b1a8d012611e823f055a09e402440a78c7239a2028c4df00a102261b48011101a02240944051814e0b140284089833e0cba028c2110112008c0538051051e084473c82110046170406c83af1b11029e02880890186042400c80a7042a038e1d783e2814f0064075824301c6029c10f40e3803203ac01c828f1dd618e477340c381120424108812b1cf6074c31b80f91cf902f61d780228113044c162811301c601440e98223017a03ec06185b106be0d1c04440c3817a0c240e980c3045a0432061c0bd00da074c061804701ab1dec0a040bd817a04240e9810d03a616ac15880d50486059a05ec1d30212068c05e8166834701cc08489c703a6030c0238140817b1e3c3ba80bc8227084408980e380a20d6c071416f887a402a0b3c16701a63ea2071c10901c60142020c2db036a0b5c02040e3860e08440f381f5004605bc0718227075e363431b8d8e81c70ea40da803b05ae0a8c23984e701c505be10880f90441053e31d83e31bf1043e1f1821c80a301441df821100460ec40878211058a008a06dc20701b5043e108802300320424141410d87c60792028c10900a1039e6dc863b1b6d018673e863b1cfd0146023805100e60efc4e383af03a603740738211082e079c0fa4051808e0efc0878f2100a2006406e82111806043438b800d02de07043ff87f71e163e3c60187170b823d0400c8dad1b5630146d48db10162210436883170a4e081c0bc8fe30ad6122c22f86c110060b3c1fc8060821f0ebc028801901ba039e10881e7029a0cc206ec2b7053a0cda028c2111cea39bc739863701ce063402c86911a723c840da83a90346014413e8c2480a318dc16682ab0562037425d805081cf084473a8e730c6e39c473b828918063c2c38b8f8f021a003407383170a4e158c08785c3029e1b02144c2111cea39cc73780591a7108561448eef0c763bb20b3c2a102cd050614982948227105c0f3800681cf08447388e731cee18e40328f0a805300a424180e6820f06ac083408d84a6044c10a808d028102ae29880aa854b0ca4671425b84b63dca032c3171e1e3dc47c7806482cf059c6df429d8c7a0a72150c6390c6e370212dc25b0fd5038e0e882131a0e121437c837501c60722138c5ef0a4e3cb2059c0f901660f8a071c271054a038a14ec637056d0a1e1928286853713b41cf42959ad218ec6b342938c6e18e46b542898c6e18e4778428785b20aba0a4c47f0291040608084b8829301dc218844502910a0e6fd86391bed087e10f8e0285033b1c31c8ec283f73afc31c8eba8307040c3bd831309e607ec0c1824483f70c4c58184f303f63f92135c29305ca3ae20f1c313160609ac7f2414b802e0b240a581e2835b08cc0e481ad020d09ae2d285790689041e03883330e46128c083426782a61572114c0171ece040c0a8836a844f10f41fa84191e1a3cb206cc8bb1e8210f479f80d88423172c08841dd887a034a0ecce830be639aa065c3fb019504ae1748e7e81fb11f42258227025503ae6dc86391b69032e07582ed0b15027e03a88090652098c11e824103b1025e0ee8350808f027c07c402f8022111a011c02f07da00bc1b38047005e137c6ea8dd902ee373c0e980231ba217cc0658dd307ea063478182110c6e376c37b85d31f5200ec15182d701fa0a0c26e80971939084602380cb1ba6137c6ea8c59026e13741228d168197011c01784df1baa05dc6e785c91f52376c31b8c3f0516037c68b402f82ee137c00380471bba00bc26f8dd5061e376c31d85ef01960c1c6e940cb817e00be017804382ee07d2017c0471bba08a46e885ef1bb218e40648dc30a4e3cec21b802f0086374a017c0471bb218e42f784df1baa170445d8c3f1e2a03246e185271e7610dc06583571ada13743e98257005e12e4108860e845305dc0fa804709be37546ee85f11bb218e41df8c3f1e2a0a843fb8f2b1ba60d5c36c83f50196137421b8d6d096a00bc7d489c10452376a125c6f707e23ea2066c4611e8d02ae23d8a86808f0efc02381770103137c133404789be03340238e650156020473741a1821239ea040c4df1cf204d40358d89087a020438d82f9000a000c16681771cb20d641828d3b02a201ea055c3e3019a137c73e84df019a39fc31d8e790bde011c7328e6f0192385c18185631b1210dc03587d304ae40ac18c81a1037e0044375801f0155033612581d307c6092c02380cd06ce398a066c24b02ee011c066826b06ce092a135c4df1caa39ac733818d07ea162c3df81bf0fee26147df8203041a0db469b40cd849609ac73a8e71014618dc066426b82ee137c00384610109092e1f1824a84cf105c003424b849605dc26f826704d6001c06484170bde39dc74583f50b161efc0df8f2b0fee3a2466a8fbf1b22) (ReplayFast.packedGroup 6 0x3af2055c0090be237ec18d8db0810f0134039802303a601b401480ab0142021a055c001009a01cc0368009014237bc6d183e302123b1476183ff0335028600d8008812f0024026806d042201cc01181d3000202bc04b8e8f1b26377c1fb83e302123a540cd8e92812f074c026807300da002401885f11b3e090c06c404d851e00a40b8844d088a114404b8531009a0aca04bc17108a21134014843508f60b9c026c4e909920554026840c810f008c0bb80090be2380c0558e49010e3aa2045c321055d000603c800100930b5403e400180f2012400080b5005201f4037c2bb072a099a024c0090062028403c802900de06040248153052d01be037800900620284045846d012e07f44fe813d028a144c159409788f6074c01482251f960c42045c23119562a1c2ff819080df002401880a100f200a411d829700cf054c03e404d800204fa014c02904ca00a40c7804d0012083c014833b0012013403b8177012e09040e5876f0eea3bf404585f100ce09cc75482a9018e3a82033c0970482002402681cb0ede3bf43ba80290676019c03b81771c0637ac15481ef1bf60b34037408b812e0904004804d03961dd4014833b00ce01dc0bb808b1bbe37bc02d82a9059a01bc6f6408b812e0904004804d03961dd4014833b00ee05dc0458e8f05520312045c009005200c405d802900ce025c120804d00b60b34037800903961dbc77e81ed0eea1cd43938f15067605dc05b84370116368c0dd8fde816f07dc014406f80ee2a2c2249017022a11b4297800105ce14741e182750371019e05b802880b70c74004404d8052084405b8022805308440148023012e01340f0800900620cb4143806707c2016a014c04d01be006407784bd00de00a2077c04d01be00640048097048232cc3b78efd0e4e3c5426f88e10376068a014c0df0012081404b824119661dbc77e81ed04c63c5480e82cd009a00640d581ff0052238202dc06f00b60a7c193404d81be013407740f387fe0022077c21101de008a06fc1770192037a077c09704ae0024018827b020d037e0c6809e818b031c746409787ca025a05bc00900620c240a44097854a084404b8023016e078204bc18d09be0a94470800902ee027c102818503e20d6c06283fb051609ac26e876f1e2e073404b82b10e820dca05bc32d104a00940378ba4815f3a342f88ea0813f09240e28e90813b377c2f98de480b727dc128832680ab37942f78dea809b027c004403786320afc156400980123f5c04e4009801200dc02d823b013a084402a804d0652007c0ab82d5052d016e00482570652084402a809d009a007c02d409d801200dc03ec1830091013603e821100aa008c04e804d0bde02ba026c07d04220154011804d006e00240da84df1ac60ad40f44037809a0024038806b006e02dc2f78d151a4e06d426f843d089e358a05bc037013a01f400480710422008c057c4df016d024e2e9830f03c500de004807100ea024c781804d077e00da055c4df1b71024e049800900e201340bb806b1b3e37ac04e8eaf09be3aa423083bf07463a82049c00900e205dc04e85ef09be3a8c0558211004601d41df8e9b03d21ddc1b682030b72024a055c009046e01c40358075000a0ab402d82bf059501f60bb809d009a01f46a5409d812a002203dc77b03690156004807b0142002403d80710156027402a813880f7002413d807b02c2013400480af0bde409c68a40af8012409c689407b8012018c120804f02ee01ec05780071a9602de6b083bf06b63572057c177009a17bc6a78d431ac605bc0da407d8bde353a03dc00900fa002c06481af072a01ea02ac2d500a9027604e818704aa08cc0c0409d93ea07cc0d2407b8576070202dc00b073a056c19f404d86ce002200ec28705e1002600e8009009a08440e9801900b6137c73c405b803a00240268211003217cc26f8e64803b002402682110032008c0f383cf000e17cc69b80410032079c1e78211000e17cc1df8e6307ea008c00e81d303b20a1c005801505e2054473480ff0216016a026c0090422013426f807b03c20d6c470407b89be013403d80090422027469b835b1aa50276026800900163d9c1f2800b01de3c0c1d5803789be08440f3836d048a048c17d8219006e0a641cd8a8f015e18a2026c1a300f6002402681d480f717c4004807b03d60cec6b182111a860d6c0da407b8be617c40048211009a078426f88e1077e0d6c76f404d8206002c07780b702a23c0c02682cd05aa137c108802302a2002c1df801f03ce0db403d8203072e0a44243400982ee00242f9809d1a9617cc0e280f301be3a6a079c5f3038a03cc07b82011d5903de2f981c509be3a8c1fa83ab07da0db40858eaa81e713cc75684dd09be3a8c1fa83ab07b21efc3fb83ed06da150c755409d801217c404e80f301ee099469540f781ee09940768e2281ef0cec132834d1c4903ce1f28e2c81a3090c03e800b206a073c10182b102fa1c4204ec0090be202740de81d31d410276004809d001217c41a68d4f02ba0fd406883b50976002c25b85290206071a068c0f30f6a3c541fa815d07b213747818244813b0cec2f88ea9141e3214286809d0b8a05fc17380f6813b17c419d8ea90a6e170c06840099a8a002407981d7013a1c643bd409d86763a340ae877b013a042478182291d2a3a4c091839b06da))) (q (q (ReplayFast.packedGroup 6 0x37b200ac3bf002a137c6ff40158066084400a4033800a043200ac1771bce00147068df7002a03ec6f94015800205dc6f38023002a381401083031a461ac46b94015800201e409d87fa801f137c1088023000a380c1ad8dfa8017002c10880228017000400784df1bc60f8c6f480051bd618ec00a8de7007a002a00ac001001e137c6f183e31bd200146f5863b002a002e3ff8de11ea60f9409b8d190016007c081815120d235bc0688dde802b000426f8de307c637a40028deb0c761ffc3fb800f01da06dc68c400f801e346401a80151bc1003e01a8de1001e00cc6e285c908020bac26284cb0536074201ac001000a37ac1f18de90c76137c6f180331b8a04dc68c8525000237941f18de9000a37ac31d83031add00ce0848de70002057426f8de307c637a40028deb0c76058c6f083f5026e15ac13e8d188053000418682ad055e0ac416685930d520bca00ac001000a37ac26f8de3017e134c6f384b50c721374202400582ee001400a8029000a00cc29d8de480670004002802909be378c042845d007500a626f80051bc637a41f68de7000a18dc0048015877e3782004c001060d001610880190045000e0958e8e8003002400a8019000a00a400a8003012e0004004801903f2090c1088177014202aa004c0290006025c0bb800100123a446cc8243002900260bb8097000617cc6c983bf1d1a10f4000809f00520904004801506ba083c1ff8cc9013a1ed440385eb0c5a01747498fbf00823a52014c003012e05dc1df800100120054014809f006617cc7468d93087a1162019c3bf0002002474d83ff041e2124171876f0976201c0b98eab16063efc7564029800200540e18009000605dc1df8019196609ac002877709be07a40264015802a08440214015806600240008003005208341088023012e0efc2f98d851cc610f41ff80411992076400a87b503262612019c00102ee000c108806c805308440f04005800605dc1df800104d602bc12440038052025c0228009000a0814018821102ee00cc166804905aa0b6402d828503de000c12082b10f021cac10d8035006e0b2a01ac00904720c640e4855d0c66051c07482a68067022c15582bf05760b2c2d88033008a001400c821102ee000400480310392093c31987eb0b86069c10d86270c4a012c37d8471054d00ce02280050422025c0bb80090062018c291824104aa093c02d81ad059a054c2d8808f02be0aec10d802d99fa0c2a002c005042205dc011804f000d00161088097001200c400280930045001602280050482016c16682ab055e0aec11a807c800b011400c800100c6001426f862f0b5a18c424e860b0c1a171c3758099207100160228019077e00240188005081e00b42ea88171ffa13ac27a841509560bf43134005801200c4022821102ee086c0318205003217bc04b83bf000a170c069805f006617dc313826303da1e0445d8035033e032c6fd403581e63352019c5c300be002410280190bde0efc019841b14a603cc0cf84611bf500ce1028a6514aa07741fd819e800b00240188045042205dc10d8063040a025c1df802900a6183c3058353066a18c401980050aca00d45328a19113a268c53a8a550106125419e854d0e0a141c3f740358aca002410280190bde106c20e889b14a629b450b89a114d6123c382850700fe15fc2a48d751b62046c146400580a6182c31880090062025c19a8045042205dc10d820500320004014800503a214f40aa803508361074535400580a6182c31980970052183c1a9804500121ba42ad800504c60b2c50181531eed014e0228097077e0004004805308b6168c2b085590abe1824319800504c6280c1588129024a000c033400580c608ec11c8003000a2da4094830106820822029c0450032000401485ad0b4e18c429e860900aa08e431386290ba6014a02ac09700520d4c0048031008a08440bb821b00c60064043820504de0ddc02a8339024210744d28165149901561ca82bd1735011604b8177000200a41b3806f008a01542f78e610176090405a40bb877e17bc750843d08b2002205ac02902ee025c1b38001008a01542f78e61077e3a84037800900c60d746f54055805205dc04b83670002011402a8e5a808b002401885cb0296005c4c3804504b6067202ac097001200c402a809380c601c412a824f016a06b202ac17706ce000402a83bf1d36025c03780090052137c75183f7012606fc756819b1d55025e04b80b780d601f405ac0491421025e0728177077e000404b85f3016a0c8c13540b5812e17cc0bb80b5016e137c74740b782ee025c2f980b500020394036809f001200441fb83ed075e07a47498ddf0eee11841aa8791102213ba05ac0e5017a02be00480010032137c00d88e0812f03940bb809701570efc000826b1d36006473840a19d9a028426f88dc814300040bb80a11d21025e00080e502ee0efc004803109be01341fb80971cb6027c1f6876d1d56086c207820f012206cc7564097800205dc07284df009a028405e404d82ce0132043c00100520032037cd990bde367a036ce5b0be63952026cea30be63a3a000c0090062074c0268003000211243b080f50ec60cec20981b1007a0622000c33b02ee08440048031009a01b404b8087000200a40e98073004602ac75b82050006042403783e31d7604b4207821b023e) (ReplayFast.packedGroup 6 0x7c007807100aa006c024804100323b8c1d78527138e00ec22e819509ba00fa00fc049008200c4005802d0eee3e1402983bd13fd006e0188041009200dc050800f00e201347a980331e82002c1088417003600340108055003203e40ef807b1082117401280710c7a002c00c806304f6148c12083330686038419081cb039e00f404d816b04060ac419a82d502ae007a01bc0550062002c20b80410c7a006407c803680ab002c024835b0081006e02480310036028408c800e8037002c02a80490082006c03a863d0016010400c8031082e03e406a405580ea010431e800b00320efc0c280dd0ef6012402080310016008408c80a11a390126018841701f2015415882ab059a0124020809d00150156020800b00920934026405380823d74005404989be0104005801902120852020c21100460ebc108802309f6137c02080311b1201247d48061012e0efc737404989be08440208031082e0324006802309f639fc293827b00c6170c2fc862708ba017431c81a0808300c410884170046148c190827b00c613ec02085f901f2069a020c041001608441df802300e2271c0848031082e03240068fa9009239cc69c80591ce90126108802309f600c400480570282363c74583f704e1010610880bc807709ec0388333004a259c01e4031812a00c201bc3bf01b900c6005821103ce07d401b803b001600641df80311dbd00de005835b006d00ee084800b006e0d6c1df8eda806f137c04a800b042239e400c8eeb02123b9c018c6390003014c3bb8000805b11843e487d5102a3c34024401f805a050a005c177077e137c0058e99012a042400b80b71b2e00d421e80f91d4e18dc00f84bb00b612da00fc09500be00d2005c03100f2002c01b8095006a1184051400b8062002c00b803b003e18dc2cf8e9e806300dc018803b003e002c00b8095029a0fec03f8066801700ec00f863d104200ec01b8031003e137c04a80351f52171474f840f07f6010472b821b029a01cc12080630016118402a808b14aa10dc052801080e70fec0e583ad0ede3d4c403804d0cc617b2020c01f00763ea474f80c1012a00d404682530022018c31d8040807f00fc1ed403b812a00d40b680ca806f025401a803b019600ec005801f012a00d4057801700e600440558e9f05ae00dc19582cb049608e2039c03b0016025401a801f015e005c31c80b90a4e388c03a80c280cf03e474f403b80e2007c04a81611a8e032409a8162803f019c01d801f00e6002a033c01f0016019c039c0b30c7201ca033c01f001601c44e38063012a00d4033843d00ed02ce27d801080f3044c005407784ae343200fc09501bd004600880f9003e01ce0848016803f137c75483bf1d42004401a825f012e038c6cf4011802206f475040118422398405f80111b3e01dc084804704c200ec0268d4f1ea61dec00f815100f201cc0688e9680ef02fc03b8539017603aa008c0bf01fa3a840818d4f002202cc0848261007502fe26f8ea8811b02fc04640e589be0db2071c3cf082e0ebc0058ea901bf00d406dc46101090366232804c8027004c72c81bd1d3203640848017075e040c1f18d491d4e0f7c02640d991ca14dc754863b01c63a9a06bc4df1cb1034e26f83ab1b3a0fd41da84bb02e6005c31b807f0076080c1b040cd87da005a02fc43d00bd032e00584d31f2212d426e852100d902a6350863b00c2039c1158ec480d300d40288ec0807f3cc4024403d8c5209dc313402f80d240ac01782ab026205ea017c02f022e004401e8ffa805f0afc15d819900d200bc2648247039200fc1348d070a6a062a02dc52100b500fe0cc8069002202a414f83a0807b04cc25a4017802e00fc0888e5c802f137c75280cb1d3a00fc72e83f50b8600f4749800903d2040438b80170eda2a0405982c305560c34130831506d2010c10982f104c618d431240cb807e04bc72e403f807e137c752403f838600f474983bf1d3a0fd40f4872d0eee032c01a8039010a366c230800b1e4235342da803f032e17ac408801106a9032e1df8e9d00120fd40808537018f011c13040c5875e002a05dc3f70201000600080da80a3000402840b98002033202cc00100b102d60008226815f0004078408580020212055c001042d028e000838481430004051409f800212ca04ec00102f10266000900c812f0004181402180020082049c0011e71023e000827e8117000405c4087800219a2041c0011e0d01fe000856a80fb0004788406f80021a02036c0010f8d01ae0008f2e80cf000436c405f8002200202ec0011e8d016e0008f3a80ab000406b40538002300a027c0011009013600087fe80970004785404980021092022c0010d81010e000822e807b00040218d9b077e3a7401e8035008e0c0c1b382608087137c752803d006a01ac09a8eb3008e0ebc130804184b2002a01ec4e3037a3a7426f8ea5008e09840044035877e3a6c26f8ea302123aac01a80088077000409b40358c6e03e475640338002170200ac001187d003e1df800f02ee002a007c001000a137c1088023001e081c08783d0801f00541088023040e00d400781bf0002005403c8033000a37ec1088023056a053c601403384220d6c01140158002014426f80331bdd003e0008211004600540078639058900d610880230f760df4369403380020844011805106b6)) (q (ReplayFast.packedGroup 5 0x2c000800500a2004400a8d948007004c00080510006001c0bb8035014216dc00740078026002400080510006002c003800f1e42005c01a8d470716033c00640178026001c013800e800f000402880030142001a009c009000201440018005037a004c00b900702ee11740088e9f0206022c6a34017837a000402881771b2900560ba821100190026004800280270004028800502ee00440ba82110101001e0bb8034800305dc009800307ea000418780068003004c000800b000600140088e950c760022009c3bf001600040bb8e8c800f027c0008005001609b401580c680030efc00380030012001c10881e70016000400640078422000c002800b0212001c0fd835b014e39b2003c005001604241e9826c80070054157830d05560ac400380510422137c0058e650026079c0018005040e0364140830f01510056003805109be002c0f38003002a18ec0d44015800e084426f800b00a23994166809c8027004c002800b06be0b1c2d884d50111004e003821109be002c0288e65000a0a04000400782ee011c26f80051d523a9c31d800b1d1e084406b81751b2e004c26f800b1d1e0014754863b02ea365c0198f41009e210c405804b00d2042400b8029010600bc1208e250162149c0328437008a170c42d4005877e08440058177002a003400a800502ee006400584df00a2001c05a8e648033001400a802302ee1a8426f8e59016a008200ac091003205dc1f68017002a001400584df003618dc7538e9500720d3401a401b803205dc00a8005012e074c01a4015803200140bb80cd0032002c74680911d3e18dc049820301ca0532002c01b003205dc00a8d950ca60074002803509be3a6405080f902123a7c31b8016803b0ebc6ca401b802a05dc005800c802b005400d802300160ebc0288d84803700540118177075e360a00ac177003202441f68017003612e464284b50a4200d425d8015003a367400f8084803b18dc0374015803200d4035843b08721a8426f8c9f19463a9c6cb8637075e005402e8099000a20bc23181db0d220ff45df401b82ee006427684e902b216b400d80350a6e049a00dc177003213a40ac809107da005c26f801b1b2e367404388bb01a5006e1d784dd003205dc00b818d09be001400d84b70a4201b475386371e06013404783df059a048c6a4401b88aa006c2e1801d0c62182a00ec25d0039006e002801902ee006c318845502ee005c26f801d04ba041410580ad023a0ab4186849f0c4a098c03e80430c6e1c5c0f48ea6804300d40b48010803f1184062401b8016137c06d8e8e801b395c0288e62801704241df80310016084420b80c9001a) (ReplayFast.packedGroup 0 0x212011c002800100a2000c0bb82608007000c00483bf02ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28529 : (runProg 6 (evenMask 217) (s28529,get4 s28529 0) p28529).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h52 h74 h75 h89 h105 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s28529 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3767,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z988 u81 81),Z5291,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1840,Z6054,Z1840,Z1840⟩,⟨(R u118 Z2778 118),Z7143,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z262,Z4768,Z262,Z262⟩,⟨Z1201,Z5405,Z1201,Z1201⟩,⟨(R u119 Z2020 119),Z6364,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z3035,Z7543,Z3035,Z3035⟩⟩,⟨⟨Z391,Z4923,Z391,Z391⟩,⟨(R u96 Z1451 96),Z5571,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2249 48),Z6628,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z658,Z5041,Z658,Z658⟩,⟨(R u32 Z1634 32),Z5788,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2432 112),Z6944,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3831,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1041 u116 116),Z5328,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6114,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u119 Z2833 119),Z7411,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z289,Z4796,Z289,Z289⟩,⟨(R u96 Z1244 96),Z5430,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2064 112),Z6414,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3105,Z7596,Z3105,Z3105⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4942,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u89 Z1503 89),Z5631,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2295,Z6740,Z2295,Z2295⟩,Z3339⟩,⟨⟨(R u74 Z715 74),Z5079,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1654 96),Z5857,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2471 48),Z6972,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3568⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3869,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1095,Z5354,Z1095,Z1095⟩,⟨(R Z1950 u54 54),Z6158,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2959,Z7452,Z2959,Z2959⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4854,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 Z1340 89),Z5480,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R (R Z2159 u10 10) u41 41),Z6458,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨Z3130,Z7652,Z3130,Z3130⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4968,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1546 96),Z5716,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2350 48),Z6804,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3388⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5183,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1755,Z5958,Z1755,Z1755⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z7036,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3644⟩⟩,⟨⟨⟨Z191,Z4736,Z191,Z191⟩,⟨Z1142,Z5380,Z1142,Z1142⟩,⟨Z1990,Z6318,Z1990,Z1990⟩,⟨Z2999,Z7500,Z2999,Z2999⟩⟩,⟨⟨Z349,Z4897,Z349,Z349⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5536,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨(R (R Z2211 u11 11) u41 41),Z6539,(R (R Z2211 u11 11) u41 41),(R (R Z2211 u11 11) u41 41)⟩,⟨(R Z3184 u54 54),Z7766,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z621,Z5004,Z621,Z621⟩,⟨(R u32 Z1579 32),Z5752,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2389 112),Z6848,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3454⟩,⟨⟨(R Z932 u81 81),Z5242,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1799,Z5997,Z1799,Z1799⟩,⟨(R u52 Z2646 52),Z7097,(R u52 Z2646 52),(R u52 Z2646 52)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3774,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u52 Z996 52),Z5304,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1859,Z6063,Z1859,Z1859⟩,⟨(R u118 (R Z2782 u117 117) 118),Z7151,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z4774,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1210 32),Z5411,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2030,Z6372,Z2030,Z2030⟩,⟨(R Z3048 u121 121),Z7565,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z403,Z4928,Z403,Z403⟩,⟨(R u96 Z1458 96),Z5600,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2260 48),Z6716,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z665 u73 73),Z5056,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1639 32),Z5813,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2436 112),Z6950,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5333,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1901,Z6118,Z1901,Z1901⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7420,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z295,Z4805,Z295,Z295⟩,⟨(R u89 Z1281 89),Z5436,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2071 112),Z6418,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3109,Z7604,Z3109,Z3109⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4946,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u89 Z1509 89),Z5647,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u105 Z2326 105),Z6779,(R u105 Z2326 105),(R u105 Z2326 105)⟩,Z3353⟩,⟨⟨(R Z749 u11 11),Z5093,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1658 96),Z5865,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2475 112),Z6992,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3616⟩⟩,⟨⟨⟨Z177,Z3875,Z177,Z177⟩,⟨(R Z1119 u54 54),Z5362,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u118 Z1956 118),Z6166,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R Z2968 u50 50),Z7460,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z330,Z4859,Z330,Z330⟩,⟨(R u74 Z1347 74),Z5489,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u105 (R u74 Z2166 74) 105),Z6464,(R u105 (R u74 Z2166 74) 105),(R u105 (R u74 Z2166 74) 105)⟩,⟨Z3147,Z7664,Z3147,Z3147⟩⟩,⟨⟨(R (R Z586 u10 10) u11 11),Z4972,(R (R Z586 u10 10) u11 11),(R (R Z586 u10 10) u11 11)⟩,⟨(R u96 Z1556 96),Z5728,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2361 48),Z6809,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3399⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5189,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1761 u97 97),Z5974,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7073,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4741,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1165,Z5384,Z1165,Z1165⟩,⟨(R Z2002 u55 55),Z6342,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z3006,Z7509,Z3006,Z3006⟩⟩,⟨⟨Z353,Z4905,Z353,Z353⟩,⟨(R u32 Z1419 32),Z5540,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u105 (R u75 Z2219 75) 105),Z6564,(R u105 (R u75 Z2219 75) 105),(R u105 (R u75 Z2219 75) 105)⟩,⟨(R u118 Z3204 118),Z7774,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z628,Z5011,Z628,Z628⟩,⟨(R u96 Z1599 96),Z5764,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2404 48),Z6882,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3465⟩,⟨⟨Z941,Z5263,Z941,Z941⟩,⟨(R Z1812 u97 97),Z6018,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u52 (R (R Z2650 u50 50) u51 51) 52),Z7105,(R u52 (R (R Z2650 u50 50) u51 51) 52),(R u52 (R (R Z2650 u50 50) u51 51) 52)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3799,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1010,Z5312,Z1010,Z1010⟩,⟨(R Z1868 u116 116),Z6070,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u119 Z2818 119),Z7398,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z277,Z4779,Z277,Z277⟩,⟨(R u32 Z1218 32),Z5416,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2041 48),Z6400,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u52 Z3054 52),Z7570,(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨(R u74 Z497 74),Z4933,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1480,Z5610,Z1480,Z1480⟩,⟨(R u112 Z2274 112),Z6722,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3320⟩,⟨⟨Z671,Z5063,Z671,Z671⟩,⟨(R u96 Z1646 96),Z5830,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2460 48),Z6958,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3525⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨Z1070,Z5337,Z1070,Z1070⟩,⟨(R (R Z1920 u97 97) u117 117),Z6124,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u119 (R u118 Z2869 118) 119),Z7425,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨Z299,Z4820,Z299,Z299⟩,⟨Z1307,Z5457,Z1307,Z1307⟩,⟨(R u105 Z2110 105),Z6442,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z3114,Z7630,Z3114,Z3114⟩⟩,⟨⟨(R u75 Z546 75),Z4955,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u32 Z1520 32),Z5671,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u105 Z2332 105),Z6784,(R u105 Z2332 105),(R u105 Z2332 105)⟩,Z3373⟩,⟨⟨Z777,Z5108,Z777,Z777⟩,⟨(R (R Z1734 u2 2) u33 33),Z5869,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2480 112),Z7000,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3620⟩⟩,⟨⟨⟨Z183,Z3880,Z183,Z183⟩,⟨Z1127,Z5370,Z1127,Z1127⟩,⟨(R u118 Z1960 118),Z6298,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2987,Z7487,Z2987,Z2987⟩⟩,⟨⟨Z340,Z4864,Z340,Z340⟩,⟨Z1378,Z5508,Z1378,Z1378⟩,⟨(R u105 Z2170 105),Z6488,(R u105 Z2170 105),(R u105 Z2170 105)⟩,⟨(R Z3155 u117 117),Z7686,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4983,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1560 96),Z5744,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2375 112),Z6819,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3436⟩,⟨⟨Z920,Z5203,Z920,Z920⟩,⟨Z1770,Z5980,Z1770,Z1770⟩,⟨(R u113 Z2558 113),Z7083,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4746,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u119 Z1184 119),Z5391,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u119 Z2009 119),Z6350,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z3015,Z7523,Z3015,Z3015⟩⟩,⟨⟨Z372,Z4911,Z372,Z372⟩,⟨(R u32 Z1426 32),Z5544,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u105 (R u75 Z2230 75) 105),Z6572,(R u105 (R u75 Z2230 75) 105),(R u105 (R u75 Z2230 75) 105)⟩,⟨Z3234,Z7796,Z3234,Z3234⟩⟩,⟨⟨(R u9 Z637 9),Z5020,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1603 96),Z5775,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2408 48),Z6892,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3491⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5269,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1817 u97 97),Z6026,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u49 Z2699 49),Z7110,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3827,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1037 u116 116),Z5319,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1873,Z6100,Z1873,Z1873⟩,⟨(R u119 Z2822 119),Z7403,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z284,Z4789,Z284,Z284⟩,⟨(R u96 Z1232 96),Z5421,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2048 48),Z6409,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3100 u116 116),Z7588,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u74 Z502 74),Z4937,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u89 Z1497 89),Z5620,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2281 112),Z6735,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3331⟩,⟨⟨(R u74 Z702 74),Z5071,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1650 96),Z5836,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2464 48),Z6963,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3533⟩⟩,⟨⟨⟨Z161,Z3859,Z161,Z161⟩,⟨(R (R Z1090 u81 81) u117 117),Z5344,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1925,Z6136,Z1925,Z1925⟩,⟨(R u49 Z2898 49),Z7444,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z310,Z4839,Z310,Z310⟩,⟨(R Z1333 u10 10),Z5472,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z6453,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,⟨Z3119,Z7644,Z3119,Z3119⟩⟩,⟨⟨(R u75 Z557 75),Z4959,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1531 32),Z5706,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u105 Z2339 105),Z6796,(R u105 Z2339 105),(R u105 Z2339 105)⟩,Z3382⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5146,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1749,Z5879,Z1749,Z1749⟩,⟨(R u112 Z2484 112),Z7008,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3637⟩⟩,⟨⟨⟨Z187,Z3885,Z187,Z187⟩,⟨Z1133,Z5376,Z1133,Z1133⟩,⟨(R u118 Z1970 118),Z6304,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R Z2994 u121 121),Z7492,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z345,Z4878,Z345,Z345⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5514,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u74 Z2180 74),Z6534,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3165,Z7740,Z3165,Z3165⟩⟩,⟨⟨(R u75 Z600 75),Z4993,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1575 32),Z5748,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2385 112),Z6827,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3446⟩,⟨⟨Z927,Z5213,Z927,Z927⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5990,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2615 113),Z7092,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4754,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u119 Z1189 119),Z5397,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z2016,Z6356,Z2016,Z2016⟩,⟨(R Z3023 u51 51),Z7531,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z379,Z4916,Z379,Z379⟩,⟨(R u96 Z1440 96),Z5552,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2242,Z6600,Z2242,Z2242⟩,(R u119 Z3251 119)⟩,⟨⟨Z648,Z5029,Z648,Z648⟩,⟨(R u96 Z1607 96),Z5784,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2428 112),Z6933,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3498⟩,⟨⟨Z980,Z5277,Z980,Z980⟩,⟨(R u52 Z1826 52),Z6046,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u118 Z2773 118),Z7135,(R u118 Z2773 118),(R u118 Z2773 118)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3769,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z989,Z5293,Z989,Z989⟩,⟨Z1846,Z6056,Z1846,Z1846⟩,⟨(R u118 Z2779 118),Z7144,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z263,Z4769,Z263,Z263⟩,⟨(R u32 Z1203 32),Z5407,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u119 Z2022 119),Z6366,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z3044,Z7544,Z3044,Z3044⟩⟩,⟨⟨Z392,Z4924,Z392,Z392⟩,⟨(R u96 Z1452 96),Z5581,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2253 48),Z6704,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z659,Z5046,Z659,Z659⟩,⟨(R u32 Z1636 32),Z5791,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2433 112),Z6946,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3832,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1042,Z5330,Z1042,Z1042⟩,⟨(R (R Z1896 u5 5) u33 33),Z6115,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z7413,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z292,Z4799,Z292,Z292⟩,⟨(R u96 Z1245 96),Z5433,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2065 112),Z6415,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3106,Z7597,Z3106,Z3106⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4943,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u89 Z1504 89),Z5633,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2303,Z6745,Z2303,Z2303⟩,Z3341⟩,⟨⟨Z721,Z5080,Z721,Z721⟩,⟨(R u96 Z1655 96),Z5859,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2472 112),Z6973,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3613⟩⟩,⟨⟨⟨Z172,Z3870,Z172,Z172⟩,⟨Z1101,Z5356,Z1101,Z1101⟩,⟨Z1951,Z6160,Z1951,Z1951⟩,⟨Z2962,Z7453,Z2962,Z2962⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4856,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5481,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R Z2162 u10 10),Z6460,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3131,Z7657,Z3131,Z3131⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4969,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1547 96),Z5720,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2352 48),Z6805,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3394⟩,⟨⟨Z883,Z5184,Z883,Z883⟩,⟨Z1756,Z5960,Z1756,Z1756⟩,⟨(R u113 Z2506 113),Z7068,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3645⟩⟩,⟨⟨⟨Z192,Z4737,Z192,Z192⟩,⟨Z1148,Z5381,Z1148,Z1148⟩,⟨Z1992,Z6320,Z1992,Z1992⟩,⟨Z3002,Z7502,Z3002,Z3002⟩⟩,⟨⟨Z350,Z4900,Z350,Z350⟩,⟨(R u75 Z1406 75),Z5537,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R (R Z2212 u11 11) u41 41),Z6540,(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨(R u118 Z3189 118),Z7767,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z622,Z5007,Z622,Z622⟩,⟨(R u32 Z1580 32),Z5754,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2390 112),Z6855,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3456⟩,⟨⟨(R Z933 u81 81),Z5253,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1808,Z5998,Z1808,Z1808⟩,⟨(R u52 Z2647 52),Z7098,(R u52 Z2647 52),(R u52 Z2647 52)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3793,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u52 Z998 52),Z5305,(R u52 Z998 52),(R u52 Z998 52)⟩,⟨(R Z1865 u116 116),Z6064,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z7170,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z4775,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1212 32),Z5413,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2032 48),Z6392,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3049 u121 121),Z7566,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z404,Z4929,Z404,Z404⟩,⟨Z1463,Z5601,Z1463,Z1463⟩,⟨(R u48 Z2261 48),Z6717,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z666 u73 73),Z5058,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1640 32),Z5815,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2437 112),Z6951,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3519⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3848,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R (R Z1065 u5 5) u17 17),Z5334,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1906,Z6120,Z1906,Z1906⟩,⟨(R u119 (R Z2839 u117 117) 119),Z7421,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z296,Z4815,Z296,Z296⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5442,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2073 112),Z6420,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3111,Z7609,Z3111,Z3111⟩⟩,⟨⟨(R u75 Z543 75),Z4951,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u89 Z1510 89),Z5649,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u105 Z2327 105),Z6780,(R u105 Z2327 105),(R u105 Z2327 105)⟩,Z3357⟩,⟨⟨(R u75 Z761 75),Z5104,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1712,Z5866,Z1712,Z1712⟩,⟨(R u112 Z2476 112),Z6993,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3617⟩⟩,⟨⟨⟨Z178,Z3876,Z178,Z178⟩,⟨(R Z1121 u54 54),Z5363,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1957,Z6168,Z1957,Z1957⟩,⟨(R Z2970 u50 50),Z7465,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z331,Z4860,Z331,Z331⟩,⟨(R u74 Z1353 74),Z5493,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u105 Z2167 105),Z6481,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7665,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4978,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1557 96),Z5729,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2362 48),Z6810,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3432⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5192,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1762 u97 97),Z5976,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7079,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4742,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1173 u55 55),Z5385,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2004,Z6344,Z2004,Z2004⟩,⟨Z3009,Z7510,Z3009,Z3009⟩⟩,⟨⟨Z354,Z4906,Z354,Z354⟩,⟨(R u32 Z1420 32),Z5541,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u75 Z2224 75),Z6568,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3207,Z7775,Z3207,Z3207⟩⟩,⟨⟨(R u9 Z630 9),Z5012,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1600 96),Z5765,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2405 48),Z6883,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3467⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5265,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R Z1813 u97 97),Z6020,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u52 (R (R Z2651 u50 50) u51 51) 52),Z7106,(R u52 (R (R Z2651 u50 50) u51 51) 52),(R u52 (R (R Z2651 u50 50) u51 51) 52)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3800,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1018,Z5313,Z1018,Z1018⟩,⟨(R Z1869 u116 116),Z6092,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u119 Z2819 119),Z7399,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z281,Z4782,Z281,Z281⟩,⟨(R u32 Z1219 32),Z5417,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2044 48),Z6401,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u52 Z3060 52),Z7575,(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩,⟨⟨(R u74 Z498 74),Z4934,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1481,Z5616,Z1481,Z1481⟩,⟨(R u112 Z2275 112),Z6723,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3322⟩,⟨⟨(R Z694 u10 10),Z5065,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1647 96),Z5831,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2461 48),Z6959,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3527⟩⟩,⟨⟨⟨Z158,Z3855,Z158,Z158⟩,⟨Z1071,Z5339,Z1071,Z1071⟩,⟨(R (R Z1922 u97 97) u117 117),Z6130,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u119 (R u118 Z2870 118) 119),Z7431,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z300,Z4824,Z300,Z300⟩,⟨Z1322,Z5464,Z1322,Z1322⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z6444,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨Z3115,Z7631,Z3115,Z3115⟩⟩,⟨⟨(R u75 Z547 75),Z4956,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u32 Z1521 32),Z5692,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u105 Z2333 105),Z6785,(R u105 Z2333 105),(R u105 Z2333 105)⟩,Z3375⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5139,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5870,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2481 112),Z7001,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3632⟩⟩,⟨⟨⟨Z184,Z3881,Z184,Z184⟩,⟨(R u118 Z1128 118),Z5373,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u118 Z1962 118),Z6300,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2988,Z7488,Z2988,Z2988⟩⟩,⟨⟨Z341,Z4865,Z341,Z341⟩,⟨(R u89 Z1388 89),Z5511,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u105 (R u74 Z2171 74) 105),Z6489,(R u105 (R u74 Z2171 74) 105),(R u105 (R u74 Z2171 74) 105)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7687,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4984,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1561 96),Z5745,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2376 112),Z6820,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3437⟩,⟨⟨Z923,Z5205,Z923,Z923⟩,⟨(R (R Z1786 u33 33) u51 51),Z5981,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z7085,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4749,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1186,Z5393,Z1186,Z1186⟩,⟨(R u119 Z2013 119),Z6352,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z3018,Z7528,Z3018,Z3018⟩⟩,⟨⟨Z374,Z4912,Z374,Z374⟩,⟨(R u32 Z1430 32),Z5547,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 (R u75 Z2231 75) 105),Z6592,(R u105 (R u75 Z2231 75) 105),(R u105 (R u75 Z2231 75) 105)⟩,⟨(R Z3235 u55 55),Z7816,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z642 u5 5),Z5021,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u96 Z1604 96),Z5776,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2409 48),Z6898,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3493⟩,⟨⟨Z967,Z5271,Z967,Z967⟩,⟨Z1818,Z6030,Z1818,Z1818⟩,⟨(R u49 Z2700 49),Z7115,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3828,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1038 u116 116),Z5320,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1874,Z6110,Z1874,Z1874⟩,⟨(R u119 Z2823 119),Z7408,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z285,Z4790,Z285,Z285⟩,⟨(R u96 Z1235 96),Z5422,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2050 48),Z6410,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3101,Z7589,Z3101,Z3101⟩⟩,⟨⟨(R u74 Z503 74),Z4938,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u89 Z1498 89),Z5624,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2285 112),Z6736,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3333⟩,⟨⟨(R u74 Z703 74),Z5072,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1651 96),Z5837,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2465 48),Z6968,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3536⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3861,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z1091 u81 81) u117 117),Z5345,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1929,Z6137,Z1929,Z1929⟩,⟨(R u49 Z2904 49),Z7445,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z320,Z4848,Z320,Z320⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5473,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2136,Z6454,Z2136,Z2136⟩,⟨Z3120,Z7649,Z3120,Z3120⟩⟩,⟨⟨(R u75 Z558 75),Z4965,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u32 Z1532 32),Z5713,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u105 Z2340 105),Z6797,(R u105 Z2340 105),(R u105 Z2340 105)⟩,Z3384⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5147,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1750,Z5895,Z1750,Z1750⟩,⟨(R u112 Z2485 112),Z7015,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3639⟩⟩,⟨⟨⟨Z188,Z3886,Z188,Z188⟩,⟨(R u118 Z1134 118),Z5377,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1972,Z6310,Z1972,Z1972⟩,⟨(R Z2995 u121 121),Z7493,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z346,Z4880,Z346,Z346⟩,⟨(R u89 Z1399 89),Z5520,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u74 Z2182 74),Z6535,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3168,Z7745,Z3168,Z3168⟩⟩,⟨⟨(R u74 Z605 74),Z4994,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1576 32),Z5749,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2386 112),Z6828,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3447⟩,⟨⟨Z929,Z5217,Z929,Z929⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5992,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2616 113),Z7093,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3677⟩⟩,⟨⟨⟨Z244,Z4757,Z244,Z244⟩,⟨(R u119 Z1190 119),Z5398,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u119 Z2017 119),Z6361,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R Z3025 u51 51),Z7536,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z380,Z4917,Z380,Z380⟩,⟨(R u96 Z1444 96),Z5559,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2243 48),Z6620,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u119 Z3254 119)⟩,⟨⟨Z652,Z5030,Z652,Z652⟩,⟨(R u96 Z1608 96),Z5785,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2429 112),Z6936,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3500⟩,⟨⟨(R Z983 u81 81),Z5280,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u52 Z1828 52),Z6048,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u118 Z2774 118),Z7136,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3771,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z992,Z5298,Z992,Z992⟩,⟨Z1848,Z6061,Z1848,Z1848⟩,⟨(R u118 Z2780 118),Z7149,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z267,Z4771,Z267,Z267⟩,⟨(R u32 Z1206 32),Z5409,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u119 Z2023 119),Z6368,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z3046 u121 121),Z7545,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z395,Z4926,Z395,Z395⟩,⟨(R u96 Z1456 96),Z5586,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2255 48),Z6708,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z660,Z5049,Z660,Z660⟩,⟨(R u32 Z1637 32),Z5809,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2434 112),Z6947,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3510⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3842,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1044,Z5331,Z1044,Z1044⟩,⟨(R (R Z1897 u5 5) u33 33),Z6116,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z7414,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z293,Z4803,Z293,Z293⟩,⟨(R u96 Z1247 96),Z5434,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2067 112),Z6416,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3107,Z7602,Z3107,Z3107⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4944,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u89 Z1505 89),Z5637,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2309,Z6746,Z2309,Z2309⟩,Z3351⟩,⟨⟨(R Z747 u11 11),Z5083,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1656 96),Z5862,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2473 112),Z6974,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3614⟩⟩,⟨⟨⟨Z173,Z3873,Z173,Z173⟩,⟨Z1107,Z5359,Z1107,Z1107⟩,⟨(R u118 Z1953 118),Z6162,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2965,Z7458,Z2965,Z2965⟩⟩,⟨⟨Z328,Z4857,Z328,Z328⟩,⟨(R u89 Z1342 89),Z5483,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u105 Z2164 105),Z6461,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3135,Z7658,Z3135,Z3135⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4970,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1548 96),Z5724,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2359 48),Z6806,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3395⟩,⟨⟨Z894,Z5185,Z894,Z894⟩,⟨(R Z1759 u97 97),Z5970,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),Z7069,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121)⟩,Z3647⟩⟩,⟨⟨⟨Z193,Z4738,Z193,Z193⟩,⟨Z1159,Z5382,Z1159,Z1159⟩,⟨(R Z1998 u55 55),Z6338,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z3003,Z7503,Z3003,Z3003⟩⟩,⟨⟨Z351,Z4903,Z351,Z351⟩,⟨Z1413,Z5538,Z1413,Z1413⟩,⟨(R u105 Z2217 105),Z6560,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨(R u118 Z3201 118),Z7768,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R u9 Z624 9),Z5008,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1581 32),Z5758,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2401,Z6862,Z2401,Z2401⟩,Z3460⟩,⟨⟨(R Z934 u81 81),Z5260,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1809,Z5999,Z1809,Z1809⟩,⟨(R u52 Z2648 52),Z7099,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3794,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u52 Z999 52),Z5306,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1866,Z6066,Z1866,Z1866⟩,⟨(R u118 (R Z2784 u117 117) 118),Z7171,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z275,Z4776,Z275,Z275⟩,⟨(R u32 Z1215 32),Z5414,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2035 48),Z6396,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3051 u121 121),Z7568,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z405,Z4930,Z405,Z405⟩,⟨Z1466,Z5608,Z1466,Z1466⟩,⟨(R u112 Z2269 112),Z6718,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z667 u73 73),Z5060,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1642 32),Z5816,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2456 48),Z6956,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3521⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3850,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R (R Z1067 u5 5) u17 17),Z5335,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1912,Z6121,Z1912,Z1912⟩,⟨Z2840,Z7422,Z2840,Z2840⟩⟩,⟨⟨Z297,Z4816,Z297,Z297⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5455,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2074 112),Z6438,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3112,Z7610,Z3112,Z3112⟩⟩,⟨⟨(R u75 Z544 75),Z4952,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u89 Z1511 89),Z5668,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u105 Z2328 105),Z6781,(R u105 Z2328 105),(R u105 Z2328 105)⟩,Z3359⟩,⟨⟨(R u75 Z767 75),Z5106,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1723,Z5867,Z1723,Z1723⟩,⟨(R u112 Z2478 112),Z6998,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3618⟩⟩,⟨⟨⟨Z179,Z3878,Z179,Z179⟩,⟨Z1124,Z5368,Z1124,Z1124⟩,⟨(R u118 Z1958 118),Z6293,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2984,Z7466,Z2984,Z2984⟩⟩,⟨⟨Z333,Z4861,Z333,Z333⟩,⟨Z1360,Z5498,Z1360,Z1360⟩,⟨(R u105 Z2168 105),Z6484,(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7666,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R Z590 u11 11),Z4981,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1558 96),Z5731,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2363 48),Z6815,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3433⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5193,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1763 u97 97),Z5977,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2556 113),Z7080,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4743,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1177,Z5387,Z1177,Z1177⟩,⟨(R u119 Z2006 119),Z6346,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z3011,Z7511,Z3011,Z3011⟩⟩,⟨⟨Z357,Z4907,Z357,Z357⟩,⟨(R u32 Z1424 32),Z5542,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u105 (R u75 Z2228 75) 105),Z6569,(R u105 (R u75 Z2228 75) 105),(R u105 (R u75 Z2228 75) 105)⟩,⟨Z3211,Z7794,Z3211,Z3211⟩⟩,⟨⟨(R u9 Z631 9),Z5013,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1601 96),Z5767,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2406 48),Z6887,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3488⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5266,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1814 u97 97),Z6022,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u52 (R (R Z2652 u50 50) u51 51) 52),Z7108,(R u52 (R (R Z2652 u50 50) u51 51) 52),(R u52 (R (R Z2652 u50 50) u51 51) 52)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1027,Z5317,Z1027,Z1027⟩,⟨(R Z1870 u116 116),Z6096,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u119 Z2820 119),Z7401,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z282,Z4784,Z282,Z282⟩,⟨(R u32 Z1221 32),Z5418,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2045 48),Z6402,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3075,Z7576,Z3075,Z3075⟩⟩,⟨⟨(R u74 Z499 74),Z4935,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1482,Z5617,Z1482,Z1482⟩,⟨(R u112 Z2279 112),Z6730,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3326⟩,⟨⟨Z695,Z5068,Z695,Z695⟩,⟨(R u96 Z1648 96),Z5832,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2462 48),Z6961,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3528⟩⟩,⟨⟨⟨Z159,Z3856,Z159,Z159⟩,⟨Z1076,Z5342,Z1076,Z1076⟩,⟨(R (R Z1923 u97 97) u117 117),Z6132,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u119 Z2876 119),Z7432,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z308,Z4825,Z308,Z308⟩,⟨Z1325,Z5465,Z1325,Z1325⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z6446,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,⟨Z3117,Z7632,Z3117,Z3117⟩⟩,⟨⟨(R u75 Z548 75),Z4957,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1522 32),Z5702,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u105 Z2334 105),Z6793,(R u105 Z2334 105),(R u105 Z2334 105)⟩,Z3378⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5140,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5871,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2482 112),Z7006,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3633⟩⟩,⟨⟨⟨Z185,Z3883,Z185,Z185⟩,⟨(R u118 Z1130 118),Z5374,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u118 Z1966 118),Z6301,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2991,Z7489,Z2991,Z2991⟩⟩,⟨⟨Z342,Z4867,Z342,Z342⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5512,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u105 (R u74 Z2172 74) 105),Z6492,(R u105 (R u74 Z2172 74) 105),(R u105 (R u74 Z2172 74) 105)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7733,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4990,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u32 Z1573 32),Z5746,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2377 112),Z6821,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3439⟩,⟨⟨Z924,Z5208,Z924,Z924⟩,⟨(R (R Z1787 u3 3) u33 33),Z5982,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u119 (R u113 Z2613 113) 119),Z7086,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4751,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u119 Z1187 119),Z5394,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z2014,Z6353,Z2014,Z2014⟩,⟨(R Z3020 u51 51),Z7529,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z377,Z4913,Z377,Z377⟩,⟨(R u32 Z1431 32),Z5548,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2233 75),Z6596,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R Z3236 u55 55),Z7817,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z646,Z5023,Z646,Z646⟩,⟨(R u96 Z1605 96),Z5780,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2410 48),Z6900,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3495⟩,⟨⟨Z968,Z5272,Z968,Z968⟩,⟨(R u52 Z1821 52),Z6042,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u118 Z2771 118),Z7117,(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3829,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1039 u116 116),Z5321,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1885,Z6112,Z1885,Z1885⟩,⟨(R u119 Z2830 119),Z7409,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z287,Z4791,Z287,Z287⟩,⟨(R u96 Z1238 96),Z5423,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2058 112),Z6412,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3103 u116 116),Z7594,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u74 Z504 74),Z4939,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u89 Z1499 89),Z5625,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2286 112),Z6738,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3335⟩,⟨⟨Z705,Z5073,Z705,Z705⟩,⟨(R u96 Z1652 96),Z5842,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2466 48),Z6969,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3866,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R Z1093 u81 81) u117 117),Z5346,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1931,Z6138,Z1931,Z1931⟩,⟨Z2946,Z7450,Z2946,Z2946⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4851,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u89 Z1337 89),Z5474,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2150,Z6456,Z2150,Z2150⟩,⟨Z3121,Z7650,Z3121,Z3121⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4966,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u32 Z1533 32),Z5714,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2345,Z6798,Z2345,Z2345⟩,Z3385⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5160,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1751,Z5954,Z1751,Z1751⟩,⟨(R u112 Z2487 112),Z7034,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3641⟩⟩,⟨⟨⟨Z189,Z4733,Z189,Z189⟩,⟨(R u118 Z1137 118),Z5378,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1977,Z6314,Z1977,Z1977⟩,⟨(R Z2996 u121 121),Z7498,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z347,Z4882,Z347,Z347⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5534,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2189,Z6536,Z2189,Z2189⟩,⟨Z3181,Z7746,Z3181,Z3181⟩⟩,⟨⟨Z618,Z4995,Z618,Z618⟩,⟨(R u32 Z1577 32),Z5750,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2387 112),Z6840,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3451⟩,⟨⟨(R Z930 u81 81),Z5225,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1796,Z5994,Z1796,Z1796⟩,⟨(R u113 Z2617 113),Z7094,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3684⟩⟩,⟨⟨⟨Z247,Z4758,Z247,Z247⟩,⟨(R u119 Z1193 119),Z5402,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2018,Z6362,Z2018,Z2018⟩,⟨Z3031,Z7537,Z3031,Z3031⟩⟩,⟨⟨Z382,Z4921,Z382,Z382⟩,⟨(R u96 Z1446 96),Z5565,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2247 48),Z6624,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3260⟩,⟨⟨Z653,Z5035,Z653,Z653⟩,⟨(R u32 Z1628 32),Z5786,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2430 112),Z6937,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3501⟩,⟨⟨(R Z985 u81 81),Z5287,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u52 Z1832 52),Z6050,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u118 Z2775 118),Z7137,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3773,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R u52 Z993 52),Z5303,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1857,Z6062,Z1857,Z1857⟩,⟨(R u118 (R Z2781 u117 117) 118),Z7150,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z4773,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1209 32),Z5410,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2025,Z6370,Z2025,Z2025⟩,⟨(R Z3047 u121 121),Z7564,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z401,Z4927,Z401,Z401⟩,⟨(R u96 Z1457 96),Z5599,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2259 48),Z6712,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z664,Z5053,Z664,Z664⟩,⟨(R u32 Z1638 32),Z5810,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2435 112),Z6949,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3843,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1057,Z5332,Z1057,Z1057⟩,⟨Z1899,Z6117,Z1899,Z1899⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7415,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z294,Z4804,Z294,Z294⟩,⟨Z1250,Z5435,Z1250,Z1250⟩,⟨(R u112 Z2070 112),Z6417,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3108,Z7603,Z3108,Z3108⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4945,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨Z1508,Z5642,Z1508,Z1508⟩,⟨Z2315,Z6747,Z2315,Z2315⟩,Z3352⟩,⟨⟨Z748,Z5088,Z748,Z748⟩,⟨(R u96 Z1657 96),Z5864,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2474 112),Z6981,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3615⟩⟩,⟨⟨⟨Z174,Z3874,Z174,Z174⟩,⟨(R Z1117 u54 54),Z5360,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1954,Z6164,Z1954,Z1954⟩,⟨(R Z2967 u50 50),Z7459,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z329,Z4858,Z329,Z329⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5487,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u105 Z2165 105),Z6462,(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨Z3141,Z7659,Z3141,Z3141⟩⟩,⟨⟨Z565,Z4971,Z565,Z565⟩,⟨(R u96 Z1549 96),Z5727,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2360 48),Z6808,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3397⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5186,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R Z1760 u97 97),Z5973,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7072,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4740,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1160,Z5383,Z1160,Z1160⟩,⟨(R Z2001 u55 55),Z6340,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z3005,Z7504,Z3005,Z3005⟩⟩,⟨⟨Z352,Z4904,Z352,Z352⟩,⟨(R u32 Z1414 32),Z5539,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u105 Z2218 105),Z6561,(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨(R u118 Z3202 118),Z7773,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u9 Z625 9),Z5009,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1582 32),Z5760,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2402 48),Z6881,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3462⟩,⟨⟨Z936,Z5262,Z936,Z936⟩,⟨Z1810,Z6000,Z1810,Z1810⟩,⟨(R u52 (R (R Z2649 u50 50) u51 51) 52),Z7104,(R u52 (R (R Z2649 u50 50) u51 51) 52),(R u52 (R (R Z2649 u50 50) u51 51) 52)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3797,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u52 Z1005 52),Z5309,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R Z1867 u116 116),Z6068,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z7172,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z276,Z4777,Z276,Z276⟩,⟨(R u32 Z1216 32),Z5415,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2039 48),Z6398,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3052,Z7569,Z3052,Z3052⟩⟩,⟨⟨(R u74 Z496 74),Z4932,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1475,Z5609,Z1475,Z1475⟩,⟨(R u112 Z2273 112),Z6721,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z670 u73 73),Z5062,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1644 96),Z5822,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2457 48),Z6957,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3852,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1068 u5 5) u17 17),Z5336,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R (R Z1918 u97 97) u117 117),Z6122,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2864 u54 54) u55 55),Z7424,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z298,Z4817,Z298,Z298⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5456,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2076 112),Z6440,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3113,Z7611,Z3113,Z3113⟩⟩,⟨⟨(R u75 Z545 75),Z4953,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1516,Z5669,Z1516,Z1516⟩,⟨Z2330,Z6783,Z2330,Z2330⟩,Z3372⟩,⟨⟨Z774,Z5107,Z774,Z774⟩,⟨(R (R Z1733 u33 33) u50 50),Z5868,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2479 112),Z6999,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3619⟩⟩,⟨⟨⟨Z180,Z3879,Z180,Z180⟩,⟨(R u118 Z1125 118),Z5369,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1959,Z6294,Z1959,Z1959⟩,⟨Z2985,Z7486,Z2985,Z2985⟩⟩,⟨⟨Z336,Z4862,Z336,Z336⟩,⟨Z1369,Z5505,Z1369,Z1369⟩,⟨(R u105 (R u74 Z2169 74) 105),Z6485,(R u105 (R u74 Z2169 74) 105),(R u105 (R u74 Z2169 74) 105)⟩,⟨(R Z3154 u121 121),Z7685,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R Z591 u10 10),Z4982,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1559 96),Z5737,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2364 48),Z6817,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3434⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5198,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1765,Z5978,Z1765,Z1765⟩,⟨(R u113 Z2557 113),Z7082,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4744,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u119 Z1178 119),Z5389,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z2007,Z6349,Z2007,Z2007⟩,⟨Z3012,Z7522,Z3012,Z3012⟩⟩,⟨⟨Z360,Z4910,Z360,Z360⟩,⟨(R u32 Z1425 32),Z5543,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u105 Z2229 105),Z6570,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3224,Z7795,Z3224,Z3224⟩⟩,⟨⟨Z634,Z5014,Z634,Z634⟩,⟨(R u96 Z1602 96),Z5773,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2407 48),Z6888,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3489⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5267,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1815 u97 97),Z6024,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2698 49),Z7109,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3826,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1036,Z5318,Z1036,Z1036⟩,⟨Z1871,Z6098,Z1871,Z1871⟩,⟨(R u119 Z2821 119),Z7402,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z283,Z4785,Z283,Z283⟩,⟨(R u96 Z1229 96),Z5420,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2047 48),Z6404,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3099 u116 116),Z7577,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u74 Z501 74),Z4936,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1486,Z5618,Z1486,Z1486⟩,⟨(R u112 Z2280 112),Z6734,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3328⟩,⟨⟨(R Z697 u10 10),Z5070,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1649 96),Z5834,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2463 48),Z6962,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3531⟩⟩,⟨⟨⟨Z160,Z3857,Z160,Z160⟩,⟨Z1082,Z5343,Z1082,Z1082⟩,⟨Z1924,Z6134,Z1924,Z1924⟩,⟨(R u49 Z2895 49),Z7433,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z309,Z4828,Z309,Z309⟩,⟨(R (R Z1330 u10 10) u25 25),Z5466,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z6448,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,⟨Z3118,Z7643,Z3118,Z3118⟩⟩,⟨⟨(R u75 Z556 75),Z4958,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u32 Z1530 32),Z5704,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u105 Z2338 105),Z6794,(R u105 Z2338 105),(R u105 Z2338 105)⟩,Z3380⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5143,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5872,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2483 112),Z7007,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3635⟩⟩,⟨⟨⟨Z186,Z3884,Z186,Z186⟩,⟨(R u118 Z1131 118),Z5375,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u118 Z1969 118),Z6302,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R Z2993 u121 121),Z7491,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z344,Z4868,Z344,Z344⟩,⟨(R u89 Z1390 89),Z5513,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u74 Z2177 74),Z6533,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3158,Z7739,Z3158,Z3158⟩⟩,⟨⟨(R u75 Z599 75),Z4992,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1574 32),Z5747,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2378 112),Z6826,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3443⟩,⟨⟨Z926,Z5211,Z926,Z926⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5983,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7087,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4752,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1188,Z5396,Z1188,Z1188⟩,⟨(R u119 Z2015 119),Z6354,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R Z3021 u51 51),Z7530,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z378,Z4915,Z378,Z378⟩,⟨(R u32 Z1432 32),Z5550,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2235 75),Z6598,(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R u119 Z3248 119)⟩,⟨⟨Z647,Z5028,Z647,Z647⟩,⟨(R u96 Z1606 96),Z5783,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2411 48),Z6932,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3496⟩,⟨⟨Z972,Z5274,Z972,Z972⟩,⟨Z1822,Z6045,Z1822,Z1822⟩,⟨(R u118 Z2772 118),Z7134,(R u118 Z2772 118),(R u118 Z2772 118)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3830,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R Z1040 u116 116),Z5322,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6113,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u119 Z2832 119),Z7410,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z288,Z4794,Z288,Z288⟩,⟨(R u96 Z1241 96),Z5424,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2061 112),Z6413,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3104 u116 116),Z7595,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u74 Z505 74),Z4940,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1502,Z5627,Z1502,Z1502⟩,⟨(R u112 Z2287 112),Z6739,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3337⟩,⟨⟨(R u74 Z714 74),Z5078,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1653 96),Z5849,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2469 48),Z6970,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3868,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z1094 u81 81) u117 117),Z5353,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R Z1948 u54 54),Z6140,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2958,Z7451,Z2958,Z2958⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4853,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5476,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2153,Z6457,Z2153,Z2153⟩,⟨Z3125,Z7651,Z3125,Z3125⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4967,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u32 Z1535 32),Z5715,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2349 48),Z6803,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3386⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5167,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1752,Z5956,Z1752,Z1752⟩,⟨(R u49 Z2499 49),Z7035,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3642⟩⟩,⟨⟨⟨Z190,Z4734,Z190,Z190⟩,⟨(R u118 Z1140 118),Z5379,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1988,Z6316,Z1988,Z1988⟩,⟨(R Z2997 u121 121),Z7499,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z348,Z4896,Z348,Z348⟩,⟨(R u89 Z1401 89),Z5535,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2206,Z6538,Z2206,Z2206⟩,⟨(R Z3182 u54 54),Z7747,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u9 Z619 9),Z5001,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1578 32),Z5751,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2388 112),Z6847,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3452⟩,⟨⟨(R Z931 u81 81),Z5230,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1798,Z5996,Z1798,Z1798⟩,⟨(R u52 Z2645 52),Z7095,(R u52 Z2645 52),(R u52 Z2645 52)⟩,Z3686⟩⟩,⟨⟨⟨Z261,Z4760,Z261,Z261⟩,⟨Z1195,Z5404,Z1195,Z1195⟩,⟨(R u119 Z2019 119),Z6363,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3032,Z7538,Z3032,Z3032⟩⟩,⟨⟨Z385,Z4922,Z385,Z385⟩,⟨(R u96 Z1450 96),Z5567,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2248 48),Z6625,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3264⟩,⟨⟨Z654,Z5036,Z654,Z654⟩,⟨(R u32 Z1630 32),Z5787,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2431 112),Z6943,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3503⟩,⟨⟨(R Z986 u81 81),Z5289,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u52 Z1834 52),Z6053,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u118 Z2776 118),Z7142,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3765⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28529 ok28529)
