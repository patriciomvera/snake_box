import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s30948 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6641539518842936737816) (lf 57349) (lf 57349)) (node (lf 16174686377) (lf 9297996778346138517550) (lf 16174686377) (lf 16174686377)) (node (lf 12544200349672429731908) (lf 141304023007354) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 139105067229371) (lf 137450094542870) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 81605370651179753903570950) (lf 8855274908481676066840) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 137451705696443) (lf 9150539933640156676168) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389369947) (lf 738665111182671880) (lf 8389369947) (lf 8389369947)) (node (lf 3440913) (lf 1098986069003108378) (lf 3440913) (lf 3440913))) (node (node (lf 10404369013426366930954) (lf 8043744272225569259548) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1515697) (lf 725157614727577612) (lf 1515697) (lf 1515697)) (node (lf 2007269) (lf 7231862344203410636812) (lf 2007269) (lf 2007269)) (node (lf 3178821) (lf 107763280150578) (lf 3178821) (lf 3178821))) (node (node (lf 92919941079177) (lf 9150368779262130241576) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710733) (lf 129753177489434) (lf 59928551710733) (lf 59928551710733)) (node (lf 1648386740366983214) (lf 1098969578073915406) (lf 1648386740366983214) (lf 1648386740366983214)) (node (lf 3187075) (lf 135253219377220) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13745036271621) (lf 6715371531134182948888) (lf 13745036271621) (lf 13745036271621)) (node (lf 134702591025317) (lf 9298239972726016966702) (lf 134702591025317) (lf 134702591025317)) (node (lf 135254427492550) (lf 1157562559026380908) (lf 135254427492550) (lf 135254427492550)) (node (lf 139105067245757) (lf 129755660517398) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 79724190736521) (lf 9150548914451132366872) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685107373) (lf 9372081008709192351820) (lf 12685107373) (lf 12685107373)) (node (lf 14832738461) (lf 74772294025224) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 16509452314) (lf 3375389) (lf 3375389))) (node (node (lf 52228882915351) (lf 6862963501421172195358) (lf 52228882915351) (lf 52228882915351)) (node (lf 125908377215173) (lf 88520081948684) (lf 125908377215173) (lf 125908377215173)) (node (lf 136355549839560) (lf 76971317280780) (lf 136355549839560) (lf 136355549839560)) (node (lf 3490125) (lf 134153707503732) (lf 3490125) (lf 3490125))) (node (node (lf 163831125229578) (lf 7600959370658021179432) (lf 163831125229578) (lf 163831125229578)) (node (lf 8707854109071898132676) (lf 1098968479837356068) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1675407238955171892) (lf 1107993270002679822) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3539327) (lf 1062960576022282314) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1812045835) (lf 6641611576436974796824) (lf 1812045835) (lf 1812045835)) (node (lf 3825655861) (lf 9371783759039157452854) (lf 3825655861) (lf 3825655861)) (node (lf 14564368585) (lf 6051171642093026263048) (lf 14564368585) (lf 14564368585)) (node (lf 2105597) (lf 1126034055449444374) (lf 2105597) (lf 2105597))) (node (node (lf 116560313417880) (lf 9297870667660967264284) (lf 116560313417880) (lf 116560313417880)) (node (lf 4228243487) (lf 9372026973210245202010) (lf 4228243487) (lf 4228243487)) (node (lf 17114587343) (lf 135253218885640) (lf 17114587343) (lf 17114587343)) (node (lf 3408169) (lf 1125991177314582564) (lf 3408169) (lf 3408169))) (node (node (lf 270367) (lf 9371765731446508404766) (lf 270367) (lf 270367)) (node (lf 119310502125765) (lf 909815644944941070) (lf 119310502125765) (lf 119310502125765)) (node (lf 1639378441600868396) (lf 882783596853772302) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3318163) (lf 1126034058402283636) (lf 3318163) (lf 3318163))) (node (node (lf 1062946280693858444) (lf 9297969755648862617644) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 999913480378728646) (lf 107762944606258) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 140204444672243) (lf 1108019658282139662) (lf 140204444672243) (lf 140204444672243)) (node (lf 9371657637358869921808) (lf 9003074068540780544074) (lf 9371657637358869921808) (lf 9371657637358869921808)))) (node (node (node (lf 81000834017446539126980612) (lf 8043591147639215128600) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416524441) (lf 9150485882748046737466) (lf 12416524441) (lf 12416524441)) (node (lf 67626072694859) (lf 1125974681820774408) (lf 67626072694859) (lf 67626072694859)) (node (lf 3449251) (lf 129753513033754) (lf 3449251) (lf 3449251))) (node (node (lf 84628054252200188107210760) (lf 8043600157037493141532) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516145) (lf 1157515273314795528) (lf 516145) (lf 516145)) (node (lf 1826977) (lf 639588118403596300) (lf 1826977) (lf 1826977)) (node (lf 3326259) (lf 1098987171736354852) (lf 3326259) (lf 3326259))) (node (node (lf 125906229469349) (lf 8043699237328807100446) (lf 125906229469349) (lf 125906229469349)) (node (lf 1486237360290627659) (lf 17248993302) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9298240007368016167116) (lf 747687707626733582) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3408241) (lf 1098989367538040882) (lf 3408241) (lf 3408241))) (node (node (lf 104465350049934) (lf 9371873825534146887724) (lf 104465350049934) (lf 104465350049934)) (node (lf 14027448465) (lf 107762944720964) (lf 14027448465) (lf 14027448465)) (node (lf 1693423836756377656) (lf 882795691481792534) (lf 1693423836756377656) (lf 1693423836756377656)) (lf 9371927853336512643088)))) (node (node (node (node (lf 872488965) (lf 7526983234382605828120) (lf 872488965) (lf 872488965)) (node (lf 168229171789875) (lf 9298077843139431333934) (lf 168229171789875) (lf 168229171789875)) (node (lf 134704738771141) (lf 1157554860163170378) (lf 134704738771141) (lf 134704738771141)) (node (lf 9372081034555501002938) (lf 5503336470) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 95668115996815) (lf 7600959361861928157208) (lf 95668115996815) (lf 95668115996815)) (node (lf 1548349) (lf 9371873843126332932172) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 91268592320520) (lf 6241820701) (lf 6241820701)) (node (lf 3211543) (lf 13288226842) (lf 3211543) (lf 3211543))) (node (node (lf 51129237069837) (lf 9371927859933582409756) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105521) (lf 141296639623180) (lf 2105521) (lf 2105521)) (node (lf 15906676933) (lf 9002749775282748817420) (lf 15906676933) (lf 15906676933)) (node (lf 3293509) (lf 134151559610418) (lf 3293509) (lf 3293509))) (node (node (lf 12416524455) (lf 7896017203845363302440) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939109294114947084) (lf 16510099482) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577380161132188794928) (lf 108861181018126) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3309947) (lf 9002920942854914785348) (lf 3309947) (lf 3309947)))) (node (node (node (lf 40133852274697) (lf 7600815246673852039192) (lf 40133852274697) (lf 40133852274697)) (node (lf 1499191) (lf 9371765743541136310324) (lf 1499191) (lf 1499191)) (node (lf 5973401673) (lf 137455463571578) (lf 5973401673) (lf 5973401673)) (node (lf 2089087) (lf 111056177938454) (lf 2089087) (lf 2089087))) (node (node (lf 7674638256168252850312) (lf 6420178592157042720796) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16980091061) (lf 9150666037728258162766) (lf 16980091061) (lf 16980091061)) (node (lf 8523604059) (lf 1125974681821003784) (lf 8523604059) (lf 8523604059)) (node (lf 3490077) (lf 1126029657402867738) (lf 3490077) (lf 3490077))) (node (node (lf 34636696838159) (lf 9371720695450234617886) (lf 34636696838159) (lf 34636696838159)) (node (lf 125358554284229) (lf 88520215674894) (lf 125358554284229) (lf 125358554284229)) (node (lf 136355549610152) (lf 108861047062540) (lf 136355549610152) (lf 136355549610152)) (node (lf 3195219) (lf 1062960573874798666) (lf 3195219) (lf 3195219))) (node (node (lf 7315234853) (lf 9150485872852442087464) (lf 7315234853) (lf 7315234853)) (node (lf 1695823) (lf 1125990077601628196) (lf 1695823) (lf 1695823)) (node (lf 139104933028053) (lf 1062958373240930318) (lf 139104933028053) (lf 139104933028053)) (node (lf 6346382602065745772560) (lf 129755660517458) (lf 6346382602065745772560) (lf 6346382602065745772560)))) (node (node (node (lf 122891) (lf 7527055291976643887128) (lf 122891) (lf 122891)) (node (lf 3825639449) (lf 9371846809433940754486) (lf 3825639449) (lf 3825639449)) (node (lf 16711884953) (lf 891790800671850504) (lf 16711884953) (lf 16711884953)) (node (lf 3187075) (lf 108862657298458) (lf 3187075) (lf 3187075))) (node (node (lf 47832447000599) (lf 7379454319987958022172) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325103) (lf 88520082333708) (lf 12819325103) (lf 12819325103)) (node (lf 778321) (lf 9224281838754483224584) (lf 778321) (lf 778321)) (node (lf 3162411) (lf 90165456814116) (lf 3162411) (lf 3162411))) (node (node (lf 1319071) (lf 7896044219945569435678) (lf 1319071) (lf 1319071)) (node (lf 114912455614601) (lf 90170758299670) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507057873101) (lf 1098956382188781582) (lf 132507057873101) (lf 132507057873101)) (node (lf 3473761) (lf 107757643006002) (lf 3473761) (lf 3473761))) (node (node (lf 1433647) (lf 8043618180232095678508) (lf 1433647) (lf 1433647)) (node (lf 5436465229) (lf 111061479538738) (lf 5436465229) (lf 5436465229)) (node (lf 140204444672183) (lf 11140284438) (lf 140204444672183) (lf 140204444672183)) (node (lf 9297933711458680799248) (lf 9224471026222716846154) (lf 9297933711458680799248) (lf 9297933711458680799248)))) (node (node (node (lf 112711552966797) (lf 7527091320773662916632) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094124083) (lf 8855364999165921312826) (lf 4094124083) (lf 4094124083)) (node (lf 104576584825608357357895706) (lf 882780298318921736) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3383707) (lf 107756703334426) (lf 3383707) (lf 3383707))) (node (node (lf 972878685320454280) (lf 7822257242551085383708) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 466993) (lf 108860778225672) (lf 466993) (lf 466993)) (node (lf 1810593) (lf 738667307118837772) (lf 1810593) (lf 1810593)) (node (lf 3424567) (lf 8707773020082839044132) (lf 3424567) (lf 3424567))) (node (node (lf 125356406538405) (lf 8855364983772758523934) (lf 125356406538405) (lf 125356406538405)) (node (lf 120410416455883) (lf 11140341786) (lf 120410416455883) (lf 120410416455883)) (node (lf 9298226494919463764140) (lf 7453223274187839537166) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3506545) (lf 134148203888690) (lf 3506545) (lf 3506545))) (node (node (lf 7583703085) (lf 9298140892434703007788) (lf 7583703085) (lf 7583703085)) (node (lf 16174948553) (lf 141303754555460) (lf 16174948553) (lf 16174948553)) (node (lf 16712114393) (lf 1062939679260966934) (lf 16712114393) (lf 16712114393)) (lf 5829873772398985314328)))) (node (node (node (node (lf 4630618117) (lf 8043492068447412797464) (lf 4630618117) (lf 4630618117)) (node (lf 64325255864371) (lf 9298086850338686091310) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443482325) (lf 141303082745938) (lf 16443482325) (lf 16443482325)) (node (lf 2072701) (lf 137447141163030) (lf 2072701) (lf 2072701))) (node (node (lf 1187857) (lf 9371846792941266337816) (lf 1187857) (lf 1187857)) (node (lf 8389107771) (lf 8855419052257054507084) (lf 8389107771) (lf 8389107771)) (node (lf 14832853205) (lf 91268592582664) (lf 14832853205) (lf 14832853205)) (node (lf 3473689) (lf 137452242026522) (lf 3473689) (lf 3473689))) (node (node (lf 85837127663781805736280076) (lf 6641584558137745408030) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 46734412161093) (lf 91270270779404) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 108862792368140) (lf 15369543845) (lf 15369543845)) (node (lf 3490121) (lf 107763280265284) (lf 3490121) (lf 3490121))) (node (node (lf 11342749833) (lf 8043600163634562908200) (lf 11342749833) (lf 11342749833)) (node (lf 112713566560397) (lf 141298250432548) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846348531) (lf 1098956382189010958) (lf 16846348531) (lf 16846348531)) (node (lf 3416479) (lf 1098986069003223108) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110512261177481) (lf 8855193843688383250456) (lf 110512261177481) (lf 110512261177481)) (node (lf 1396149973103861782) (lf 7896107282434980642868) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 5973385241) (lf 6051162634893771505672) (lf 5973385241) (lf 5973385241)) (node (lf 1153061709118423230) (lf 1126010965704917014) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1745049) (lf 7379409283991684235292) (lf 1745049) (lf 1745049)) (node (lf 1564735) (lf 9372081009808703979598) (lf 1564735) (lf 1564735)) (node (lf 8523603999) (lf 8707745983091911983112) (lf 8523603999) (lf 8523603999)) (node (lf 3440927) (lf 91270471368740) (lf 3440927) (lf 3440927))) (node (node (lf 86441664369572614550798350) (lf 8855220868584682405918) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 13826064583) (lf 141298385403918) (lf 13826064583) (lf 13826064583)) (node (lf 16846250187) (lf 1126008767890014220) (lf 16846250187) (lf 16846250187)) (node (lf 3342675) (lf 129753513033810) (lf 3342675) (lf 3342675))) (node (node (lf 90673421238059478307602444) (lf 8043744278822639026216) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12322848423588720623630) (lf 17248600230) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 139104664461493) (lf 909805195557945358) (lf 139104664461493) (lf 139104664461493)) (node (lf 8043483056850111528976) (lf 1099008064738984044) (lf 8043483056850111528976) (lf 8043483056850111528976)))) (node (node (node (lf 614411) (lf 8043564126041450856472) (lf 614411) (lf 614411)) (node (lf 8120639513) (lf 9371909859828724056118) (lf 8120639513) (lf 8120639513)) (node (lf 51133398278171) (lf 9002650693891923230728) (lf 51133398278171) (lf 51133398278171)) (node (lf 3252619) (lf 1098968476816801818) (lf 3252619) (lf 3252619))) (node (node (lf 47832446984199) (lf 8043555121041219354652) (lf 47832446984199) (lf 47832446984199)) (node (lf 12819292319) (lf 134151224172660) (lf 12819292319) (lf 12819292319)) (node (lf 1056857) (lf 1125974681821265928) (lf 1056857) (lf 1056857)) (node (lf 3309867) (lf 1125990074983792676) (lf 3309867) (lf 3309867))) (node (node (lf 1351717) (lf 9297996769550045495326) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 107762944606230) (lf 14027399365) (lf 14027399365)) (node (lf 130307900154029) (lf 78068681228302) (lf 130307900154029) (lf 130307900154029)) (node (lf 3178861) (lf 111063962566706) (lf 3178861) (lf 3178861))) (node (node (lf 385039) (lf 7600977387255553949740) (lf 385039) (lf 385039)) (node (lf 7583965261) (lf 141303082745906) (lf 7583965261) (lf 7583965261)) (node (lf 140204310192311) (lf 111055640674326) (lf 140204310192311) (lf 140204310192311)) (lf 7527109330774125920272))) (node (node (node (lf 112161730035853) (lf 8043600154838469885976) (lf 112161730035853) (lf 112161730035853)) (node (lf 4228341787) (lf 8855419042361449857082) (lf 4228341787) (lf 4228341787)) (node (lf 122060556427466) (lf 1062924286098096136) (lf 122060556427466) (lf 122060556427466)) (node (lf 3293453) (lf 129749620244506) (lf 3293453) (lf 3293453))) (node (node (lf 32437539397643) (lf 9150422815860589019164) (lf 32437539397643) (lf 32437539397643)) (node (lf 1564857) (lf 88519813513224) (lf 1564857) (lf 1564857)) (node (lf 2105553) (lf 108861046603788) (lf 2105553) (lf 2105553)) (node (lf 3350935) (lf 1062939679261343780) (lf 3350935) (lf 3350935))) (node (node (lf 12215189671) (lf 8855419026968287068190) (lf 12215189671) (lf 12215189671)) (node (lf 119860593524939) (lf 17247387674) (lf 119860593524939) (lf 119860593524939)) (node (lf 925743) (lf 1107975677816373262) (lf 925743) (lf 925743)) (node (lf 3252619) (lf 135255768793138) (lf 3252619) (lf 3252619))) (node (node (lf 11879702701) (lf 6862999539014284247086) (lf 11879702701) (lf 11879702701)) (node (lf 1522266157846528083) (lf 141300801781834) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69827377979451) (lf 11140481046) (lf 69827377979451) (lf 69827377979451)) (lf 6715317487938654404632)))) (node (node (node (node (lf 1543626759) (lf 9371657641756916432920) (lf 1543626759) (lf 1543626759)) (node (lf 64325524299813) (lf 8855419035764380090414) (lf 64325524299813) (lf 64325524299813)) (node (lf 1540282755513507862) (lf 141304022384722) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 114852675792889672658288700) (lf 1062957271447273494) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 26939175837705) (lf 9150512885654113337368) (lf 26939175837705) (lf 26939175837705)) (node (lf 4094009373) (lf 9298239989218691383372) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 1125991175435534344) (lf 14832804045) (lf 14832804045)) (node (lf 3244315) (lf 135253486813210) (lf 3244315) (lf 3244315))) (node (node (lf 990895282853224588) (lf 7527028273677414498334) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1459212463588810756) (lf 882794047046451212) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 16712081609) (lf 135251071434764) (lf 16712081609) (lf 16712081609)) (node (lf 3293515) (lf 1126007670123216964) (lf 3293515) (lf 3293515))) (node (node (lf 1342104577880981514) (lf 7600896320263237877800) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 130306155323533) (lf 1157536165915082788) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727597867061) (lf 7453367389375915655182) (lf 68727597867061) (lf 68727597867061)) (node (lf 3539325) (lf 1108015263859441732) (lf 3539325) (lf 3539325)))) (node (node (node (lf 109962438246537) (lf 6420241640352802766872) (lf 109962438246537) (lf 109962438246537)) (node (lf 135252682408119) (lf 9298113875234985246772) (lf 135252682408119) (lf 135252682408119)) (node (lf 14564384981) (lf 630578720125583368) (lf 14564384981) (lf 14564384981)) (node (lf 1056893) (lf 137447141425174) (lf 1056893) (lf 1056893))) (node (node (lf 12147990681) (lf 7895918118056491204636) (lf 12147990681) (lf 12147990681)) (node (lf 8523341883) (lf 9372026969911710318676) (lf 8523341883) (lf 8523341883)) (node (lf 14967070879) (lf 909835985507401736) (lf 14967070879) (lf 14967070879)) (node (lf 3227941) (lf 91270471630884) (lf 3227941) (lf 3227941))) (node (node (lf 122058542678175) (lf 7379508364282998194206) (lf 122058542678175) (lf 122058542678175)) (node (lf 1477229061658452036) (lf 882794047180668942) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 68727060930605) (lf 78067070582798) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359063) (lf 1099008062591500396) (lf 3359063) (lf 3359063))) (node (node (lf 130303739076749) (lf 8855220876281263800364) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609439695047) (lf 141303620092020) (lf 122609439695047) (lf 122609439695047)) (node (lf 9298276040563618382004) (lf 1098956382189273102) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 6862900443329807499280) (lf 1062960569982271562) (lf 6862900443329807499280) (lf 6862900443329807499280)))) (node (node (node (lf 42333143965709) (lf 6715425574329711493144) (lf 42333143965709) (lf 42333143965709)) (node (lf 16711622839) (lf 9372080996614564446262) (lf 16711622839) (lf 16711622839)) (node (lf 52232909905947) (lf 74770146312200) (lf 52232909905947) (lf 52232909905947)) (node (lf 3318163) (lf 107763280150554) (lf 3318163) (lf 3318163))) (node (node (lf 10256777044239291965446) (lf 8043564128240474112028) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 17114325151) (lf 725157614459142152) (lf 17114325151) (lf 17114325151)) (node (lf 1827037) (lf 6051171644292049518604) (lf 1827037) (lf 1827037)) (node (lf 3162419) (lf 9224254832549881741348) (lf 3162419) (lf 3162419))) (node (node (lf 1315079681179164676) (lf 7822320294045380313118) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 14564270217) (lf 129753177489430) (lf 14564270217) (lf 14564270217)) (node (lf 132507057627309) (lf 78070828711950) (lf 132507057627309) (lf 132507057627309)) (node (lf 3285391) (lf 16510402610) (lf 3285391) (lf 3285391))) (node (node (lf 104465417232550) (lf 9298077842039919706156) (lf 104465417232550) (lf 104465417232550)) (node (lf 7583965201) (lf 141304022384690) (lf 7583965201) (lf 7583965201)) (node (lf 1144050661371592886) (lf 16508993558) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 9297996761853464100880))) (node (node (node (lf 25840603766799) (lf 7379535382582227583000) (lf 25840603766799) (lf 25840603766799)) (node (lf 8254873627) (lf 9150666026733141884986) (lf 8254873627) (lf 8254873627)) (node (lf 137453853434058) (lf 738665109035188232) (lf 137453853434058) (lf 137453853434058)) (node (lf 3260687) (lf 108864805044250) (lf 3260687) (lf 3260687))) (node (node (lf 50029859659787) (lf 8043699236229295472668) (lf 50029859659787) (lf 50029859659787)) (node (lf 1548473) (lf 1157559253780561928) (lf 1548473) (lf 1548473)) (node (lf 1990885) (lf 1098955282677186572) (lf 1990885) (lf 1990885)) (node (lf 3473729) (lf 9003074047650059616292) (lf 3473729) (lf 3473729))) (node (node (lf 1333096279248805896) (lf 9298239963929923944478) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 1679437) (lf 13288874010) (lf 1679437) (lf 1679437)) (node (lf 1040463) (lf 108862792384526) (lf 1040463) (lf 1040463)) (node (lf 3449251) (lf 909835989533933636) (lf 3449251) (lf 3449251))) (node (node (lf 11879686313) (lf 7822257252446690033710) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 141303620354164) (lf 1744981) (lf 1744981)) (node (lf 1702428837122097210) (lf 11140743190) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 8043483061248158040088))))) (node (node (node (node (node (lf 90117) (lf 6715326495137909162008) (lf 90117) (lf 90117)) (node (lf 32439284441139) (lf 9371783754641110941742) (lf 32439284441139) (lf 32439284441139)) (node (lf 12544308438262711230546) (lf 111061479604298) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139105067163867) (lf 107756703334422) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 81605370723245044522893318) (lf 9150422813661565763608) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 137451705696443) (lf 9372026963314640552008) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869853) (lf 8707601867903835865096) (lf 6241869853) (lf 6241869853)) (node (lf 3457297) (lf 135253084110874) (lf 3457297) (lf 3457297))) (node (node (lf 10404369013426501148682) (lf 8855419025868775440412) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1515681) (lf 88520081457164) (lf 1515681) (lf 1515681)) (node (lf 1876165) (lf 891802895568371724) (lf 1876165) (lf 1876165)) (node (lf 3195205) (lf 13288914994) (lf 3195205) (lf 3195205))) (node (node (lf 11342766245) (lf 6715425583125804515368) (lf 11342766245) (lf 11342766245)) (node (lf 44535388872717) (lf 141303082745882) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 135251071451150) (lf 1974385) (lf 1974385)) (node (lf 3219847) (lf 1126008771648110660) (lf 3219847) (lf 3219847)))) (node (node (node (lf 22541129293829) (lf 6862945483724127797272) (lf 22541129293829) (lf 22541129293829)) (node (lf 12685058213) (lf 9372026949020989390894) (lf 12685058213) (lf 12685058213)) (node (lf 135254830145734) (lf 135256306098292) (lf 135254830145734) (lf 135254830145734)) (node (lf 9445872513900345000124) (lf 134153707094038) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 114908697043081) (lf 9372026936926361485336) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685107357) (lf 8855392031758801862734) (lf 12685107357) (lf 12685107357)) (node (lf 16980353181) (lf 1062924286098292744) (lf 16980353181) (lf 16980353181)) (node (lf 3391773) (lf 137447141425178) (lf 3391773) (lf 3391773))) (node (node (lf 34636696870927) (lf 7379472335485979164702) (lf 34636696870927) (lf 34636696870927)) (node (lf 125908377247941) (lf 141296640081932) (lf 125908377247941) (lf 125908377247941)) (node (lf 136355549839528) (lf 1062926485121548300) (lf 136355549839528) (lf 136355549839528)) (node (lf 3539277) (lf 16510402726) (lf 3539277) (lf 3539277))) (node (node (lf 1417261) (lf 7822320299542938452008) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 1157559255659610148) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104664576213) (lf 9224254820455253835790) (lf 139104664576213) (lf 139104664576213)) (node (lf 5756068777307456864272) (lf 1098989373041311818) (lf 5756068777307456864272) (lf 5756068777307456864272)))) (node (node (node (lf 106507) (lf 6715398552731947221016) (lf 106507) (lf 106507)) (node (lf 3825655833) (lf 7822320307239519846454) (lf 3825655833) (lf 3825655833)) (node (lf 14564368537) (lf 747675612595994632) (lf 14564368537) (lf 14564368537)) (node (lf 2105593) (lf 91270471254042) (lf 2105593) (lf 2105593))) (node (node (lf 30238650343447) (lf 9371657643955939688476) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341871) (lf 9298276037806919712880) (lf 8523341871) (lf 8523341871)) (node (lf 14966972575) (lf 1126008767621578760) (lf 14966972575) (lf 14966972575)) (node (lf 3424553) (lf 882795691481907236) (lf 3424553) (lf 3424553))) (node (node (lf 270365) (lf 7379535385880762466334) (lf 270365) (lf 270365)) (node (lf 13490512069) (lf 88520216166414) (lf 13490512069) (lf 13490512069)) (node (lf 1639371844329504812) (lf 108861180788750) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3375457) (lf 137455463612538) (lf 3375457) (lf 3375457))) (node (node (lf 1062952877965025420) (lf 9371765739143089799212) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8191291231262545068174) (lf 141300398063666) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905775538391) (lf 9224470993237368012814) (lf 136905775538391) (lf 136905775538391)) (node (lf 6862963493724590800912) (lf 1108015264262094922) (lf 6862963493724590800912) (lf 6862963493724590800912)))) (node (node (node (lf 81000834017453136196747268) (lf 9150395792063801491480) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16711622825) (lf 8043699252721969889338) (lf 16711622825) (lf 16711622825)) (node (lf 50033349713947) (lf 738665108095582216) (lf 50033349713947) (lf 50033349713947)) (node (lf 3482023) (lf 134151559610394) (lf 3482023) (lf 3482023))) (node (node (lf 10330573028833030774792) (lf 9371765730346996776988) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 499769) (lf 91270270746632) (lf 499769) (lf 499769)) (node (lf 1810649) (lf 8707502790911056789516) (lf 1810649) (lf 1810649)) (node (lf 3391797) (lf 135253219115044) (lf 3391797) (lf 3391797))) (node (node (lf 125906229502117) (lf 9298077834343338311710) (lf 125906229502117) (lf 125906229502117)) (node (lf 1486230763086635018) (lf 137449758998550) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 9298240007368016167084) (lf 738668407570071566) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3441009) (lf 135253486813234) (lf 3441009) (lf 3441009))) (node (node (lf 3288719401) (lf 8855392013067104190508) (lf 3288719401) (lf 3288719401)) (node (lf 14027432137) (lf 141300398178372) (lf 14027432137) (lf 14027432137)) (node (lf 13872528070710125068344) (lf 108862657298454) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 9372026932528314974224)))) (node (node (node (node (lf 2483101701) (lf 7600770210677578252312) (lf 2483101701) (lf 2483101701)) (node (lf 168229171806259) (lf 9371864819434403758126) (lf 168229171806259) (lf 168229171806259)) (node (lf 14564368581) (lf 1157559258209747018) (lf 14564368581) (lf 14564368581)) (node (lf 9372081034554964132026) (lf 129749620244502) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 113260302041231) (lf 8855337958876459368472) (lf 113260302041231) (lf 113260302041231)) (node (lf 4094124085) (lf 8855392030659290234956) (lf 4094124085) (lf 4094124085)) (node (lf 8389369933) (lf 882796795557085192) (lf 8389369933) (lf 8389369933)) (node (lf 3227927) (lf 129755660517402) (lf 3227927) (lf 3227927))) (node (node (lf 10478020867438799962124) (lf 9372026939125384740892) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 2105505) (lf 738678858970333196) (lf 2105505) (lf 2105505)) (node (lf 15906676901) (lf 9224110704167666089996) (lf 15906676901) (lf 15906676901)) (node (lf 3342661) (lf 137450094542898) (lf 3342661) (lf 3342661))) (node (node (lf 11342766217) (lf 7379517376979811090472) (lf 11342766217) (lf 11342766217)) (node (lf 100344827939109294114897932) (lf 17248993306) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1153054011597390000) (lf 909805195020877838) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3342715) (lf 1107996572161491012) (lf 3342715) (lf 3342715)))) (node (node (node (lf 79791760605864921497911300) (lf 7822176175558769311768) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339772796951) (lf 8043618184630142189620) (lf 31339772796951) (lf 31339772796951)) (node (lf 8120901719) (lf 141304023400570) (lf 8120901719) (lf 8120901719)) (node (lf 8523833439) (lf 1062960569982205974) (lf 8523833439) (lf 8523833439))) (node (node (lf 7674638256168252833928) (lf 6641539521041959993372) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12684992669) (lf 9298239990318203011150) (lf 12684992669) (lf 12684992669)) (node (lf 6376087583) (lf 891820487486242824) (lf 6376087583) (lf 6376087583)) (node (lf 3522845) (lf 135256305729562) (lf 3522845) (lf 3522845))) (node (node (lf 52228882882575) (lf 6862972508620426952734) (lf 52228882882575) (lf 52228882882575)) (node (lf 125358554316997) (lf 88520215707662) (lf 125358554316997) (lf 125358554316997)) (node (lf 1117024664285675688) (lf 1062958373106712588) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3227987) (lf 1098989370893828170) (lf 3227987) (lf 3227987))) (node (node (lf 7315234829) (lf 9298059825442386935848) (lf 7315234829) (lf 7315234829)) (node (lf 5436465227) (lf 1157562554194542628) (lf 5436465227) (lf 5436465227)) (node (lf 139104933028021) (lf 1098987170259959822) (lf 139104933028021) (lf 139104933028021)) (node (lf 6715317483540607893520) (lf 134153707094098) (lf 6715317483540607893520) (lf 6715317483540607893520)))) (node (node (node (lf 5033287691) (lf 7600842268271616311320) (lf 5033287691) (lf 5033287691)) (node (lf 8120639541) (lf 9371864823832450269238) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 7453124191697502322696) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 909817289648668698) (lf 3195139) (lf 3195139))) (node (node (lf 30238650327047) (lf 8043537106642709839900) (lf 30238650327047) (lf 30238650327047)) (node (lf 12819325087) (lf 10805583898) (lf 12819325087) (lf 12819325087)) (node (lf 761945) (lf 1062924286098554888) (lf 761945) (lf 761945)) (node (lf 3195179) (lf 1062939679261081636) (lf 3195179) (lf 3195179))) (node (node (lf 1319069) (lf 8043618172535514284062) (lf 1319069) (lf 1319069)) (node (lf 14564270279) (lf 11141390358) (lf 14564270279) (lf 14564270279)) (node (lf 132507057873069) (lf 135249459855374) (lf 132507057873069) (lf 132507057873069)) (node (lf 3490145) (lf 1062957271447273522) (lf 3490145) (lf 3490145))) (node (node (lf 401455) (lf 8855274919476792344620) (lf 401455) (lf 401455)) (node (lf 5436465225) (lf 141300800766002) (lf 5436465225) (lf 5436465225)) (node (lf 136905775308983) (lf 3355656214) (lf 136905775308983) (lf 136905775308983)) (node (lf 9371720687753653223440) (lf 1099008059235991634) (lf 9371720687753653223440) (lf 9371720687753653223440)))) (node (node (node (lf 94568470151309) (lf 7600878297068635340824) (lf 94568470151309) (lf 94568470151309)) (node (lf 4094124059) (lf 9298086856935755857978) (lf 4094124059) (lf 4094124059)) (node (lf 138003542139083) (lf 108860778168328) (lf 138003542139083) (lf 138003542139083)) (node (lf 3424519) (lf 13287964698) (lf 3424519) (lf 3424519))) (node (node (lf 17044376608779) (lf 7896044218846057807900) (lf 17044376608779) (lf 17044376608779)) (node (lf 1056825) (lf 108860779012104) (lf 1056825) (lf 1056825)) (node (lf 1777873) (lf 91268860559372) (lf 1777873) (lf 1777873)) (node (lf 3506487) (lf 9002920925262728740900) (lf 3506487) (lf 3506487))) (node (node (lf 125356406571173) (lf 9298086841542593069086) (lf 125356406571173) (lf 125356406571173)) (node (lf 129206509478091) (lf 11141390362) (lf 129206509478091) (lf 129206509478091)) (node (lf 9298240007367613317292) (lf 738668409717555214) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3539313) (lf 16509452338) (lf 3539313) (lf 3539313))) (node (node (lf 3288670225) (lf 9298239971626505338924) (lf 3288670225) (lf 3288670225)) (node (lf 14027399313) (lf 1126007669787672644) (lf 14027399313) (lf 14027399313)) (node (lf 9445854497302812229816) (lf 1098968476816801814) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 6198808653873847435288)))) (node (node (node (node (lf 4630814725) (lf 8855148807692109463576) (lf 4630814725) (lf 4630814725)) (node (lf 33538661834789) (lf 9371873826633658515502) (lf 33538661834789) (lf 33538661834789)) (node (lf 16443416773) (lf 141303619682386) (lf 16443416773) (lf 16443416773)) (node (lf 68727732084845) (lf 108864805044246) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 9346855575561) (lf 9371864807339775852568) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094074925) (lf 9298140910026889052236) (lf 4094074925) (lf 4094074925)) (node (lf 14832853197) (lf 1062940780652232712) (lf 14832853197) (lf 14832853197)) (node (lf 3490073) (lf 111056177938458) (lf 3490073) (lf 3490073))) (node (node (lf 10478164998020239958028) (lf 6715371534432717832222) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1459212463857270853) (lf 141298385387532) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16711983305) (lf 909818393589792780) (lf 16711983305) (lf 16711983305)) (node (lf 3162443) (lf 1062957275339915332) (lf 3162443) (lf 3162443))) (node (node (lf 11879653513) (lf 9150404808059149271080) (lf 11879653513) (lf 11879653513)) (node (lf 130306960629963) (lf 882795697723179044) (lf 130306960629963) (lf 130306960629963)) (node (lf 137455464251635) (lf 135249460084750) (lf 137455464251635) (lf 137455464251635)) (node (lf 3441021) (lf 135253084225604) (lf 3441021) (lf 3441021)))) (node (node (node (lf 110512261243017) (lf 9150341748868272947224) (lf 110512261243017) (lf 110512261243017)) (node (lf 135802102669479) (lf 8043681235024925491252) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901705) (lf 747674513084350472) (lf 8120901705) (lf 8120901705)) (node (lf 1153061708849987774) (lf 129749620506646) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1482909) (lf 7526983236581629083676) (lf 1482909) (lf 1482909)) (node (lf 4228341815) (lf 9298140914424935563348) (lf 4228341815) (lf 4228341815)) (node (lf 14967070935) (lf 9002893888271801679880) (lf 14967070935) (lf 14967070935)) (node (lf 3490079) (lf 882796797436133412) (lf 3490079) (lf 3490079))) (node (node (lf 86441664369572614550765582) (lf 9297942726354516951070) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14362935495) (lf 78068681285646) (lf 14362935495) (lf 14362935495)) (node (lf 137454793089226) (lf 1062926485121810444) (lf 137454793089226) (lf 137454793089226)) (node (lf 3391829) (lf 134151559610450) (lf 3391829) (lf 3391829))) (node (node (lf 97318390243469) (lf 9150548923247225389096) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300615) (lf 141300801519690) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104664330421) (lf 8707773007988211138574) (lf 139104664330421) (lf 139104664330421)) (node (lf 8855139796094808195088) (lf 1126029662503256172) (lf 8855139796094808195088) (lf 8855139796094808195088)))) (node (node (node (lf 1155085) (lf 9150368770466037219352) (lf 1155085) (lf 1155085)) (node (lf 12416639157) (lf 9371927874227233570870) (lf 12416639157) (lf 12416639157)) (node (lf 67626206978123) (lf 74768535699464) (lf 67626206978123) (lf 67626206978123)) (node (lf 3260675) (lf 135250936365082) (lf 3260675) (lf 3260675))) (node (node (lf 10256632915856673923078) (lf 9297933718055750565916) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 17114325175) (lf 137449759055994) (lf 17114325175) (lf 17114325175)) (node (lf 729121) (lf 9224434961141814099976) (lf 729121) (lf 729121)) (node (lf 3326251) (lf 891820489365291044) (lf 3326251) (lf 3326251))) (node (node (lf 10773132750418941878276) (lf 9371783745845017919518) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 14564270277) (lf 13288874006) (lf 14564270277) (lf 14564270277)) (node (lf 139104396091621) (lf 882783596853805070) (lf 139104396091621) (lf 139104396091621)) (node (lf 3244397) (lf 13288226866) (lf 3244397) (lf 3244397))) (node (node (lf 97318524477583) (lf 8043699245025388494892) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448785) (lf 134151224066098) (lf 5436448785) (lf 5436448785)) (node (lf 1144050661371822294) (lf 5503139862) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 7822257235954015617040))) (node (node (node (lf 918828892453732493) (lf 9150404799263056248856) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3959840795) (lf 9150566947541339553850) (lf 3959840795) (lf 3959840795)) (node (lf 137453853442267) (lf 1098953083653931016) (lf 137453853442267) (lf 137453853442267)) (node (lf 3326221) (lf 134148203626522) (lf 3326221) (lf 3326221))) (node (node (lf 50029725442059) (lf 9297996768450533867548) (lf 50029725442059) (lf 50029725442059)) (node (lf 1564849) (lf 1062938031873163272) (lf 1564849) (lf 1564849)) (node (lf 1712289) (lf 909804095509053452) (lf 1712289) (lf 1712289)) (node (lf 3375425) (lf 1098968476817178660) (lf 3375425) (lf 3375425))) (node (node (lf 12215238823) (lf 9150566932148176764958) (lf 12215238823) (lf 12215238823)) (node (lf 128656686547147) (lf 107762944606234) (lf 128656686547147) (lf 128656686547147)) (node (lf 8523751503) (lf 9224110705267177717774) (lf 8523751503) (lf 8523751503)) (node (lf 3375481) (lf 1126029657402867762) (lf 3375481) (lf 3375481))) (node (node (lf 11879702697) (lf 9371756733043346669614) (lf 11879702697) (lf 11879702697)) (node (lf 185823237144659) (lf 13288874066) (lf 185823237144659) (lf 185823237144659)) (node (lf 68727731871803) (lf 107763280150550) (lf 68727731871803) (lf 68727731871803)) (lf 6862891440528599253016)))) (node (node (node (node (lf 1179955197938565127) (lf 6346436649659320827928) (lf 1179955197938565127) (lf 1179955197938565127)) (node (lf 11363464596172608782372) (lf 9298140893534214635566) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 135804250415303) (lf 1157559260491448428) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852675792889672121417788) (lf 1098986069003108374) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 82209907429036952849072140) (lf 9298086838244058185752) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107757) (lf 9372026965513663807564) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 882780298319118344) (lf 16980353237) (lf 16980353237)) (node (lf 3277083) (lf 1126010965704917018) (lf 3277083) (lf 3277083))) (node (node (lf 1302559) (lf 7822176178857304195102) (lf 1302559) (lf 1302559)) (node (lf 1459212463857246212) (lf 1157532865769537548) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 16712081577) (lf 1125991175703969804) (lf 16712081577) (lf 16712081577)) (node (lf 3342667) (lf 111063963320394) (lf 3342667) (lf 3342667))) (node (node (lf 163831125229612) (lf 8043618178033072422952) (lf 163831125229612) (lf 163831125229612)) (node (lf 130306960629957) (lf 90170758676516) (lf 130306960629957) (lf 130306960629957)) (node (lf 66528305913909) (lf 882783597793673230) (lf 66528305913909) (lf 66528305913909)) (node (lf 3359103) (lf 9224434994127162933316) (lf 3359103) (lf 3359103)))) (node (node (node (lf 109962438312073) (lf 6641602569237720039448) (lf 109962438312073) (lf 109962438312073)) (node (lf 135252279746726) (lf 9298239976024551850036) (lf 135252279746726) (lf 135252279746726)) (node (lf 14564384969) (lf 9002641686692668473352) (lf 14564384969) (lf 14564384969)) (node (lf 1056889) (lf 1099008059235991574) (lf 1056889) (lf 1056889))) (node (node (lf 14295474329) (lf 8043492070646436053020) (lf 14295474329) (lf 14295474329)) (node (lf 4228309039) (lf 9372026971011221946454) (lf 4228309039) (lf 4228309039)) (node (lf 14967038159) (lf 108860778627080) (lf 14967038159) (lf 14967038159)) (node (lf 3260709) (lf 1062940782531280932) (lf 3260709) (lf 3260709))) (node (node (lf 999903581619609742) (lf 8043591150937750011934) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1477229061658451976) (lf 1157532865903755278) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 62129722466349) (lf 738668406630432782) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359067) (lf 135255769268332) (lf 3359067) (lf 3359067))) (node (node (lf 130304812884109) (lf 9297942734051098345516) (lf 130304812884109) (lf 130304812884109)) (node (lf 113813078204559) (lf 16510140449) (lf 113813078204559) (lf 113813078204559)) (node (lf 9150688575524852891828) (lf 135249460346894) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 7526983229984559317008) (lf 1098989367538106442) (lf 7526983229984559317008) (lf 7526983229984559317008)))) (node (node (node (lf 42334217707533) (lf 7379508360984463310872) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416622761) (lf 7822320309438543102010) (lf 12416622761) (lf 12416622761)) (node (lf 67626341195851) (lf 74772293795848) (lf 67626341195851) (lf 67626341195851)) (node (lf 3326211) (lf 13288914970) (lf 3326211) (lf 3326211))) (node (node (lf 1253401) (lf 9371729701549977747484) (lf 1253401) (lf 1253401)) (node (lf 9371806279240076607646) (lf 88519813021704) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1827033) (lf 639588116256112652) (lf 1827033) (lf 1827033)) (node (lf 3227955) (lf 909835987386449956) (lf 3227955) (lf 3227955))) (node (node (lf 1315079681447600132) (lf 8043681222930297585694) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 7969930299079227113608) (lf 134151224066070) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 139104127590605) (lf 1062927584632979470) (lf 139104127590605) (lf 139104127590605)) (node (lf 3309935) (lf 137452242026546) (lf 3309935) (lf 3309935))) (node (node (lf 96768768655502) (lf 9371864818334892130348) (lf 96768768655502) (lf 96768768655502)) (node (lf 14027448525) (lf 108864805806148) (lf 14027448525) (lf 14027448525)) (node (lf 1144050111280234678) (lf 137447140966422) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 9371783738148436525072))) (node (node (node (lf 43432789811215) (lf 7600896311467144855576) (lf 43432789811215) (lf 43432789811215)) (node (lf 94905178124558541550665754) (lf 9298239979323086733370) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 7231862342004387381256) (lf 1810525) (lf 1810525)) (node (lf 3293455) (lf 909834881834975258) (lf 3293455) (lf 3293455))) (node (node (lf 50031738740763) (lf 9371864809538799108124) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548465) (lf 135250735857672) (lf 1548465) (lf 1548465)) (node (lf 1990891) (lf 1125976880844062732) (lf 1990891) (lf 1990891)) (node (lf 3506497) (lf 1108015261711958052) (lf 3506497) (lf 3506497))) (node (node (lf 10920724719606218129416) (lf 9372026940224896368670) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 44535388921925) (lf 111061479538714) (lf 44535388921925) (lf 44535388921925)) (node (lf 1040431) (lf 909818393724010510) (lf 1040431) (lf 1040431)) (node (lf 3473785) (lf 108864805158980) (lf 3473785) (lf 3473785))) (node (node (lf 11879686289) (lf 8043618181331607306286) (lf 11879686289) (lf 11879686289)) (node (lf 48933972369477) (lf 16510402721) (lf 48933972369477) (lf 48933972369477)) (node (lf 1702429936633724986) (lf 129753513033750) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 6198817661073102192664))))) (node (node (node (node (node (lf 90119) (lf 6862900447727854010392) (lf 90119) (lf 90119)) (node (lf 1378133375436881971) (lf 7600959373956556062766) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 12544308438262509879364) (lf 141300800831562) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9372081034555501134042) (lf 13287964694) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 113811198713999) (lf 9297996766251510611992) (lf 113811198713999) (lf 113811198713999)) (node (lf 16778756283) (lf 8855365009061525962828) (lf 16778756283) (lf 16778756283)) (node (lf 6241820749) (lf 9002749773083725561864) (lf 6241820749) (lf 6241820749)) (node (lf 3490065) (lf 1126007667169984538) (lf 3490065) (lf 3490065))) (node (node (lf 1286173) (lf 9150566931048665137180) (lf 1286173) (lf 1286173)) (node (lf 2105529) (lf 88520081489932) (lf 2105529) (lf 2105529)) (node (lf 1876133) (lf 738667310205927436) (lf 1876133) (lf 1876133)) (node (lf 3227973) (lf 111061815083058) (lf 3227973) (lf 3227973))) (node (node (lf 11879653543) (lf 7379508369780556333096) (lf 11879653543) (lf 11879653543)) (node (lf 59928551661581) (lf 134151224066074) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194641) (lf 1125991175838187534) (lf 7584194641) (lf 7584194641)) (node (lf 3244411) (lf 909834882371895364) (lf 3244411) (lf 3244411)))) (node (node (node (lf 40133315338245) (lf 7379454317788934766616) (lf 40133315338245) (lf 40133315338245)) (node (lf 16443154597) (lf 9372062977818008420398) (lf 16443154597) (lf 16443154597)) (node (lf 1777753) (lf 141303754948724) (lf 1777753) (lf 1777753)) (node (lf 9445872513899808129212) (lf 16510402582) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7674566190327676371080) (lf 6198817663272125448220) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12685058221) (lf 9298140911126400680014) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 1098953083654127624) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 1099008059235991578) (lf 3440925) (lf 3440925))) (node (node (lf 52228882915343) (lf 8043555122140730982430) (lf 52228882915343) (lf 52228882915343)) (node (lf 1026937276964864197) (lf 1157554856002420748) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 131956697792680) (lf 891820487754678284) (lf 131956697792680) (lf 131956697792680)) (node (lf 3457359) (lf 137452242387066) (lf 3457359) (lf 3457359))) (node (node (lf 3288703013) (lf 7896107275837910876200) (lf 3288703013) (lf 3288703013)) (node (lf 8707854109071898132620) (lf 135250937389092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104664576181) (lf 909835985910054926) (lf 139104664576181) (lf 139104664576181)) (node (lf 6862873421732043227152) (lf 135253487829066) (lf 6862873421732043227152) (lf 6862873421732043227152)))) (node (node (node (lf 5033271307) (lf 6862972505321892069400) (lf 5033271307) (lf 5033271307)) (node (lf 8120639543) (lf 7896107283534492270646) (lf 8120639543) (lf 8120639543)) (node (lf 16711885001) (lf 639585917232857096) (lf 16711885001) (lf 16711885001)) (node (lf 2105585) (lf 90163309215770) (lf 2105585) (lf 2105585))) (node (node (lf 47830836387863) (lf 6420223628153316507676) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341855) (lf 9372063014101892137072) (lf 8523341855) (lf 8523341855)) (node (lf 778333) (lf 909801897023062024) (lf 778333) (lf 778333)) (node (lf 3457321) (lf 108862657413156) (lf 3457321) (lf 3457321))) (node (node (lf 270361) (lf 7527109338470707314718) (lf 270361) (lf 270361)) (node (lf 110514274869385) (lf 1098966829294845966) (lf 110514274869385) (lf 110514274869385)) (node (lf 1639378441399271468) (lf 909805195020648462) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3408225) (lf 108864805044274) (lf 3408225) (lf 3408225))) (node (node (lf 1062952877763625100) (lf 7527109346167288709164) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 999913480378728590) (lf 13288874034) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 136905775538359) (lf 1126035156303298574) (lf 136905775538359) (lf 136905775538359)) (node (lf 7527046280379342618640) (lf 9224434997425697816650) (lf 7527046280379342618640) (lf 7527046280379342618640)))) (node (node (node (lf 95118293082253) (lf 6863008534118911098904) (lf 95118293082253) (lf 95118293082253)) (node (lf 16711622809) (lf 9371864826031473524794) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694811) (lf 91268592123912) (lf 67626072694811) (lf 67626072694811)) (node (lf 3514795) (lf 16510140442) (lf 3514795) (lf 3514795))) (node (node (lf 12416393353) (lf 7379535384781250838556) (lf 12416393353) (lf 12416393353)) (node (lf 499761) (lf 882794046778015752) (lf 499761) (lf 499761)) (node (lf 1810641) (lf 9002650696090946486284) (lf 1810641) (lf 1810641)) (node (lf 3424565) (lf 1126008769500626980) (lf 3424565) (lf 3424565))) (node (node (lf 98967590600869) (lf 9371864810638310735902) (lf 98967590600869) (lf 98967590600869)) (node (lf 1486237360156401674) (lf 90170758299674) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 8855504637150434525356) (lf 7231862345302922264590) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3457393) (lf 1126010965704917042) (lf 3457393) (lf 3457393))) (node (node (lf 3288719377) (lf 9371900847131911159852) (lf 3288719377) (lf 3288719377)) (node (lf 16174948557) (lf 1157554859760517188) (lf 16174948557) (lf 16174948557)) (node (lf 16712130805) (lf 909817289648668694) (lf 16712130805) (lf 16712130805)) (lf 9372062961325334003728)))) (node (node (node (node (lf 4630585349) (lf 7822131139562495524888) (lf 4630585349) (lf 4630585349)) (node (lf 1482805) (lf 7822347324439237607470) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 141303754604618) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298289549712696230074) (lf 134148203626518) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 113261375783055) (lf 9150485864056349065240) (lf 113261375783055) (lf 113261375783055)) (node (lf 4094124077) (lf 9371900864724097204300) (lf 4094124077) (lf 4094124077)) (node (lf 6241755165) (lf 108862792335368) (lf 6241755165) (lf 6241755165)) (node (lf 3408153) (lf 134153707094042) (lf 3408153) (lf 3408153))) (node (node (lf 10478164982626875817996) (lf 6346436652957855711262) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9445588753034933305504) (lf 738667313360044044) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16443547845) (lf 91268860755980) (lf 16443547845) (lf 16443547845)) (node (lf 3408201) (lf 108864805847108) (lf 3408201) (lf 3408201))) (node (node (lf 11879653541) (lf 7600878305864728363048) (lf 11879653541) (lf 11879653541)) (node (lf 114912724082829) (lf 137449758998554) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577896691) (lf 78070828908558) (lf 16577896691) (lf 16577896691)) (node (lf 3375485) (lf 9224281871739832057924) (lf 3375485) (lf 3375485)))) (node (node (node (lf 92919001391241) (lf 7895963151853741735960) (lf 92919001391241) (lf 92919001391241)) (node (lf 34638307680279) (lf 9371783757939645825076) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973401625) (lf 5239505895649074839560) (lf 5973401625) (lf 5973401625)) (node (lf 8523833407) (lf 1098989367538040854) (lf 8523833407) (lf 8523833407))) (node (node (lf 1286297) (lf 6715326497336932417564) (lf 1286297) (lf 1286297)) (node (lf 16980091053) (lf 9372026966613175435342) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 7453367386077380771848) (lf 8523604055) (lf 8523604055)) (node (lf 3359007) (lf 1126034055449444378) (lf 3359007) (lf 3359007))) (node (node (lf 52231030431767) (lf 7379481342685233922078) (lf 52231030431767) (lf 52231030431767)) (node (lf 118211393167559) (lf 738678859104550926) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846266603) (lf 1098987170125742092) (lf 16846266603) (lf 16846266603)) (node (lf 3277139) (lf 135253487566922) (lf 3277139) (lf 3277139))) (node (node (lf 59927477723173) (lf 9150512894450206359592) (lf 59927477723173) (lf 59927477723173)) (node (lf 5302214671) (lf 11141390386) (lf 5302214671) (lf 5302214671)) (node (lf 136905641074869) (lf 135253218934798) (lf 136905641074869) (lf 136905641074869)) (node (lf 6862891436130552741904) (lf 16510402642) (lf 6862891436130552741904) (lf 6862891436130552741904)))) (node (node (node (lf 221195) (lf 7822203197156533583896) (lf 221195) (lf 221195)) (node (lf 3825541145) (lf 8855364996966898057270) (lf 3825541145) (lf 3825541145)) (node (lf 51133398278219) (lf 639585919380340744) (lf 51133398278219) (lf 51133398278219)) (node (lf 3219847) (lf 90165456699418) (lf 3219847) (lf 3219847))) (node (node (lf 47830836371463) (lf 6862963500321660567580) (lf 47830836371463) (lf 47830836371463)) (node (lf 17114325179) (lf 141303082745889) (lf 17114325179) (lf 17114325179)) (node (lf 761937) (lf 1098953083654389768) (lf 761937) (lf 761937)) (node (lf 3244331) (lf 1098968476816916516) (lf 3244331) (lf 3244331))) (node (node (lf 1319065) (lf 8855274911780210950174) (lf 1319065) (lf 1319065)) (node (lf 119310502125705) (lf 17248337942) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104127639757) (lf 738668406630465550) (lf 139104127639757) (lf 139104127639757)) (node (lf 3514795) (lf 135253084110898) (lf 3514795) (lf 3514795))) (node (node (lf 4228243471) (lf 9150422824656682041388) (lf 4228243471) (lf 4228243471)) (node (lf 5436465169) (lf 10805198898) (lf 5436465169) (lf 5436465169)) (node (lf 140204310421719) (lf 107756703137814) (lf 140204310421719) (lf 140204310421719)) (node (lf 6862999522521609830416) (lf 1126035162611531884) (lf 6862999522521609830416) (lf 6862999522521609830416)))) (node (node (node (lf 112160656195725) (lf 7822239225953552613400) (lf 112160656195725) (lf 112160656195725)) (node (lf 67624059232283) (lf 9371873833230728282170) (lf 67624059232283) (lf 67624059232283)) (node (lf 138003676356811) (lf 909801896485797896) (lf 138003676356811) (lf 138003676356811)) (node (lf 3211529) (lf 111055640870938) (lf 3211529) (lf 3211529))) (node (node (lf 32437673631771) (lf 8043618171436002656284) (lf 32437673631771) (lf 32437673631771)) (node (lf 96718788214909369626001440) (lf 141300532838408) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105561) (lf 76969169600524) (lf 2105561) (lf 2105561)) (node (lf 3359035) (lf 1107996570014007332) (lf 3359035) (lf 3359035))) (node (node (lf 100617059377319) (lf 8043735266125826129950) (lf 100617059377319) (lf 100617059377319)) (node (lf 129207314784459) (lf 11141128218) (lf 129207314784459) (lf 129207314784459)) (node (lf 1040497) (lf 8707601871202370748430) (lf 1040497) (lf 1040497)) (node (lf 3309941) (lf 137447141425202) (lf 3309941) (lf 3309941))) (node (node (lf 7583703081) (lf 9372026947921477763116) (lf 7583703081) (lf 7583703081)) (node (lf 16174948497) (lf 1157562556342026308) (lf 16174948497) (lf 16174948497)) (node (lf 2056315) (lf 135250936365078) (lf 2056315) (lf 2056315)) (lf 6420169582758764707864)))) (node (node (node (node (lf 1006706695) (lf 9150296712871999160344) (lf 1006706695) (lf 1006706695)) (node (lf 64325524299827) (lf 8855392014166615818286) (lf 64325524299827) (lf 64325524299827)) (node (lf 1098999269854716100) (lf 17248993362) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 68727732084797) (lf 909834881834975254) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 26939175854089) (lf 7896134288639582126104) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094074909) (lf 9371927886321861476428) (lf 4094074909) (lf 4094074909)) (node (lf 16980353243) (lf 1098969577671262216) (lf 16980353243) (lf 16980353243)) (node (lf 3522841) (lf 1062960569982205978) (lf 3522841) (lf 3522841))) (node (node (lf 12684861581) (lf 6862945487022662680606) (lf 12684861581) (lf 12684861581)) (node (lf 11953868503918762827780) (lf 88520081686540) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16711983273) (lf 91268861018124) (lf 16711983273) (lf 16711983273)) (node (lf 3244363) (lf 1098986072358944836) (lf 3244363) (lf 3244363))) (node (node (lf 6789194545579406164104) (lf 9371765736944066543656) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 121509793849485) (lf 1157532867380150308) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007157) (lf 1125977980355887118) (lf 2007157) (lf 2007157)) (node (lf 3473789) (lf 1126007667170099268) (lf 3473789) (lf 3473789)))) (node (node (node (lf 92369178460297) (lf 9297915701458217795608) (lf 92369178460297) (lf 92369178460297)) (node (lf 135802505322663) (lf 8855355988668131672116) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973286937) (lf 7231754255613330292744) (lf 5973286937) (lf 5973286937)) (node (lf 2105473) (lf 134148203888662) (lf 2105473) (lf 2105473))) (node (node (lf 1745053) (lf 7600770212876601507868) (lf 1745053) (lf 1745053)) (node (lf 4228341807) (lf 9371927890719907987540) (lf 4228341807) (lf 4228341807)) (node (lf 14967070927) (lf 1107993269600026632) (lf 14967070927) (lf 14967070927)) (node (lf 3522847) (lf 108862792564772) (lf 3522847) (lf 3522847))) (node (node (lf 104464343359630) (lf 9371729702649489375262) (lf 104464343359630) (lf 104464343359630)) (node (lf 14362984647) (lf 88520215904270) (lf 14362984647) (lf 14362984647)) (node (lf 1941613) (lf 1108015260101345292) (lf 1941613) (lf 1941613)) (node (lf 3424597) (lf 16510140498) (lf 3424597) (lf 3424597))) (node (node (lf 130304007577741) (lf 9372026945722454507560) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858300559) (lf 11141390418) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298276040563618513108) (lf 9002920913168100835342) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 9297861653864642740240) (lf 135256306401396) (lf 9297861653864642740240) (lf 9297861653864642740240)))) (node (node (node (lf 15944059559941) (lf 9297942723055982067736) (lf 15944059559941) (lf 15944059559941)) (node (lf 12416639145) (lf 9372026953419035902006) (lf 12416639145) (lf 12416639145)) (node (lf 51133398212635) (lf 738665108095549448) (lf 51133398212635) (lf 51133398212635)) (node (lf 3285391) (lf 1125990074983677978) (lf 3285391) (lf 3285391))) (node (node (lf 10256777031044749778950) (lf 9371720694350722990108) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12819226783) (lf 725156514947497992) (lf 12819226783) (lf 12819226783)) (node (lf 1056849) (lf 9224470989938833129480) (lf 1056849) (lf 1056849)) (node (lf 3457325) (lf 7453367401470543560740) (lf 3457325) (lf 3457325))) (node (node (lf 1315079681447624741) (lf 7527172388865490616350) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 13490495625) (lf 111061479538710) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091597) (lf 108861180821518) (lf 139104396091597) (lf 139104396091597)) (node (lf 3309933) (lf 129755660517426) (lf 3309933) (lf 3309933))) (node (node (lf 105015105872015) (lf 8855355984270085161004) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965257) (lf 141303619682354) (lf 7583965257) (lf 7583965257)) (node (lf 1144050661371822262) (lf 129749620047894) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 8043618164838932889616))) (node (node (node (lf 1171471) (lf 9297978751853001097240) (lf 1171471) (lf 1171471)) (node (lf 8254873651) (lf 9298140900131284402234) (lf 8254873651) (lf 8254873651)) (node (lf 1126021967399051466) (lf 1125974681820807176) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3211535) (lf 16509190170) (lf 3211535) (lf 3211535))) (node (node (lf 50031738724379) (lf 9371783744745506291740) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564833) (lf 1157554855733985288) (lf 1564833) (lf 1564833)) (node (lf 9445732885817342951584) (lf 76971317084172) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408193) (lf 135250936741924) (lf 3408193) (lf 3408193))) (node (node (lf 1384489) (lf 9298140884738121613342) (lf 1384489) (lf 1384489)) (node (lf 128657491853515) (lf 107760797122586) (lf 128657491853515) (lf 128657491853515)) (node (lf 8523751471) (lf 91268994973710) (lf 8523751471) (lf 8523751471)) (node (lf 3408249) (lf 135256305729586) (lf 3408249) (lf 3408249))) (node (node (lf 11879702673) (lf 8855256906177794457646) (lf 11879702673) (lf 11879702673)) (node (lf 185823505580115) (lf 141303083483244) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827243499579) (lf 13288914966) (lf 69827243499579) (lf 69827243499579)) (lf 7379400274593406222360)))) (node (node (node (node (lf 1122313) (lf 6420223625954293252120) (lf 1122313) (lf 1122313)) (node (lf 11363716799950966136882) (lf 9371927869829187059758) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 135804653068487) (lf 141303754883180) (lf 135804653068487) (lf 135804653068487)) (node (lf 114852675792886373586534460) (lf 111063962566678) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 82209907429036952849072136) (lf 9371873814539030609944) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107741) (lf 9298276018015710412876) (lf 8389107741) (lf 8389107741)) (node (lf 14832803997) (lf 108860778364936) (lf 14832803997) (lf 14832803997)) (node (lf 3293467) (lf 129749620506650) (lf 3293467) (lf 3293467))) (node (node (lf 17044242358287) (lf 8043537107742221467678) (lf 17044242358287) (lf 17044242358287)) (node (lf 117111747322053) (lf 108862456823820) (lf 117111747322053) (lf 117111747322053)) (node (lf 16174882985) (lf 882782497342373900) (lf 16174882985) (lf 16174882985)) (node (lf 3391821) (lf 13288915026) (lf 3391821) (lf 3391821))) (node (node (lf 163830319906826) (lf 9371783751342576058408) (lf 163830319906826) (lf 163830319906826)) (node (lf 130305886822541) (lf 141298250694692) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727329169461) (lf 8707745986390446866446) (lf 68727329169461) (lf 68727329169461)) (node (lf 3383707) (lf 1126035159927177284) (lf 3383707) (lf 3383707)))) (node (node (node (lf 900812294652559497) (lf 6862963498122637312024) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 135252682399910) (lf 9372026952319524274228) (lf 135252682399910) (lf 135252682399910)) (node (lf 16711885015) (lf 9224002615577585745928) (lf 16711885015) (lf 16711885015)) (node (lf 1056881) (lf 135255768793110) (lf 1056881) (lf 1056881))) (node (node (lf 14295670937) (lf 8855148809891132719132) (lf 14295670937) (lf 14295670937)) (node (lf 4228309023) (lf 9372081014206750490710) (lf 4228309023) (lf 4228309023)) (node (lf 17114587351) (lf 1062958372838277128) (lf 17114587351) (lf 17114587351)) (node (lf 3309861) (lf 1098969579550310436) (lf 3309861) (lf 3309861))) (node (node (lf 999903581619609742) (lf 6863008537417445982238) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12101460473106039078920) (lf 108862456840206) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 68726792233005) (lf 91268994744334) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391835) (lf 1126029660355772524) (lf 3391835) (lf 3391835))) (node (node (lf 846773498580074636) (lf 9371729710346070769708) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609439694991) (lf 17248993446) (lf 122609439694991) (lf 122609439694991)) (node (lf 9298262528114529304756) (lf 1125977980356149262) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 8043492064049366286352) (lf 135253486878794) (lf 8043492064049366286352) (lf 8043492064049366286352)))) (node (node (node (lf 42334217805837) (lf 7600869289869380583448) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622745) (lf 7896107285733515526202) (lf 12416622745) (lf 12416622745)) (node (lf 52232909840411) (lf 1098953083653898248) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 111061815083034) (lf 3350935) (lf 3350935))) (node (node (lf 10330428900450345598984) (lf 8043591149838238384156) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516157) (lf 88519813054472) (lf 516157) (lf 516157)) (node (lf 1827025) (lf 7231763265011608305676) (lf 1827025) (lf 1827025)) (node (lf 3277107) (lf 108862657675300) (lf 3277107) (lf 3277107))) (node (node (lf 99517413531813) (lf 9150485867354883948574) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 141303619682326) (lf 1663051) (lf 1663051)) (node (lf 139104127590573) (lf 1098956382188814350) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342703) (lf 111056177938482) (lf 3342703) (lf 3342703))) (node (node (lf 104465417232526) (lf 8855364991469339918380) (lf 104465417232526) (lf 104465417232526)) (node (lf 14027448521) (lf 108864805544004) (lf 14027448521) (lf 14027448521)) (node (lf 2039929) (lf 91270471254038) (lf 2039929) (lf 2039929)) (lf 9371864802941729341456))) (node (node (node (lf 43433863553039) (lf 7896044216647034552344) (lf 43433863553039) (lf 43433863553039)) (node (lf 12752224443) (lf 9372026955618059157562) (lf 12752224443) (lf 12752224443)) (node (lf 6241869909) (lf 891802895299936264) (lf 6241869909) (lf 6241869909)) (node (lf 3375377) (lf 107757643005978) (lf 3375377) (lf 3375377))) (node (node (lf 10404224882845128286218) (lf 8043708243428550230044) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1548449) (lf 1125988426656464904) (lf 1548449) (lf 1548449)) (node (lf 16242262244) (lf 747687707492515852) (lf 16242262244) (lf 16242262244)) (node (lf 3522881) (lf 9224434976534976888868) (lf 3522881) (lf 3522881))) (node (node (lf 97318121824421) (lf 9372080983420424912926) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928551710789) (lf 10805198874) (lf 59928551710789) (lf 59928551710789)) (node (lf 647215) (lf 91268995235854) (lf 647215) (lf 647215)) (node (lf 3506553) (lf 1062958376864809028) (lf 3506553) (lf 3506553))) (node (node (lf 16174686381) (lf 8855274920576303972398) (lf 16174686381) (lf 16174686381)) (node (lf 51132995625029) (lf 17248993478) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204713140467) (lf 134151559610390) (lf 140204713140467) (lf 140204713140467)) (lf 6346391613663047041048))))) (node (node (node (node (node (lf 141837671120900) (lf 7379409281792660979736) (lf 141837671120900) (lf 141837671120900)) (node (lf 168228903354419) (lf 8043699246124900122670) (lf 168228903354419) (lf 168228903354419)) (node (lf 12544308438262711230532) (lf 1062960573539254346) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9372081034555501134010) (lf 111055640870934) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 113811198828687) (lf 9371783742546483036184) (lf 113811198828687) (lf 113811198828687)) (node (lf 16778772667) (lf 9298086866831360507980) (lf 16778772667) (lf 16778772667)) (node (lf 8389369941) (lf 9224110701968642834440) (lf 8389369941) (lf 8389369941)) (node (lf 3522833) (lf 111063962566682) (lf 3522833) (lf 3522833))) (node (node (lf 33537051025421) (lf 9298140883638609985564) (lf 33537051025421) (lf 33537051025421)) (node (lf 1450145) (lf 76974471200780) (lf 1450145) (lf 1450145)) (node (lf 16443613413) (lf 8707601870102859120652) (lf 16443613413) (lf 16443613413)) (node (lf 3260741) (lf 11140743218) (lf 3260741) (lf 3260741))) (node (node (lf 101716168335497) (lf 7600869298665473605672) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344237589254090412032012) (lf 141303619682330) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584194609) (lf 882783596854001678) (lf 7584194609) (lf 7584194609)) (node (lf 3277179) (lf 8707773037675025088580) (lf 3277179) (lf 3277179)))) (node (node (node (lf 22541666230281) (lf 7527028270378879615000) (lf 22541666230281) (lf 22541666230281)) (node (lf 1098981675520925860) (lf 9372080992216517935150) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973401685) (lf 1157562559563251828) (lf 5973401685) (lf 5973401685)) (node (lf 9445872510601273245884) (lf 137452242026518) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 7674638256168252850316) (lf 6346391615862070296604) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685058205) (lf 9371927887421373104206) (lf 12685058205) (lf 12685058205)) (node (lf 6376087639) (lf 135249057431560) (lf 6376087639) (lf 6376087639)) (node (lf 3473693) (lf 135255768793114) (lf 3473693) (lf 3473693))) (node (node (lf 52231030431771) (lf 9297933719155262193694) (lf 52231030431771) (lf 52231030431771)) (node (lf 125358017413317) (lf 1157559254048997388) (lf 125358017413317) (lf 125358017413317)) (node (lf 136354744303784) (lf 8707745985290935238668) (lf 136354744303784) (lf 136354744303784)) (node (lf 3162451) (lf 111061815148618) (lf 3162451) (lf 3162451))) (node (node (lf 3020201997) (lf 8043681228427855724584) (lf 3020201997) (lf 3020201997)) (node (lf 8707854109071898083468) (lf 141303754293284) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104933028069) (lf 108861181280270) (lf 139104933028069) (lf 139104933028069)) (node (lf 5829873768000938803216) (lf 1126010970805583946) (lf 5829873768000938803216) (lf 5829873768000938803216)))) (node (node (node (lf 1812062219) (lf 7379481339386699038744) (lf 1812062219) (lf 1812062219)) (node (lf 3825639465) (lf 8043681236124437119030) (lf 3825639465) (lf 3825639465)) (node (lf 14564270233) (lf 7231763262812585050120) (lf 14564270233) (lf 14564270233)) (node (lf 3162371) (lf 882795691481792538) (lf 3162371) (lf 3162371))) (node (node (lf 30238247673863) (lf 6862945485923151052828) (lf 30238247673863) (lf 30238247673863)) (node (lf 12819325111) (lf 9372081028500401651824) (lf 12819325111) (lf 12819325111)) (node (lf 778329) (lf 8707773004689676255240) (lf 778329) (lf 778329)) (node (lf 3506473) (lf 909817289648783396) (lf 3506473) (lf 3506473))) (node (node (lf 270353) (lf 7822257243650597011486) (lf 270353) (lf 270353)) (node (lf 14027399367) (lf 10804740118) (lf 14027399367) (lf 14027399367)) (node (lf 139104396091627) (lf 78070828679182) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440993) (lf 909834881834975282) (lf 3440993) (lf 3440993))) (node (node (lf 8707709976289488437388) (lf 7896044227642150830124) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 999913480378695822) (lf 17248600114) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 140204444672215) (lf 90162369609750) (lf 140204444672215) (lf 140204444672215)) (node (lf 8043555114444149587984) (lf 1108019662308671562) (lf 8043555114444149587984) (lf 8043555114444149587984)))) (node (node (node (lf 112711552868493) (lf 7379517368183718068248) (lf 112711552868493) (lf 112711552868493)) (node (lf 1531963) (lf 8043708259921224646714) (lf 1531963) (lf 1531963)) (node (lf 67626072629275) (lf 74770146344968) (lf 67626072629275) (lf 67626072629275)) (node (lf 3547567) (lf 137450094542874) (lf 3547567) (lf 3547567))) (node (node (lf 14563877001) (lf 7527109337371195686940) (lf 14563877001) (lf 14563877001)) (node (lf 1056829) (lf 1157532865501102088) (lf 1056829) (lf 1056829)) (node (lf 2105565) (lf 1107963583054069772) (lf 2105565) (lf 2105565)) (node (lf 3359031) (lf 909817290185850916) (lf 3359031) (lf 3359031))) (node (node (lf 125355869667493) (lf 8043708244528061857822) (lf 125355869667493) (lf 125355869667493)) (node (lf 1486237360290619402) (lf 141298250317850) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 9298240007368015970476) (lf 891802895702589454) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3482023) (lf 129749620506674) (lf 3482023) (lf 3482023))) (node (node (lf 3288702993) (lf 8855419034664868462636) (lf 3288702993) (lf 3288702993)) (node (lf 14027432081) (lf 1157559257807093828) (lf 14027432081) (lf 14027432081)) (node (lf 16712130777) (lf 90165456699414) (lf 16712130777) (lf 16712130777)) (lf 9372080975723843518480)))) (node (node (node (node (lf 2483134469) (lf 7895918115857467949080) (lf 2483134469) (lf 2483134469)) (node (lf 31339638579237) (lf 8855364992568851546158) (lf 31339638579237) (lf 31339638579237)) (node (lf 14832804037) (lf 1157562556744679498) (lf 14832804037) (lf 14832804037)) (node (lf 9372076526007534436538) (lf 16509190166) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 113261375897743) (lf 9298059816646293913624) (lf 113261375897743) (lf 113261375897743)) (node (lf 4094124061) (lf 9298122895628379537484) (lf 4094124061) (lf 4094124061)) (node (lf 8389369885) (lf 909818393321357320) (lf 8389369885) (lf 8389369885)) (node (lf 3424537) (lf 16510402586) (lf 3424537) (lf 3424537))) (node (node (lf 10478164998020239958042) (lf 6420223629252828135454) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1613893) (lf 1157515273583230988) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 882796795825520652) (lf 16443547813) (lf 16443547813)) (node (lf 3457353) (lf 909834888009039940) (lf 3457353) (lf 3457353))) (node (node (lf 12416524453) (lf 7822239234749645635624) (lf 12416524453) (lf 12416524453)) (node (lf 130305886871749) (lf 141304022384666) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846332147) (lf 1062927584633176078) (lf 16846332147) (lf 16846332147)) (node (lf 3391869) (lf 1062957271447388228) (lf 3391869) (lf 3391869)))) (node (node (node (lf 110511187435657) (lf 8043537104443686584344) (lf 110511187435657) (lf 110511187435657)) (node (lf 11437260579666835947542) (lf 7822320306140008218676) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 8120901717) (lf 630578716367486984) (lf 8120901717) (lf 8120901717)) (node (lf 14093889002893577273406) (lf 135253486813206) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1482905) (lf 6862900449926877265948) (lf 1482905) (lf 1482905)) (node (lf 16980091037) (lf 9372062995410194464846) (lf 16980091037) (lf 16980091037)) (node (lf 6376054815) (lf 882780299258789896) (lf 6376054815) (lf 6376054815)) (node (lf 3408159) (lf 137455463251994) (lf 3408159) (lf 3408159))) (node (node (lf 86441664369572614550798358) (lf 8043564129339985739806) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 117661570236615) (lf 91270270795790) (lf 117661570236615) (lf 117661570236615)) (node (lf 15906726091) (lf 135253218918412) (lf 15906726091) (lf 15906726091)) (node (lf 3293523) (lf 1126010968658100298) (lf 3293523) (lf 3293523))) (node (node (lf 59926403915789) (lf 7896161319033439420456) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989263) (lf 107763280912452) (lf 6375989263) (lf 6375989263)) (node (lf 139104664461525) (lf 1126008768024231950) (lf 139104664461525) (lf 139104664461525)) (node (lf 7895909104260166680592) (lf 137452242026578) (lf 7895909104260166680592) (lf 7895909104260166680592)))) (node (node (node (lf 5033385995) (lf 7895990173451506008088) (lf 5033385995) (lf 5033385995)) (node (lf 8120639529) (lf 9371900852629469298742) (lf 8120639529) (lf 8120639529)) (node (lf 67626206978131) (lf 8707502788712033533960) (lf 67626206978131) (lf 67626206978131)) (node (lf 3227907) (lf 1062939679260966938) (lf 3227907) (lf 3227907))) (node (node (lf 47832447049751) (lf 7527046286976412385308) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292335) (lf 141303619682337) (lf 12819292335) (lf 12819292335)) (node (lf 1056861) (lf 135249057693704) (lf 1056861) (lf 1056861)) (node (lf 3260715) (lf 135250936479780) (lf 3260715) (lf 3260715))) (node (node (lf 1319057) (lf 9150422816960100646942) (lf 1319057) (lf 1319057)) (node (lf 13490512009) (lf 10804936726) (lf 13490512009) (lf 13490512009)) (node (lf 139104127639725) (lf 91268994777102) (lf 139104127639725) (lf 139104127639725)) (node (lf 3539297) (lf 1126007667169984562) (lf 3539297) (lf 3539297))) (node (node (lf 516143) (lf 9371783753541599313964) (lf 516143) (lf 516143)) (node (lf 5436448841) (lf 17247649842) (lf 5436448841) (lf 5436448841)) (node (lf 135805995245751) (lf 13287768086) (lf 135805995245751) (lf 135805995245751)) (lf 9371765723749927010320))) (node (node (node (lf 112161729937549) (lf 7896026202248525037592) (lf 112161729937549) (lf 112161729937549)) (node (lf 4228341811) (lf 8043735281518988918842) (lf 4228341811) (lf 4228341811)) (node (lf 1126021967399051466) (lf 74772293828616) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3244301) (lf 5503336474) (lf 3244301) (lf 3244301))) (node (node (lf 50029859676187) (lf 8855274910680699322396) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564861) (lf 909801896485855240) (lf 1564861) (lf 1564861)) (node (lf 1777825) (lf 882782497342177292) (lf 1777825) (lf 1777825)) (node (lf 3391803) (lf 9224281854147646013476) (lf 3391803) (lf 3391803))) (node (node (lf 11678318759) (lf 8043744273325080887326) (lf 11678318759) (lf 11678318759)) (node (lf 129207314800843) (lf 10804936730) (lf 129207314800843) (lf 129207314800843)) (node (lf 925775) (lf 9002749776382260445198) (lf 925775) (lf 925775)) (node (lf 3342709) (lf 1099008059235991602) (lf 3342709) (lf 3342709))) (node (node (lf 7583703057) (lf 9372080991117006307372) (lf 7583703057) (lf 7583703057)) (node (lf 50033618231379) (lf 111063963279434) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827377979483) (lf 1125990074983677974) (lf 69827377979483) (lf 69827377979483)) (lf 6641530511643681980440)))) (node (node (node (node (lf 1543577607) (lf 9297870665461944008728) (lf 1543577607) (lf 1543577607)) (node (lf 64324987412517) (lf 9371900848231422787630) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 137449758998610) (lf 1761367) (lf 1761367)) (node (lf 68727329366077) (lf 107757643005974) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 44531361898505) (lf 8043708241229526974488) (lf 44531361898505) (lf 44531361898505)) (node (lf 8389107765) (lf 9150666036628746534988) (lf 8389107765) (lf 8389107765)) (node (lf 14832853149) (lf 135251071401992) (lf 14832853149) (lf 14832853149)) (node (lf 3195163) (lf 1098989367538040858) (lf 3195163) (lf 3195163))) (node (node (lf 14832345229) (lf 7379454321087469649950) (lf 14832345229) (lf 14832345229)) (node (lf 1459208065542299652) (lf 141296639819788) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 15369576617) (lf 1098969577939697676) (lf 15369576617) (lf 15369576617)) (node (lf 3260747) (lf 135253084913732) (lf 3260747) (lf 3260747))) (node (node (lf 3959808045) (lf 7379535391378320605224) (lf 3959808045) (lf 3959808045)) (node (lf 130305886871693) (lf 141300533067812) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727597867093) (lf 891820487888896014) (lf 68727597867093) (lf 68727597867093)) (node (lf 3506557) (lf 9003074065242245660740) (lf 3506557) (lf 3506557)))) (node (node (node (lf 109961364504713) (lf 9371702677753190219800) (lf 109961364504713) (lf 109961364504713)) (node (lf 104465954168998) (lf 9371864822732938641460) (lf 104465954168998) (lf 104465954168998)) (node (lf 8120901657) (lf 891789701160206344) (lf 8120901657) (lf 8120901657)) (node (lf 1056895) (lf 16509452310) (lf 1056895) (lf 1056895))) (node (node (lf 1745077) (lf 7822131141761518780444) (lf 1745077) (lf 1745077)) (node (lf 4228341791) (lf 9298239993616737894484) (lf 4228341791) (lf 4228341791)) (node (lf 17114587355) (lf 9224254817156718952456) (lf 17114587355) (lf 17114587355)) (node (lf 3178789) (lf 909818395200405540) (lf 3178789) (lf 3178789))) (node (node (lf 122056529404046) (lf 6862999530218191224862) (lf 122056529404046) (lf 122056529404046)) (node (lf 1646665) (lf 78073983025166) (lf 1646665) (lf 1646665)) (node (lf 68727060930637) (lf 1108019658147921932) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539285) (lf 137450094542930) (lf 3539285) (lf 3539285))) (node (node (lf 103915460010125) (lf 7600842279266732589100) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858267791) (lf 17248338002) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298276040563618513076) (lf 1062927584633438222) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 9371648630159615164432) (lf 1126034060549767284) (lf 9371648630159615164432) (lf 9371648630159615164432)))) (node (node (node (lf 24740957921293) (lf 9371729699350954491928) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639129) (lf 9372062982216054931510) (lf 12416639129) (lf 12416639129)) (node (lf 67626206978075) (lf 91268592091144) (lf 67626206978075) (lf 67626206978075)) (node (lf 3293443) (lf 11140481050) (lf 3293443) (lf 3293443))) (node (node (lf 10256777044238889312262) (lf 6862972507520915324956) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 17114325167) (lf 1157502079175065608) (lf 17114325167) (lf 17114325167)) (node (lf 106390194915959185433296928) (lf 639588114377064460) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3506477) (lf 882795692421578788) (lf 3506477) (lf 3506477))) (node (node (lf 1315075283132653572) (lf 7600959365160463040542) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 14027399305) (lf 10805198870) (lf 14027399305) (lf 14027399305)) (node (lf 139104396091565) (lf 909805195020681230) (lf 139104396091565) (lf 139104396091565)) (node (lf 3342701) (lf 134153707094066) (lf 3342701) (lf 3342701))) (node (node (lf 855780697969049742) (lf 9150503889449974857772) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436416017) (lf 17248993330) (lf 5436416017) (lf 5436416017)) (node (lf 1117028513516011702) (lf 134148203429910) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 8855274904083629555728))) (node (node (node (lf 17043571204103) (lf 9371765728147973521432) (lf 17043571204103) (lf 17043571204103)) (node (lf 67623924949019) (lf 9371927876426256826426) (lf 67623924949019) (lf 67623924949019)) (node (lf 137453719216330) (lf 747687707224080392) (lf 137453719216330) (lf 137453719216330)) (node (lf 3244303) (lf 137447141163034) (lf 3244303) (lf 3244303))) (node (node (lf 32437673615371) (lf 8043681221830785957916) (lf 32437673615371) (lf 32437673615371)) (node (lf 2105535) (lf 1098966828892192776) (lf 2105535) (lf 2105535)) (node (lf 1925349) (lf 1062926485121351692) (lf 1925349) (lf 1925349)) (node (lf 3440961) (lf 1125990074984054820) (lf 3440961) (lf 3440961))) (node (node (lf 26940786647049) (lf 9371927861033094037534) (lf 26940786647049) (lf 26940786647049)) (node (lf 128657491869899) (lf 141300398063642) (lf 128657491869899) (lf 128657491869899)) (node (lf 7583948847) (lf 882796795959738382) (lf 7583948847) (lf 7583948847)) (node (lf 3424633) (lf 137455463252018) (lf 3424633) (lf 3424633))) (node (node (lf 16174686383) (lf 7600896323561772761134) (lf 16174686383) (lf 16174686383)) (node (lf 185823505596499) (lf 134153707462772) (lf 185823505596499) (lf 185823505596499)) (node (lf 1702429936701104186) (lf 111061815083030) (lf 1702429936701104186) (lf 1702429936701104186)) (lf 7600761203478323494936)))) (node (node (node (node (lf 13745036271623) (lf 6641584554839210524696) (lf 13745036271623) (lf 13745036271623)) (node (lf 11363716799950966136868) (lf 9150666020136072118318) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135254830153943) (lf 1126029660020228204) (lf 135254830153943) (lf 135254830153943)) (node (lf 139105067245805) (lf 13288226838) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 82209907429036952849055752) (lf 7896161310237346398232) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685107381) (lf 9372062994310682837068) (lf 12685107381) (lf 12685107381)) (node (lf 16980353229) (lf 909801896485994504) (lf 16980353229) (lf 16980353229)) (node (lf 3326235) (lf 134148203888666) (lf 3326235) (lf 3326235))) (node (node (lf 34636696870935) (lf 9150341752166807830558) (lf 34636696870935) (lf 34636696870935)) (node (lf 125907840344261) (lf 141300532871180) (lf 125907840344261) (lf 125907840344261)) (node (lf 16711753897) (lf 108861046800396) (lf 16711753897) (lf 16711753897)) (node (lf 3457357) (lf 129755660992620) (lf 3457357) (lf 3457357))) (node (node (lf 163831125213194) (lf 7527172394363048755240) (lf 163831125213194) (lf 163831125213194)) (node (lf 130306960629901) (lf 1157554857613033508) (lf 130306960629901) (lf 130306960629901)) (node (lf 1675405039931916340) (lf 9002893891570336563214) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3506559) (lf 111063962632266) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1006739467) (lf 8043555118842196099096) (lf 1006739467) (lf 1006739467)) (node (lf 1515577) (lf 8043618185729653817398) (lf 1515577) (lf 1515577)) (node (lf 14564384921) (lf 639585915622244360) (lf 14564384921) (lf 14564384921)) (node (lf 2105599) (lf 1126029657402867734) (lf 2105599) (lf 2105599))) (node (node (lf 14295670941) (lf 9150296715071022415900) (lf 14295670941) (lf 14295670941)) (node (lf 8523341879) (lf 9298239996915272777818) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 1098987169857306632) (lf 14967038111) (lf 14967038111)) (node (lf 3326245) (lf 135251071631396) (lf 3326245) (lf 3326245))) (node (node (lf 1318945) (lf 8043600158137004769310) (lf 1318945) (lf 1318945)) (node (lf 114912455614661) (lf 141300532887566) (lf 114912455614661) (lf 114912455614661)) (node (lf 1639378441600868428) (lf 78068681195534) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3539291) (lf 135256306139252) (lf 3539291) (lf 3539291))) (node (node (lf 1062952877965025444) (lf 9150395803058917769260) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 122609439662223) (lf 141304022745210) (lf 122609439662223) (lf 122609439662223)) (node (lf 9298276040562678857908) (lf 9003074035555431710734) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 9297870661063897497616) (lf 1126010965704982602) (lf 9297870661063897497616) (lf 9297870661063897497616)))) (node (node (node (lf 80999653353768227677749252) (lf 7896017195049270280216) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16711622837) (lf 8043681238323460374586) (lf 16711622837) (lf 16711622837)) (node (lf 67626341195803) (lf 135249057202184) (lf 67626341195803) (lf 67626341195803)) (node (lf 3416479) (lf 11140743194) (lf 3416479) (lf 3416479))) (node (node (lf 10330573028833030774806) (lf 6863008536317934354460) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 516153) (lf 738678858701897736) (lf 516153) (lf 516153)) (node (lf 2105567) (lf 891790800940285964) (lf 2105567) (lf 2105567)) (node (lf 3309875) (lf 1062958374717325348) (lf 3309875) (lf 3309875))) (node (node (lf 125905692598437) (lf 9298059819944828796958) (lf 125905692598437) (lf 125905692598437)) (node (lf 50033081294923) (lf 16510099478) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104127393965) (lf 135249459888142) (lf 139104127393965) (lf 139104127393965)) (node (lf 3375473) (lf 1062960569982206002) (lf 3375473) (lf 3375473))) (node (node (lf 855780697969049742) (lf 9298086849239174463532) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948559) (lf 1157536168062566468) (lf 16174948559) (lf 16174948559)) (node (lf 13872528070710125068344) (lf 90163309215766) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 8855419019271705673744))) (node (node (node (lf 43432789794823) (lf 8043618169236979400728) (lf 43432789794823) (lf 43432789794823)) (node (lf 137451705696443) (lf 9372080998813587701818) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869901) (lf 7453223270889304653832) (lf 6241869901) (lf 6241869901)) (node (lf 3408145) (lf 1062957271447273498) (lf 3408145) (lf 3408145))) (node (node (lf 10404368998033204142090) (lf 8043735265026314502172) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 2105533) (lf 1157562552315494408) (lf 2105533) (lf 2105533)) (node (lf 1941733) (lf 738667308058443788) (lf 1941733) (lf 1941733)) (node (lf 3547567) (lf 1126035157779693604) (lf 3547567) (lf 3547567))) (node (node (lf 101716168335525) (lf 6641611585233067819048) (lf 101716168335525) (lf 101716168335525)) (node (lf 42336231399437) (lf 17247649818) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523472943) (lf 1062940781054885902) (lf 8523472943) (lf 8523472943)) (node (lf 3539321) (lf 1098987173883838532) (lf 3539321) (lf 3539321))) (node (node (lf 11879653521) (lf 9150422825756193669166) (lf 11879653521) (lf 11879653521)) (node (lf 64327135158341) (lf 137452242083962) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204713140459) (lf 16510140438) (lf 140204713140459) (lf 140204713140459)) (lf 6420178589958019465240))))))
set_option maxRecDepth 524288 in
private def p30948 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfe482e8cff1a0a09dc843c46521070fd4833c1030e561a663b88698a0bb419c13c905c8c0300740108897023a00940058009001a02440a3809700460c8483f88070ff6025430082f705de0ac408290830a3a147c40988150c7a02dc40682e300d6165483842e3885e122420387330e6a197c33087750d4a178c17181129a0f0bdc177840f0826341c311829d102d420e082880101820a542208d0700d601b48418499082a147c2d18815102e415e12590348c0300740108897020a421c82b829f0c01415e2f69056a1132e545c9830ca10f0084012880700461fec048800d0016421c060806b00da07e418e8b9517263b0c186827705422012843c5ed20ce06dc82bc2830c0309e440245658a060ca2190c105023a00940108023012e051c03a800d0012002c300832105e20be418290650aca1fec403825b10020a54842817f20ae3402842c801052a041468790579a0e03022b2c30105f2097413082570aca05940b88cfc8acb06f40b4850b03850c863008105023a00940108023012a025c0a3800d0012002c00e88970aca0bbc17b907f0ff6201c82b87fd0642415614c80b7101a122408986a50d4e198433187350daa06c482a82270a3e165440a9077885e101a82ac161044a060c29a8d0f0656147482a88130a72205a82bc603023a41fc4038801052a0bdc17781050182341c82b505383063402683c40f063a104c404848d02261a9c331871f071614d431388170a6e14744094b118826089a2b2c105023a01d483f87fb100e2c4468383218ffa419c6808d0b01820c8418e851d0ac92c4683f8807020a414c400829516220ab440b8639091e044c35486650f2e18642cc8b1b8a3e2052588d053163607e41868b1103062c2a58dc8010c82190c58d8817102a03042cc8413164d415e68081831a1d341e58b829f044642144024b17a0ae2c5c6839077061a05f4842c27319fd41de1398b149a0f09cc6864b1784e62c5a2b2c809102614ec683852d0ac941d6288816aa0a707e4152815d161e2c2c186460383f20a940ae81bc8c0304740128021004602540a38075001a0024005801d20ee1802267c295099d1806048810500da01ac0a38075112e180c83f87fb100e0bdc17982ef020a421483a810510020304300849920a62012842d08302ba41c40df85010aa213f2841c3e30182110424c831d082a145c28f85b709fa157c3128531074141fe821907f015e111c14a893897532ea45d5830ca103053482184ed0619180e082905d051e03d483f87fb100e20440fc84930c06414c06082a520eb057483a9073873a06fa829c441063a414c20a818320e5180e0fc8603054a057483880b7037e14042af851f0b69180e24980c108820c7482984150a2e147c0c185b709fa180c76c507fa08602bc0588447089224e44ac895d049612242cd907d8226087c352907b8ef21b9283cc59109f9225e03a8149112e04d283bc23f05e20be4832827d20b60a3c83787fb04b6095440084cf1005180614a82ef05620a1416386011006205c1209034912f418407a8896a0eb057483890738b1e3b62838c15d054a089a837c28f047e097413082571222244c267c2030566133c10d506d8a5a41ae27f84fca0d30a940fc830ca0bb419482b82a120b9419e282816a912f0bd403a813705aa136c25c84c32086214403e8896a0cb052409a50638a5a13f2830c2f500ea04dc16582d509b6130c821905f90f601f4422505784fa415c09a905d900a03a44a1505b922a098440250598d520bb433286faa0af05240a68804a0ab127c31349ab906a03a44d5505384e63c02828c2c704f9413e1b584fca09b24b407487fea0971a6c824c7590d9d1956081869b0caa1b3c0d0504786c63fb67f6819ea08b142427e40e9829a111c0745043829a03a2820c365207f1c54395503d853a40d281dc7710ced40e63ce86eca06f0de41b250358c72123c176811320671bd4818c7910d4540be17687650ece1be2816c6390c7a1502815c00302061a6c32a871706cd40a639587858ee21e1239cc79d0e711e061fa872f8e5e168432c876c8ea31e043a850238a0a408a813c19d0d9219243a88544a04b19243a8853ea04708940b544cf8dc61b9432f86610dea1a9417684cf02252ac632286410c7e2ac42ba8aaa937719044dd8a0894471914320863f144e288c29b8a0aa0430c2417b81d89fe73fcc1b3464f8c9e001a80fc051203b0d9c7f681a08cbb1974369501b8da2195e00386590cad40661b38fed1fad405e08e810301061a5c33ac7830ce91c563b88714a02b1b340ab86510d711afe32e86bea00b19143209004a0270e4419550119ff61b22807cfe70e4d3f6e0038fdb02b529362bf8575149940362cc85972017082480083f4a0131d0439750078eb21cb2802c38f0ac1400e1fb820b20031cbc3a086de9fff30941ff8be89ffb1b647fdc7810d6d3fe610b82089fef1d6436e4ff586ca3fce00387151fe31dc43274fef80a20d927f0c01302ad26ee32286411fc226ea7f6c6d10e331d0438c4feb86fa0d927f4c7131fcf1e043804fe5814202327f1c31d07413f8632286410a7614f451049bb937614dc4dc4fdf8c8a18fc50c8a1d0ae60d9a7eec0071fb71adc3c086469fb30bfc17b827c9faf01340d04fd5809a1b440d04fd38ee21b327e8c53b0a7a2afa7e7c41707e1) (ReplayFast.packedGroup 6 0xe1c4ac46ed90c20b6416a82d105960bdc15882030292034c0128021004602540a38009110620943f588371046208440e8637051e01f408588290d421a8c26183dd0cd2197c37686f505da0914115883304f611142fa85f109ea20bc24a883491072184101814901a60094010809500ea00244418137898604da441c2d905aa0b4416582b1028e248c444893920be1fb431b828f02161a8c32f86f505da091428f889900fa214a3cac7951121218e0a4813686830d041e1486180ea41923f8c5910ba51fbe13a820a857f0a243f782ad057e0e1c43b88730fe221d415c9056857f1fcc4418865110e221412582bf20691fbe43087ef10be218c241810b0856128a43cc6670e9d1e5631b86968daf05b411b469790ce216c1c38878840701d400e820305e241920ebc17103ad1a2633087768c9b0434251c4d70d461e443a242038292410c26d8136839b128c23e81cd1462080c52244a39466080c5234405950228bc521863b04051006530863b14b6297452f82e788fa0732171d05902150736253840081a7051c04a80230042047417180d300ea0bc483282e70ff6098c40a80010006002c12d880104aa200c31d838701fa1a5c326868901aa10ac3f4823f039a04d42cd80b510190e1e1598202839b008c010811d05c6034c03a82f120ca0b9c3fd8263102a096c40087e905f208fc006800300020a4c14587fd01fa0b6c34b88090c9a1a2406a842b016a20342cd81cc85cf0be411f800d001609741308265114a244448f80bb1236166c21781350526243416d8919039b121430041358c76087c19086e281a70474010801d001600340a380950046009417181cd026a1fa405980d285b7052c25080690231034e00e800b001200340a38097012a008c0108025023a0b8c0e68135100e341c400871d209a01f440582f705de1fa40a587fb0122034c3fe82930a3a204c830905302321274250880d0dae2022069cd0705de0474010801d001600240068147012e0254011802505c6073409a87e90296423440680d3023211ec24b84a109462044404881705ce18e42ce908b0be618643c987950cc2198c39a871f080a118c1c340d3823a008409a801d001600340a38097012a008c01282e3039a423440688071a0e1c74826807d10160f7417b87e90296000c000811700d2202424282e72116099c847881905b618dc11480d30d12193434b80ff09521004407843b097613d2200c42707de135c20090938e8a42463c88732a11f0f7417b82b105a6130440184f50406111431d8814a1170ac40018001100a03f416382cd0d2e200c40c864d048218dc34482ed01aa1bec21384ad0e9719943a584d68e3b0b24845880485cf121468382b1026a00740058009001a051c04b809500460084012811d05c60734001800105ce0a2c40280fd059a0b2434b8819209a193403e868901aa109c25684d70e861d14334865f0f361c74317838708ce40aa846c11d00420074005800d028e0254011802505c6073409a80b50fd1422e15882cf05ae200c40c90858c6e080a683c11d00420074005800d028e0254011802505c6073409a87e90166341a36bc4850a761b5a684c5170655341e08e8021003a002c004800d028e025c04a8023004a0b8c0e681351002201c3fd87e91a0e0a2415582af022a1ff440b906f1012421418e831f101a05ac2ce8d090a3e16fa842cd010a2e05aa83fc425088a110440a880d0496166c2438600a0df122c29e86d783620e2c36b87218e9a1c82683c147012a008408e82e3003a002c004800d004600940e681351002341c3f4814b100e1fec048830d03f208040f987fd10264134149863d00fa202c8309053023211ec24e84a10946203440488170b3a14f40d8861d0daa1d9c3ca50538296045c8295061898215d440c505d8de641563ce879aa0a70f7440084f5084a11142208815101a092c2cd860100de11f4408836908e1341e0058003000218d431f86410c86206440b8815052e1664125821f0dc6197c37a82ed05720afc07e80d30d2e2c5e3c18688961b18d431f86410c86206440b88150586257e14b824b12bb16645864135803a002c0068147012a008c0108025023a0b8c0e68075029204d409b82d105aa0b6483082b109861fb449189390c6e080c4acc0b30fed2226423807d1111225e0b9819484373bdc2318eee84070a2c120820305da225c10d49558f221b8a49cc85700fa2272491c84300fa21aa3fbc84100fa21723f6c7ed00fa1fda0e6c075029a410c21284db09c613b42218447089204dc48b895912ba22c431d80b91272166c12581cd0c021214243895512be0abc1868119056201a44918293161b087c17688978dc61e4437a46018c76133e20387330643197c3ba85de839b07e40f98923209a0a4c10f86e30cbe1bd40e682ec85c704740108023012a051c03a800900160c842f682e3047e0bc417c90650c021fec12d82551002200c267828320b5180617c82f104c241bc141891485c70c8408e80250042008c04a8097028e01d4004800b003a225c83f87fb0c02201c2f6800d0012002c58b82ef20a641545868d011a0e147c406881505c616541135055a0a60bdc177815d20aa1ff2829c2f705de17b408280c1210a341c8294b178012002c00e905d162e0a7c111880504ee33fa82ec1050012002c00e80030182)) (q (ReplayFast.packedGroup 6 0x7e40a587eb10de228431d838710fa0a8c16487ff06191fae06788730fd61fdc3ffc63f0bb22e2a3fbc14b061a0b5c164887710ca080c43887f5892e1fda3f5c24b0c760a2415782ed10ea1bd42cc865f0e3b1b8c10f468b83e6052c0fc886b04821c7428f88990c760e1c43d82a3061a1904345889a8e3b0b5c164889d210a21ea23dc85d07860b8e42f80cf10b207e6167847a82fb01e40a5814700ea05f442083dd03f2109426d84e309da10ec2228441109e214c426863b0496166c173860110a2121c242885510920da41a083a3074201a42ad816b1c8d07e61ee8079025604a40a380750a3e214c31d824b0786213c067832f05c607e432088550d170a5c4ae41f9829607e427a42e3892e127442882e7109907e6215824b0c7612d4260885110ae080c42282e303f220e4149865185da1bdc326c6610eee1782101c24b0c76080a1e1c3dd09760cb41e3417f803a002c0068097012a00840128137021602b40a38075100205fc0e481f30e3a11ec4018b1b0216052c09b8021012a051c0058003000218ec12583870786201404182a30cee0c3432886410d16205c06a82970b3210ac09a447b83e6110e0b681de878718ec0a58387100a0a8c186863f0c8a20642b9881282ff051c048817d209a2004586814b0a3e2054125817f084a136c271844120fe203440b859b055e0464300905303af121416d880882ff200458681d702fd080e14585f504050b8e0a582a3058e0c320ebc3dd029612ec19684f506b612742508d0882ff20040a58b0d0a3e205431d824b07ba203c21580b5101a166c30082e708f61fdc408410b826e034c0128021004602540a38009021608fc0bf81d7104a245c464825d04ca04a44c283c31351075e11f825b04c2098c42d88070fea110c446417f82160c04178823f026e034c0108023012a051c03a800902fe19343fd87eb00f204a440e879b05c60a5440f825303ad1e6e31d863d10661464418464d847e01d412e825704ca193418082f103ad1e5628281688d9b0be4178827c8c9b051c3268079025225fc46283c3130119364528911123e244c48782950c760aec171444382520f0e14a863b05c5073603e807b0ffd05fe085826104aa096c18082f101a6024403a800d0012002c06081cd00da33a4366817f03bd073618e818f1c8d042e09b80d3004a00840118097028e002400e810b039a209448b88c9208604ac21284430892268c4d484890c7619320e6c10b026e034c0108023028e024403a800d0012002c00e80e90ff601e4094812b00f620740e6882885b30b2418642238b1e13f20e6c0e90fd61fec0e68b05161233a46778b070a2205a40b387ed044607c4417830d09060b5c164810d106e208c35085f50cd21e6c31741cd81d207341ee82f505ee0b3c41080cf105a10ec25d832d09ea0d6c1e18503081e404a0e6c3dd01d20b64035806d03e2073415283910f2a0f1216cc0c105b201b40f8831d03991fde25a84f482fb05f420247ed87ba12d40af834109ea0da4220832a8f2b137c270830c894b0c7424c83a2859712d41ee82bf86d20f120bec07d00f641320afc49109260caa085c15f026e034c0128021012a051c048800d0012002c0be880700f204a4423810b016e0b2c376410b85b20a8442d87f502160302150c2d705920b3c3ca410b852a042c351865f0dea07cc0e686d7081e104c4338241207a0bb444786350c7a0ab43138557111505f6150817d01a60034004800b094a0afa366c17319d5129617982ef012201ac036815d20e6391a202c80b00f2212a166c6f505d90a8606980090542002c15fcce9030633aa150c15f0182002c006809101a601b418e8e4704df060c72c417d81a60244004800b04de0a84166806b19d22c14111817d06190a865b38883161109be0058009001a034c04882d903f207340af8021012a025c0a380c10882103c18e806d160a2c245838ced19ea0c3428f82a104de0f7427a84a5096a130425d82bf0472174c27d859106ea33ec679827508c221fa137c0d3001202440af80c10016003416c81f9039a0c740368cf507f2068c0108095000609bc0e4819d0d9a194439583f3082e0cd4678426f8122030418e806d16122c141868289028e1fb43fb810b206609ba0e6cb771c8e33bc5b981cc84df1fb414a81470122104c18e806d160a2c245838ced19f20c3410882a105da09bc82f4401819e21aa1a0c3dd068213d20bec17d19d50cbe401807910850b360ae8b6520d107360db830c82bf04dc0698025012a025c00680090016007482184e309d613b42218447089210fc0e682cd0dda0bbc0a3809105960b640af83291cd233bc03681b907420cbc1b4836b080a0b1c20082751d0a183c305858f0c4d10162ec8e82865f0cbc73c42cd803a034c00680090016024441a41cd828e0244430883505620b4c1669043088e110c3769043087e1124223844309d6138c16582d902be0ca46778b7500da06e41d083690802073420242cb8596220e0ae806a90c3410c223809110c20b5c41a486190c201f403d892c90c3255c03c8a04906b410c2238443015e0b640fc90810dda06dc0af832919dd1bb62b28e4685b301ac674907519dd0b2e6748cef02c20ca2101c62f20ba0bb209bc14900ea04dc376886105b20b5416882cb0406008404a81470016248c49c905f0c6e) (ReplayFast.packedGroup 6 0x133a096c6410c7e296431a84df06160bdc247829d09ae0bb40968139128106c605c863f0c8a29543208a5909e2139c1c385390a6e270c525833903da0be41d3805300ce01a43e788e3028e07bc247829d036219fc32f86a302250ce631f864314ae13b4182825106720f0e821887683db18fc3218a57149e10bc3208a590b2e191452a83870a6e292c29c89c3017218d418482ff0bc61ddc330868103da0b2c57c87cf0a0207bc2df81b10512071a0f6c63f0c86295c527842f0c8229642cb86350bc61ddc33086810c8a29541c38537149614e44e180b909e2139c0f681b106aa0e9a0d8c05300ce1f3c0a381b0870f02e457a834f17e90ce61278251132a00cc43b41ed83da07bc4ca80310f9d0be605c863f0c8a29543208a59063a292c29b835515e906c61ec809e817313fc0d8863f0c86295c322864109da139c26f8561017210ac2178433086e29445278a4910ee0c7420a80bd0b6e163420f40b98c8a19040d885610a6a18fc3218a5714b218d427684e709be02e42ca85970b32293c5148415017a02fc187838f063a21dc4718a49028a123c14e82f90cbe1a8c3c7810f0c3611c4529846508ce301217cc63f0c8a29541ea870d067102e629a863f0c86295c3228a550c82296431a84f106160c2405c88e30286123c14e82e70c3a0ba412782510f1e1e5c4ca88770cbe19943b086a90b12044c1ea83d900a629243e78033015502e63228641036215842b185350c7e190c52b8a550c6a0be42f187750eee1df432f86610cca1e3c3b18693017221dc0a280e3003a0b2c3e7834183de0f642c440b98c8218fc52c8635017602e45278a29090e0cbe14b861c85f309441258877017228a2173c29d091e178c30e877505c71e443c742cb89e20c2c184806701550afe20190910ee90aee00982a106350abe32186450a450a8638586bf02b50a6e35e82938e821c22137c07503b9098e3338694836313dc29a863f0c86295c3208a590c6a098c0a881b1145205ac2cc82970496154410f8a4b0dca122c33087930c3906c61318265036214b429784f70c7e190c52b86450c82296427882ff05ee09fc52081d70b2e293c13784a50ad60a260ae852284df190c322852084cb13ec27b86430c8208942db42638c7e190c52b864114b2098c514859909ee13ec2db85d51849098e27d84f70c86190418282ff016e16d4113425d81ea17cc5c742578c7e190c52b864114b2165c2cc8a4f047f02dc51441b18a5a13dc02985350c7e190c52b864514aa190452c82ff05ee05440dc89c302d607a414d81b10daa09fc3318a410d4e075c2cb8a4f017a02fc43b88e3028a080e247811283af309c13a8bd4839b40c43ba417d964a069c5cf411989ce0c2c17f811882cb09d4801416187ee04ee003872d0eb2194a09bcfd30e5504d608e894a825711841fa410b84ea0822069c0d305220a3446940d3919a0a6c4794097885618ec12282bb0ca102562518112804b0bdc26f813a804700940108023012a025c0a38075001a002c00e80d3026e042c0a58161047e0c140be81350ff62094094812b00f620a43cd83dd039a20ac150842509b6138c21d8445105a20cc06782e7104220bc129881f0b361804242882706d20d041d1806902ca391a0e6c3dd060a052c24e844109ea05fc26084bb105e20dc41680cf104209641298833103e080c41182f920a104d603a813506020bc40ee413584aa05f403a81cd065e101409a8079019e211c1e1884e826b05f4131825b05f208fc4008815016a2034217859b026a0a4c3fe81d70c0105f60a3825d04c2095c132817d025601ec1378985131626a431d83870d9a265a137c26504ae098412e8305047e111c05d826f07ba05fc1578289131226cc4d789b10c7610bc2cd847d05950abe06789911306263c4c9847d085e166c300426f935a261c4c6863b070e1b344cc417d84ca095c130825d1222244c48f863b070e1b3482d4161821604dc06980250042008c04a8097028e01d40068009001600740b0817d0ff601e4094807b103a20a4059826e854714140b3426f903e09bc31a86410c8626ac4af883284df207c41283dd0f3609bc41582a1084a136c21d8445105a20cc173824b0b3620bc3008485057e209a150c82b07ba05fc144882f05ce20b2137c825088209ba144c3dd029612ec19684f506b61284281832a84df20941ee814b093a13d425d882d019e2084167826f061a07c40b28e4706863922137c82505120aac1578165103626ac8378827063a391a0bec14700ea410c07480b90176109426d84eb089210fc48b8985134626a44d2807b0b3618ec12582e7134218044d38485057e267a0b0c10b026e034c0128021012a051c03a800d001602b40be880700f204a442382a1017e1bb40b0832904dd0a860f9814b10b60a84151830d0c6a1904321888f12be2232151c2a103e60a8c157888f0c72110c34b417d821602cc0be42d989ae19343a342cb89ae424c20341f989ae18bc82a874282ff052c3fa417d803a002c0068097012a00840128137021602b4069814700ea05fc094812b00f605f423d842509da10ec222844105c610040fc81f302960b2c43788a1113e090431d859b070e04d443e828905b10b2e067887310da18ec125859b05ce18044388485059621a2200c89503f2100223dc1f308f61a2c1ee851f0786))) (q (q (ReplayFast.packedGroup 6 0x14ec59242578c8a18fc12b42cb8c8a190c29442578a6e14f44f641638c86190405a80b3036104f6322864309e213b41ad852080fb104c12b40258c7e1904550802500fa191454d813d0a7208fc4ed413d804a01f4321863f153e1904550830505fe04f411382cb183504f60b181750279058e03e8025173e18fc3218a9f0c822a842128a8d0b2e306c0d88257062208345f283370026058c18b442580fa00945cf863f0c862a7c3208aa107f2111c5f2801303da08342cc8c1b0a0210942db444780fa0094321863f153e190455082a3146e16642098c1a85470c1417f8b1084070d5419341ed8636058e14d8158827b140415741298c8a190c0c585228177199c34340658612009431f807d0c822a843228a9b05fe071c4ed853902f9009601282a300ca0094321864502c501963ca802583da18fc3218a9f0c822a8401285990b2e28dc546815d017e01c2012c1ed00a60544321863f153e190455080250fba019447d8071091e0a740ae8a370496050c83e406583da01f431f86411542191454d806513b614e48118c1a804b01f431f86411542191454d802502ba276c29c822518350096322863f15360f640f7814703da014c0a88643153e19045508635146e0a5c12581291126087c37186e50cbe198433f86f50d4a026c1768025040623ea012c0750c86190431f830b017600940d8896502462e1a094c6430c7e2a7c21b824b0c822a8414b864515360f640f7814703da014c0a8863509be0c2c17b821f0dc6197c33f868d0dea026c06f82ed00ea04a409e8964887f13c41858309006202aa0f6c07d0c8618fc54f86411542191454d843f146e111c224815d03da276c47d8539183602fc2cb8a8c8893141415744478c7e10fc1128a3683db18fc21f8a3700fa19045508645153613c4185830902ba06444ed80ab03da1f72221c5050c8a190c0c18522887f190c320820d0a0a191421f85b70b1a148c0c18bbc887f18fc3208aa10c862a7c2cc84018a0a191432184010a450b2e2cc8a3680fb10fc03e86410c8a0be432182cb02ba058e0b18522887f01f4320863f0c862a7c5508a3707861664165850b02d210060c18bb88597190432282cb05f10f5618b829b02ad0f0e32286430c82141c2db84fb0ac10ce635187910d1901f6321863f153e1904550807d0b320ce451b407d8c82191417c80530a6a18fc54d863509e2137c18482f709fe1584296852f078623ec03287dd028e07bc1ec85890ed21994342809b00ea07741e28a0b00fa2a221e1c63f0c822a8431a84e709be0bfc17b8143091e0a7430e87970cca1aa4088828308ea299407a8a94870f198c3b243398c7e19045508643153e165c05b8a8c85f315ac27b856685970c2417f81bc847f0c2417f81be83db04140d1853900ae01cc59241e98c8618fc2ea41b18b7e13e42dc412d89fe148205cc63f0c8a29540d88a4907aa190c52b864114b20b2c4e185390c6a07a42c487650cc61d2437c87630cc21a3c11f80b91836166451482f910ee09440a281ed086602fc06f812d11c50b2e31f864314ae06c405c864114b20c2417f82cb0b3228a40df86450c86058c0ae852a859718fc3218a5705f221dc128823f0c8a29540d88a4908660f5405c864114b218d427884e71836178c29b877b1496198c38782cb067a0ce418783a6859718fc17c88770362292400e802905961f3a17cc1ed0c7e190c52b81b1149210cc05c864114b218d418482ff07860e1c05e80bb1452238c14b824b0bc60be43ba81c70cbe054438e438783da18fc3218a570c820e1c52c43c3847e07b431f864514aa190c52b80b90c8229644e1853918360e1e2cc80bd145108fe3228643036208fa19cc0530c7e191452a864314ae06c4524843307aa18d412885e30eee198417c81450d02238c03287cf03de027a17cc0530c7e191452a864314ae06c452484330c82296431a82e705f214dc3e78067149507b60d885650c8218fc52c864314ae293c2cb864514aa06c452480b909e2139c18281ed14960e9c0298311183614e44e1806700d21f3c4718387049e092c4ca907114510c463228643047f140429041ed8a6e0c445f241b1817218fc3218a570c8a29543208a59036207b45258537047e293c2cb8c1b04ae2f942808523001a16fc0ba820d17a2081c36c82250c922e7c35b815884af1434195423f8c7e191452a864114b207b452585370c86295c11f833883db191432184ed09ce07b412b831d0a46140420a42578c7e191452a81ed132a06c400e864114b213b418282570a72270c16587cf004e0f0a12bc6410c7e29643218a57149e165c05c8c1b0a0210fa0f6c1ed0172095c60d8517080210fe05c86430c8216d4212c58d183910160068316880307b412b83398c7e190c52b864114b218d420080b7016a28a4471824b05cd07b60d8801d017218fc3218a570c8a29543208a5909e2139c29c833913860b2c3e781ed074e014c03488e3070e293c20082f9047f166411f44018c7e190c52b8437016221da17cc6410c7e296414e848f0c8a29541ec81ef028e190c52b863506160be21c3c6410c7e296414e848f0c8a29541ec81ef028e190c52b86350616165c21782f98bc61dd43bb865f0cc21a8c34087470222026c26b812500ea00944a041ed8c7e190452c83390c86295c31a830f063a293c2cb842f090e) (ReplayFast.packedGroup 6 0x18d427684e7086e094406280c3157602e420f84730b9e17b427e80650b2a166420a8a3d0a220a8a032c29d091e0192017c63f0c8a0bdc26f8163061604e44bd80ed14fa04843208ac7053a123c3218ac50c6a0bfc14085ed005e2ae405b80b1147a228c2cc824b086e019630c83210f1d00be320863f0c8a2b1c14e848f028602fc3218ac50c6a13c418583090b2e10bc30c878f0f261e5c32f86610cca1a343a287350d52135c20385b9070601941b48aad079a0f2c3f18a83015610fc017801d136a228c12780e2865f0bfc17b853105050b2e14e848f0c6a139c26f85950c91058e320863f0c8a2b1c24781630cbe0b2c31a8643158a1e3c3518535065e28f414e861d0b2a1a52351c1630cbe1a8c36286e30c7e191405f82ff06120b2c0e381ab13d91b8e31f8645017e0bfc18482cb038e05f44f642cb8c8a18fc3208ac70c862b1414e81630cbe1e3c2478635059614d430e859715720cbc05b8a3c85970b2c0b1865f0e66190431f8645158e123c05f8643158a13c427386e3074e0c3c18e8ab90b2e41da371c0250dc6058c32f86a30d891b8e05f86450c7e0c2417f805d038627b236ac5110651178e1d2823f00490b2e2f1819105951b362cc824b043d178e0b1865f0d46190431f8645158e123c0a180bf0c862b14278830b061202ac3f186d50b3228f42dc805713da0574165863f0c8a058c32f86cd0bc62ae236ac6450c7e058c32f86cd15721e3c3518641158e0a7424786350c32187429a85ed0c7e19142788309061602fc05587e30c822b1c14e848f0286139c26f85b9021e016403283a7082611cc609846515811b3631f864509e20c2418580bf01561f8c3c787330d461904563829d091e050c3218ac50c6a139c2cb842f0c3a14d42dc840700b20c3c1d380648d8b18fc3228641158e1ab614e864d891e0c422f1c4430c7e19142788309061602fc05587e30bc60c7401280591625178e282863f0c8a13c4184830b017e02ac3f181630cbe1e3c3518641158e0a742478643158a18d427385230622015c02c89ed00ca05741d38a3d0a6a0cba188c1430225058e31f86450286190c562868d02c6228c21b825101bd058e31f864502c628f43ba8643158a0c2418282ff05ee420433180bd16ba2ae421785e3049e26d401983108bc718fc3218645158a18d433185e282c71a3431f86450c862b140b188a30c9a10bc0588ab88c9b18fc3228643158a092c3208ac70b321dd431a85e282c7092c0a1843701bd02fe320863f0c8a2b1c3218ac5017e28f42cc864d1146094421b80530c6a177c3ba865f0d4618040b1890a8c03051424785b882c718fc3218645158a19344518251086e18d43208ac7017e28f42cc82f70bbe1dd432f878f0dc60a5c17f821d02c602d45c38ab9090e18642f682770d2d09963b386c4846f051413240bf860a02fc11b82ff0886089a05fc63f0c8a1ab44bd8643158a19344518251086e05143208ac70c6a0c1417b8595044a042c36686d5018602e411c858d0bbe1dd432f8501017e242c247829d0c011b5631f86430c8a2b141288437028a18d4349c0df0d2619943be85de8d9b18fc32286ad12f6193445186430c820c1417b850d054616d42c682390172030c5b0468f8ef21a3a35bc6f705d91ab626f830b05ee04e234bc28114f908de31f86450c9a228c5a686450c7e137c185830505ee04e411b4695860a0bfc113423792f6030c11b80b88d17140c2904687828a038c04f86838d1e1de434046638c8218fc3228ac70c862b142cb8599157202f451e46598f3a1b9a326c0530616190431f8645158e190c562863509ce137c17b80b1015e02b409c8ab9147a06c4485897b090e165c14b8acf0b722e1c35480ef0cca2b043cb864988e617b430c46018c6a13c427386a30f1e16e430e80530a6a0e9a2dfc74d0d2516e614e8112865f1664197412d8c8a190c096456b88f61d0a2b3c4d70a571a3c3bc8746899f198c341447b8f3a1ab2223c5090655099607183390225042e03e810b04ca140409443c38c86190431f858d0ba617542db8417045208341f99001040d0996132858d1779099612b81e91779095e18282f7046d042e32286430c821404291852102ea0cdc1e182650216095c2db84258b1a2fa212bc0250a02191432185230a420cdc1e1817504ca042c5f2847b047f1914320863f04ae111c563410b861205d428080250c86190431f84f10616042c2db85b5017e083411283f9047e01c40558425173e2c940a9805d00b61eda085c175004a13ec2c6858f0a56083411284cf0215109618482ff038e095c212410b95ea30845cf800d02b21adc32486d9021514ae2c7858d09f6190c32081b107f214ac57a8c111842003418c87010c921c9c1fa8465170514ae01284cf86fa139c26f847306ea3032132c0250c86190427384df17a22f0c1be84cf17962e4411282650b6e0dd42c78472899f009432286410c7e004c26783f906321c2432c86bd02ae2f4429d853d158d133e321864109ce137c2da84fb0b1e2f441be8bcb094711cc1ba43c38c8a190c32083c30ac213ec250c0b70b6912162308164853711940b241538026054c14d831888f7089411f44758a1e05a2224cbe906fa303205fc6430c8216dc05f85b4888f14ec4f744258c8218fc3228ac709e20c2c18482ff0156071c3f389ef00b6)) (q (ReplayFast.packedGroup 6 0xb9e31c82e68dc7050c81e46d788621b8a324c63b0c911a5e31c86968b73050c2dc425584aa1b5a2f0c63b0bc104460a18110821f050c087410d82860432317c6370c5d177e31d85de813f051c04f409b828e026a2c4c63d0b11038e0a280e281bf051406f40dd828a0372070c14501c1186631c86188c3b18e430e461b8c72186a355c6ff0d551bc63a687108d671d34359465b8de2196a370c6f10dc11a7e378869e8ce71bc4339469d8e821a72338c7410ce11c963b387248e3f1d9c38f401b8ef2006a374c7790dd11cf63c8873c8ddf1e44377473b8f3a1cea34dc7590d351d163b887528cdf1dc4337466d8f0619b226bc74f09ad1d0e3a484d68df71d1c26b46f98e8a135a335c74309ad0bb637d82ec8c8f1be4176401b8cd6006a003c647000d196e32d80068c97192c003412f828204ba098c141026102760a3809c8267050409946a38c821a8a362c14f0d8914ae14b852a8ccf051c33343418c7a0d02252c3e30949203612d9070901715dc55840a5829e0292054c14f0151029e0a780a68273052409c458b8c8a162a404c52f2009189e32086268c6718fc31945eb8c8617aa318c63f0c61189632086248c47190431142db85560b6a37bc17905da1bdc361c7790d85201e10586dd033d1bf617684d710f21bf2401c3f907e51bce176827b20721bca400c6f305d91ffe17686ff0df91ff610581a10dbb412436e47fb814201ba0f0c0a10115076e0ed82f303c119de0238676827b04a409e479b89fe14043cd8bf48fef05b4291470f8452082a329c653000d1a4e320863f0d251c36386871d0e1d1fd601786450c821fd2387c6410c7e1c3a3faca690be22aaa3f5c21702a919ee3a0867a8fc7190431f89f7142628442f88bbe8f9f165c50b47878eb21e1a3e5c3ad17e11e6e3098bf88f1f119453b477b8c8a19040178abf0be229c23bbc53700491dd6027846706cd1d9602890188ec717ec81483f68ec315dc322863f14d215d453646d38da617ec378878a8e6b27f42f88a208e670144320863f14262844396c5f10bde407238ec5f50be60c2a387c70d154e17c4552470d8c8218fc5338a6d0bde29aa384c051208d1c0631f830b143a17cc50146f5937215cc4db45778afe15dc01746ed95262a4429c89d28dcf00943228641150a1b962b989d10a722a1a33bc11d0032020c0038ff10ced1b8e0a1824d01c51b3601481e700ae1a1a2d1c5a30b5e13f2362c1fb014d1ad61f1849309e91aa627b86648d4716cc24d862284bf190412f85ab0bd51a5e14e861a8407140c10146958a120c9a2b5c4d70ad604ca089c14700b21234089465f82860a6402b81128a5718e4243859d0c390f2e128843709ae14ac06f430b8c8218fc18584e709be0bfc17b827d027229fc4be82cb0cbe164430383cb0c111a4e2c886068d17191432183430d15093e127817a8d0b0e4403646698e9a1a12333c1ef07b2026a250c6410c861282332c4130651128625085b68cc71634330c50109f9197e320863f09da137c18282f7083e08e455e80b9019e2d82301c48f0b72180c30e4345868a0c9a1e1c58d07860fe42da4649828a094421b86928c071e5c2f1c74d0d51100e2c684fc879b143427e423f847e242447a80fb118508fe11f895301de29da1e5c53108e10e0e18e83a685970b2c13c827317b10cbe27384df08e10c8633386b485972e3c13a8b7084bb40bc2c4423f81ea03b44bb40bf8c7e02fc46d410b84f2067a05fc6410c7e289c50e825d1405017605f87b700ba1f2a05fc05900b62352017c6450c7e02fc0178119121502ae1a28036805f02fc320863f0c8a2b1c3218ac509e20c2c184830505fe0bdc19080ab21021f8c451802f004a016456b8027136a042c5938599147a180c17c823f164900be31f86430c8a2b1418482f705fe0c1419090811146094421b84f1061602fc05587e3005e1904563829d091e0cbc2cb8ab907061294541802905950cbe27880bf005e139c1d285350c7e190c3228ac506120bdc17f8305064242044518251086e1904563863505cd0c8631f8645003a0cbc55c83cb11461904563848f053a0e0c3218ac5086e0c82165c14305950f2e1c1802f0c8218fc3228ac7053a123c0a180bf0c862b1431a84f109ce0c2417f8663017a28f408786a50d52198433286e50f2e1b3430e81510a6a071c2f14383805e191431f84e709be0c2c17b8382865f00bc31f864509ce137c18582f7065e0e0e09c897b01de11c4560432f8c7e190c3228ac5085e19045638597005e0a742478143017e18d427884e7021e1a9435486610cca1cd43cb84070c3a0c3c1d1802502160e14593432182860944165c0e30672043a0b1c14302c50a8e0a185ed02c711a439d86690d42043a017c35d0c8a18fc0178ac10c7e191417b84df061604e44bd84ab01de1904563829d091e050c17f810f0d4219a439d84690bda17cc34b402f8c8218fc3228ac7053a123c0a1802f02c6228c331810f170e1aa433287970595058e31f864505ee137c0b1830b027225ec32084ed09ce03140618abb01720a8c239841f0a62173c30342a382c618fc32282f709be0c2c09c897b018603143218ac5086e00bc2258641158e0a74247814304ce0cbc1518ab90b2e043c3528b710cc2400c39a8402854718fc32282f709be058c185813912f619045638643158a) (ReplayFast.packedGroup 6 0x158c0d1842517ce13e432286430a42110c1a78bc3172a2164573406780ca190c31f84ed09ce019c1858a2500d2163405f868b06b501a6032806906b502fe5f384150f9d019e0338591177902e62f88a1a80d31a2c5f4406780ca13e4320864509f6158432184e709be2ef42c68bb9177e15b45108a1f0bde019c50c8bc3071e11ba033c5ef13462eda032c6450c8213e427d85610c7e0bfc17b806700ca01a41b4827d0c1101a603480b905fe0bdc13e84e7061e13b420a842f023202fc4fb411982320ffc5e7827316fd10be322863f142e28542b98a0c82332f541398b8680cb01a427c86410c8a13ec2b08067072e02e4187856306b618fc27684e705fe0bdc13f8433101a164c20a8065066a173c0b987e3132e02fc0eb8579061616644f940bf8c8a18fc4d48a0280cb0bfc17b827f0c8619041b48119017e0b2c4fd89f113f228044ff88d70496166c21785ef00c901a61ad806709f2190432284fb0ac20e5c21980690ac60c2417f87cb0e67110c0de443f866e1482034c3bb011a10fc1984061807e0182033c35b061e13e4320864509f6158427884e70746158c033806909be0bfc17b87330b2211bc13f89a7078a0cd42e782cb02e61d843f180bf135315cc4fe49a789be0bdc09c80888e670d6c27684df060a0bdc11c841f02e61ccc19940b9861e191432084f909f6158c2b0835b09e213b427384df05ee163405c83a300ce107c09c833504af02241e240b989f2190432284fb0ac20e5c2b1830905fe06f42c6835b134e110c3228257017226a42b689f4935302e432281d1149a0eec59849a7845205cc5de49a58086201a4d1c5f12019268619685208e67191432084f909f6158c2b084f109ce0c2418282af0d160d3c1d181b903290d6e1ad84f109be0f0418482ff0e662ec422181bd0dea2e5c0d38b1e8f97074459847339762268432284ff09e2137c1ad83c10c8204f41ce85610a5a268c59f8c010f96074439949a389be0bdc09c808e93430d6c5f846f58c8a18fc37a499f830205ba4cccfd30341265e2bb86450c8618fc50f857314491bd64ca86f5137926562bb86450c7e27742ba89e0932714bc1cb83729013010c0ce435b901214bc32286430c8213c4276830905fe13fc29085630ac2148c1ad8397032206f24c8c04304ea201a404c5091011116e2978372886713fc157438b891618d42f7845b005e0f441c5874b002610cc2178318931f07bc1ec898d8ed216224c5c4f706960ccc21e8520931307dc2c541db83b607740f98170930f2ce459d84f4930b40241fb4983839220ba4c0c18311aa05c40b48253059e08e24bfc16702d2068c106823c92cb0cdc199495f8c320b8c166495d9fa622724acc0172035255e114817091eb406c0cf41fd8a0a06441a788f502ce0cc40fe8870928305a428f85ba9273060c46a8171125b072411487fc92470a940f8830c923f2c8c590830c92372dfc5be830c921b24340ce4919a036067247dc3ff0b4121d647d87050e2a0d8c1d488750669245e0fe858a922706440b449118d12177a487c61709021bf2486c1a302cd242e1ef83308443105c19a418f831e088423a490988960fd2421c05110861b4436f875291f70c4c19b833310eb105c43a48f58a0a06441a7852491c70fcc46dc337082e0cca46ac18302dd2196432871a8e1f1c3c0b948c984e61ff2462cc6504e63222451c3550ac92286292889f83ee21c244ec00d002e193a44dc37d0635226600b88958c9e21cc38a88149127082c448cff70ca5223e0b68528911b002c0b6866e91170aa4313425984b217aa444c34706611aa61a186a8910708a440742f19fa6067a11ec19f0dba082211dc23d05e208ea43ec3791fdd0aae03681f1055606fa424c849063521ee36882930e3221e618b8815902a0d8a43bcfe7062d21d61f9872b0e4e1c547f38363102a0c4a439c849062d21c61ef858a90df0d9c81f83f490db3fdc105486b830a05ba330c58f0cc1209623188248cf719ec368486982760fca433c32b07f20fd2432c65d0339218619f83308c170d0c19846098c1613ec304485f83a2067242ec00f02b5216e005881c90b3085c005880e90af401c1fb46b38d660bb242ac3a90236023a429c3430665214610b815a909f140c27e484d8026002c645484b842e081a424cfe7000d211e0d4815a908b028401c4843a0121c64420c4631fde0fd41bc83f90e9120e6114817502e120de368819c906b005432b483387ce02a2418c5fd09f910161be8404905f08a40b9482d86ce20ae20b882987520cd2413c46306620ccc1d48417104b0d9c81f871090470df42318711207e3fba410c3310e56207e1d4871506cd207600b8656903708a4337c17302e207240ba866e90330144231871104e61cac8018fd30452068440bc1c902e5205619b83a9066119be80a819c80c3005404980090c9e19bc03047718cae1af436887709027085c407c2070f3b3ff40ad474180a21d023c8c273100d1e0e38287450a891de6389871b1ff619743b8c1570ecf06743acc175039205ba1e6c58f07991d4e139874f8412067c10681a302d51d361ff83f28e931444195474787e6403c18d474188c609cc1b3820b0dc21c6a388c46307ed1bfe38c83668d9b0e1c3a14493892611ca04ac14301290f2e1eb86cc80cb18e40324145828a0f2a301c1430c05)))) (q (q (q (ReplayFast.packedGroup 6 0x13c426f83c113a2191432084e70646277c555853b063e2a1a191c50505fe0c2403281bf050613c426f83c113a2139c373850505fe0c2403281bf050613c426f83c113a2191427389dd0a6e0c8a3cdc28317e2141417f830900ca06fc4e886450c82202c6008b9703521e6c185857313d5202e28282ff061201940df828309e2137c1e089d109ce278c4ca880b0dcf14f4191c6e7063f0e8418f83230ac9278e28282ff061201940df828309e2137c1e089d10c8a19044f189ab13be277429b886493c70a0c27884df0782274428282ff061201940df8b970c821e6c0d489de93a301942828b9f183a01941418c0909f21914321863f0ba6175420b822918222744610846107ee1c9c7f385030a0214a45f28c1b066e004c1ff831893a3019460884f909ee190431f86050c0e112c13389d0886718fc32084f709f2181c13386050896190c2e985d5082e08a42198be293c30144447cfed1fdd1d5e3228643152e165c545459b865a14a22a0cffb02b514fe60e81a9174d0a0e14189e10a8227d4185856d13c215042f68c150eae0a0c27b84e709be14fc1bc84a28a8327842a082830a0214142cd861303522e8a2cdc4e70a0213b428184150a0a13e432286430c8218fc18580690ada15e45108ab715563ffc2e985d50b362fe44f9832d111d166e32086430c8a2b0c18282ff0b36089c51d454193c20a0c2a0830b0c2627bc4f185010c8618fc27c85d50452174c20b8bd505362e1a4f7c501182515064f189e1050627bc3ab856d0a8227d6280861318251d5e3ab86e113e3190c31f84f90baa08a45e785010a0a081c6098217173927be4f189e1050627bc4f8871d0bde15143ab865d00d2066a4f9c501177127c627c863f0c86174c20b83f70e561d142a286430c7e13e42ea82290ba6105c30985f1200614045ea49ef89ee0de427389e10bda137c25149ed8ada27aa4f1c9e10506278c4f28c150c8a190427684e70a023094309850317d210541ff856d156d279601785370615278e60a89e30a0230924f1c6130a8a1d5414985030a0a2fa45d3801307fe0c6a4f0c9e100ca0c2417f89ed0a0606fc31f864109f213dc4f0860513da26ac2808bed1832191431f84ed09ce309c20a83ff13ca15b44f149ed8c7e190427c84f70c0a1f3a4f0c9e108960a0c27c84f70c8218fc27384df08e6181c60a8267171601342808c250a0614145f48ba707fe06a403383f493c3112c27c86430c7e174c2ea84170452278460c8bd907ee1cc437082070f9e2eac2808217184d278627b8692850701941418b8293a3400c5e8428380ca304427c84f70c8218fc17f82f7050630844e1c27d0c0d0a0e31f84e709be0bfc17b85ed08ca09e4239828314ee15b43bd49bd808e006480b467b8cf6020a064c949127a032440249b98bde254a4dbc04710e526d61c88372936700d428b8036936306fc03549af8a7a0672413c04f104d26ae0328309060a0bfc17b8c2103522ea20bec17d035206ac58749a7981e0df45f647338642135a2b1c41707ed1586009831a827b190431f86050c0e112c133901e825b06040b3406580ca0cdc09640658c8a190418482ff027a142434580650ac615841ce81bd08862ec2032c6430c7e13ec322813d0a12148c03283090d160bdc0ec816d0baa2ff209ec06506120bdc27f8733027a0762399c9af06f2190c32284ff0a4601944d5816d088614841a787330c8218fc4d38bdf172a2b9c028800b0cde068c2b184fb0baa2fa24d3c6430c8a13fc2918065135605b42218521069e05d439986410c7e26c40d1856309f614b42ea8ba700260c5c3828fd30e2a30ac4d38c0c93631ccc03281c907aa2e645708051001a067418b8fe70d910f5600983d4935f190c32284ff0a4601944d5816d088605d4320863f05f215840d184fb0baa2fa43998c0d00ca0724028819d0d923fec7f08ba690cb014443249ad8a0e13f2432c86506c526ae810806493530bfc17b827e934f01940e486450c8201440ce81a103461c7481b82f88d270bfc17b827d0d251cd680d81a08e6714bc32286410e661cd24d1c3bb13251cce27f852f0c8219142b0839700ca0c2417f82f70e660762369c6d30341265e3c386ce90b308e40b84857877607720f4c8570e0d019627f81e90a5e019427e47e38f0e17ea219d00317850fc6804829307fe0c641adc8db07e10abe2b68a0e83d307a4296806520d507a63f181e906b619143218309060a303c27f82af0a420d3c0ca817304522f6416584328fc707a4032850b09fa14b43e7c443177d1f2e28584fc8e6b13fc2b1411980a23f8435e81190d711cb6028872c8e0319143208734817319043bd8575017227ea217c2e30df102e62ba80b883d317b417f82f704fe019432286430c8218fc27384df0e021f2c0f485d308de08a420b842f179630140b285ef00d215b451047cb8e022f5c13a80690c8a15b44fe46ff8dfe1b42380c5ed09ce137c23780690e0115c61138217145910ce02886450c8210ca217c06503d218fc32185d3082e08a4322864100a210bc5e7827508671ff4403820b0aee068c36f82f90e320de405f442f80a211841fb872b0e2a0d9c2bb8fde884b11841fb41198e323f4c1b3871d033d02fe028836280cb0194034c57b0ae200ba033c2f10e5501961ad868b06b6019c0b9822900ca191432084f909f6) (ReplayFast.packedGroup 6 0xbdc30385ef005e00941b5827f0ade1c32303c30b0252065438e84a38c8a190417f82f704fe10fa0cac129032a184c18582ff05ee09fc321863f094209d45eb85d302321914321856d0af22f1c4d087f48943184c18586450c8210fe2b68a7a832b046432186410c7e06542e9843e832b04643218641032a10fe61285b50b6e0fe41068153823219143218bfd177a148c290868b088605d419b8be9174e14ec0a9432f8dc208220cac4170252190c31f85d5045206545ea816518250a0e380802e832b04642504129823219143218523023219143218c010a420d3c57f87cf06120c140ba81951802021c08c86450c86190427384df0a421a2c221833717da2eac4d5800d1fc20f5435e837905260c6409483f9184e16d427d84a283bf0e4410141298d162fb41ff8c18810f04a419780870506077c043832f02520464322864306120c142918521069e1f3c0ca41df887e0cbc04381df17da110c4d5832f010e046432286430a46110c0ba83d5175510fe08c86450c8610fa302c1ab101113c625882c503f113b622181be88df15cc2ba886485071a2c141445391f225840768a628857229c49280f512410cbe320863f065e3f6430443c380f601e443242af814200da0efc68b025105f60888667099e1a9a05cc1c90e1d021e0328087183a021c0328c1109da0f0c5e8408789e2139c03281290d160e8418485ed055e137c17b802502fa021c237860508c207644d480b8810f05f427884e700ca04a434583a10bda137c043846f0c0d021e0be84f109ce0194094868b07420094316862b023219143218521055e190431a830905ee114c23385ef15322a742ba85850ae6282454381df010e0cb403a8963151e0504098842b0e65181e012864506120bdc548857503b2281a012c9e5004905f622184f109ce0194094868b074217b426f830905fe181c0df846f0c8a19040be89d313d214dc4f3460789e2139c03281290d160e8432282af0c82118430280250bde15b454c417d834619143208fd102f913b615780651822118427385ed09be11bc094868b17ca190431f84ed183610541ff8ab5156617c44d48a6e878704643218641078518160328c1106fa2f8a2b1c3670752158c19a459b84f20682094c4f109be0f040948bb08a7f002c337412985fe0c240328443037e046409486450c86148c157805117ea2e5c0d48aed111a1bd229dc0650a7d0abe5f88bb300ca302432084ed09ce0c1417f84430d162e645ef82af181a16442c68c05082a2f2c6078c0b044e184c10b83ff14710abe27884e700ca1a2c1d081190c8a190c29085231766302431f8069181a17542e9816d065a288c2bc82ae889329d40768906886709d43fe438b8452175218fc46704f21d92141c065134e30820bec6450c821bb208cc31f0a2e14140328283023230245cc81a9063e05d4281850117be302c7f086bd0d7640247fb817d0666105c606874d13e105f61418bf08233141417f830900ca06fc08c84f10506139c28183a10a020c7c0ba843306fa112419883a902fa2e8c29d8fe1017e1c6435e417d86fa141417f830900ca06fc278828309ce140c1d0860709e20a0c26f83c509ce019428183a1004a141417f8309037e05f41c585750a7226ec042806e88930094322864109e2137c1e086e50dce2e5a219c50505fe0c2403281bf023213c414184e70a060e84280830505ee42240d4860713ca0c1417f830905ee42240d48be70c8a19044f68613089210cc5f6438b89e20a0c27380650a060e8432286410b362a6405b875682331414032830905fe06fc1c585010a0604640328be518360a0c32084ed09ce137c3bb8c21082a304423783ff08c22aca1c5c06507520cc45fa41198506019418f81750a0a13c427385030742140460d8be50c0a275c5cf899500a601a408c413d9ff6056208cc0650e5a0dec0288013159a0c7c0ba84f909ee04f46108119034a16243b486690e421f942cc81590d7a0a4c38c838b06cd1f96321863f06120bdc5128aaf03ba01d404286670fc91cb627c84f700ca15d42b9872d13a1275e01780650af201a43bb872d1841265632286430c8200942b68a99132a2a5a4e8c13d1841265600985990b2e07b2303c0250c8a15b44ea460580ca2e7c00986430c8205f45928fe106fe1af44ec89d70526165c18d459b8c8a190c3208a99152e166451a453b80ca06a460d432388c60fd218fc605061615b4302853b064613e432286430c8218fc555831f0b36174a18fc60513a21914320831f1532140c224431f8506019427884e7063d181629d832313a20a0c27c80650c8a190c27884e70a060e8430285010a52181c4ca8c250c261ddc6154449850611224cac6450c8618fc27684e70ba60cb420a8aa9150a2a8c1be859717cd181e278828309ce01941d085370ada0092302c9d10506181c3028c0f0c261404605460785063032302c63f0c8213dc27c860704ce181422582830c86174c2ea8417045230148018bca90171c543cdc04f06cd1dde27b84f900d204f229dc5030a751b9e0d489d48aef004c18b453b89e20a0c27380650742274437385770a751b9e2bc830a8aef15cc3bb453b8af200ba191c9d10a0a0a0c27c84f70c8218fc3cd86050c0e112c13383230aee2e5c0d4819b0da21c645f88fef0af22792191c50505fe0c2403281bf0506)) (q (ReplayFast.packedGroup 6 0x241c4e0890504a210dc0a589050c7613a417e86270b2a052445d82b7029e1ec409f84f3060e14042ef858b0efe240c0f787ff051a0a2c468819511b9178627082f50bfe198c319422f8292052c45d82b713820a44117890504a210dc2f0491789e60c1c2c545e18c72052c0a787b1027e13cc2f0877f0ffe079c0f788d1122e240a117c611138208bc30489bf0296053c3d889dd15fa00a401388f70a3e232a4eec14f029a277428f803493bb053c0a68036845f138417a8633052218e40a4814b11760adc0a787b1138204fc27983070b92238406182430b16240c0f782731002196411749bf89c20bd42f68631137d275e0a781490f7207bc4a649d18292052c4a780ef11e104660a4814b02311fce0a4814b029a1fcc0778804939724140768972938703b42478974938305240a5814d102203b43fc42d98c76094421b82d8937f05240a5823f09d20bf42f68625137626c427983070b1615b453846b38186090c3598132937705240a585f50be2137a4d8c149029617bc08cc11912a10e065bd8b0507022e024d6c391136a0dd435a817f064d26ae18382fd0296053c4d846ef86620cd419b84170ddd202e405872a9353069c0ab405f8286051c021805e934f12fc09c440d808e196a204c409081a021a4d0c38f06e926560d4872d033d261e39883f6930b013432d4825809e20924b1c33307ba0cd24afd01102b524962c689ac92471644296860e8cf719ec0d048a78d8a1194833488f8d32040a30fc52d0b1e187c306488d808606ac1c0888e90af03d410447f5802a0eb47f947ed87220dc23f5c3f5205217e23f2c30d096a0dd2072c0e500691a2e27484e10d1611c23e7c3430a0614923cec4f309d20e8439945db8b1a176a345c68b04b61ddc3ce468b8d160da4399479d80862c72345c68b029e052c1b6877b00da096a3b0c04316051a2e345866109d21384239468b8d16053c0a4808b04b7010c12d468b86e60de43b0814f0292052c225868501161e74345804916891e7627784e109e613a402489868d17000c345478f89e613a442784fd09fe0e9a3bdc14f0292022a3bbc14f02920eec0454757829e05240a587568ec31c840a78149029601245a180430eae0c0c17e830705ea247a3abc06d06d2022a3a6c05100922d02396c0030e591cce0a7814b00d91cb63ce82088e4301440268b7a8e3b17942db470f821e04bc23d86a085ef1a3c35b42dd85ba0b7c17b831087c30a7430c425b80922c02042c3e10109094e12d825302e11c360dc816a8d8b11941fb4683869e0cc20e2c03500760fac36241c183820bec0e2442384a210dc07086830139108621184db08411c0612885de8deb11941fa4497888210e419941b786ea0ecc1dc81fb092e11ca0d9c1b3036e01a2377c3f30ddb403c18c46e785521a8a372c1d501120b440b946b587760dca349c53120f100960b882cf04a600920fac51102d1029e34e8102810b07d404280a68d170ffc26946458c12183c2c786268c870cc419a81d78966075a320c46110dd18fe21786188c6b1a7c38d462b8302165a303c499010d165e0b382a502d1130626086308adf130431944f588c213d229fc18b02dd075e21d81d68a770eb41b344f586ce40fc1fb44ed96922b6c273c14f029a060401a44d388b60c6a250c0490cb5116e80783f48887053c0a68034887f12fc43140bf86fa02fa12cc2590b8a41b2200c5cb04b10dae26584d109a617c415c895e8673123c17190310c3609e4088424b849616642ef430d871e116a185c51709f90c262a5858a860b1984313427b856e18e40a084ab01f612042f981310d5e11ec17186ef10021864108827a85ff2554171821d04ee186217bc33901bd0b2e1ce832683f701c403681fb01510a1e00c8675162e020c41580d8850b06241198170804b009449141d7804a1ad20bfc0250fd9054e012817e810f009427a4069804a0c32032c28505de0a1a012c087004a14c434980690b1e0194321864106120c1417f8c2517ae2ef422181bf044e14ec5d3821702a626fc2cb89c0825306a43f54069810e009429886410c7e0bfc17b89c2805f06a429f402585fe0bdc01281d704fe1634034830b005e04a4032863f061230745eb8bbd0a7209d422181bf139d075e17f82f704fe075a141c44b07520dda0ebc28303ae04a4034830b05060194309827517a10a0e034830b005e019431f830905fe0a0c60d8539139e10040df428380d20c2c094861306d501a609480650c8a190417f82f704fe01a45e88275087e01940348129004a139c5e882750942163460d82ff05ee09fc32286430bde40342b68a7880d3009427382ff05ee09fc2c68129010e0c242b682cb0c2601a42bc8bf90506215c3fa44a3882e2612165c2cb0945139e034812905fe0bdc13f856d06120a0c0ec84e7088614ea273c30905ee04a40328bd704ea15b417f827f0506076432284ed139512860948065004a0bfc17b8c11182a1634609827f179e09d425044df889225d208cc0ef11e500960328025025226a45e8827502320dae0328b83025218fc27384df182211cc3c7411980ca009409489a917a209d408c84fd0c8618fc60e85d50452082c36d8fd306d63f5c5c1436b810e191432087610aea0dbc53d85ef0ef50a265008a030bde27ea0cac289037d009608c84fd02520654225808705fe) (ReplayFast.packedGroup 6 0x52427082fd09d20bd431986310b9a300c298860d09fa189c2ca85af0e020afc4a341958cc6189c30640f384ca05240b680f1029606540e380f3094e12a44a482df047d09960a4816d137e052c17e84e90c6e18e4569823f045e25420e3c14902da03c43f98431086a251c4a181c70a32275c0a48195029e1ee428f8915004e093404f86810d8605e20e3c149029e1ee40a588af09e613a40298059070625120cac149029e1ee40bdc3d907ae253428c894281e703c40a4814b02da22bc241814f0f721fcc09f874b0df2135c3cb86c72062424413180f3129a146c28c8915128609344ef40f381e205240a5816d115e03cc241814f0f721fcc4df82fd09e613a42c181ef032a165431381190d2e14dc29c8945085605ec4a381c7126e092430089df00a60e0c4a141c78292052c457829d038e014c32641c785fa13cc2748307038e0e9c282815d063a14920bdc149029e1ee40a588af05fa0c1c2ce85b9126e014c0e3815102ba2454013824d02f506560a4814f0f72052c45782fd09d20f844a886270b5216ac4a3893704920a544ef89e482db03c40a582fd09d205340b68627032a24144e84195829603c40778917095605240ca823f0c6e13a417e816d0c4e165431286450a621fcc128843709ee17740a7814b0f5a23bc1ec813f09e613a429085df0efa1d2c23f847d11ce3f8c474416d829e052c07880ef0f5a245c47783d903de05240ca823f0c6e05b425587f3137e04fc08c86090902307c13289d104a210dc37e874b0c2e1df42ef4265829e052c3d689dd15fa00a401388e50a3e231a0cac14b01e203bc2798307032a162c477419582da03c407784e102960bd4318826513a20b0424088f30bfe0652160c0f10fe6053c0a580ef0f5a0f64255813f05b1099627082f50c66053c0a580ef0f5a0f640f7863d09561fcc09f82fd09d20c5416f88df11d6030c1218b59085a17943138b5b121e04620cac14b05fa13a4240847d11e623a42d1862682db053c0a580f101de1eb43f9814905c20b14091811f05820af411f88d711be245c18a88ef13a20f64211802702da231a078c0f109e60c1c0ca858b14e106560a680f110fe0654539843704a209940a588ed029e1f540a4894b027e0bf4274830703de0f6418284490c4a189c2788127052a0a640838a2b13921a1c01389e3133513c60a4894b02960b142f0823e824f049c1ec81ef0dfa0bb408486690b7e199c08e80de824f07bc093430583de10dc128829d060a049e093812105da16fc06f4305853a123c1ec81ef086e094437e811f0289065613280f1029a21fc0a588ed029e1f540a4894b137e04fc17e84e90b92065412682430492266c51f8a2b0a360c54538823f07b212c418286270a3e112452f848f086a13c2182c14d10fe052c4768149129604fc2ca85ad0b5629bc2248489086218fa132c0f10292252c4df814b05fa13a431b863915a608fc22485ff0609065607887a10b9206540a6887f029623b40a787d50292252c4df813f05fa13a418382ed059a1adc33485bf0d220b8c3618a5f0f3e266c01386d714de099431384490a32123c34b817b14e205441ec8539013e272402981c68f3f03c43d085c9032a1e7a3d0c1491296052c16282bd047e0c5451f45c9829603c4476814912960bf42748295053a28ac2e484488f3f053443f814f0faa04fc17686910a3e297a348c5bf086a277a132c5950b5211242478618832b053c3ea81eb03de266c28d8a7081e326fc0a78149027e052c4e0819501da0a3c3de80f1098e13442168435086e25bc4ad897304ca0b7c11f82f70b8e1ffc0f581ef123a14744b845c78292093428f891c85ef1e8431742df89c20bd42e3863284cb05240a582b3057224fc127c315047d03c60a4819501da053c3de828f138204fc0a580f1123a009c0f5824d05be08fc48b89710c7a0f6417b82b3127e0c544b98687049a07ac013814902960bf4183805300ae10ac07181c70d220544132824e85ef093417b42df938209340a7814901da1ef4147813f0c6e0ae417b40f182920654076814f0f7a27044df813f02960bf4274890701e20b7c1218251049224fc4b9893b0a3625c41ec8315047e16642e5896f095a18bc3cf874b138617262d586268b330c54277825f0c1230a218ac4e105ea172431940f1832a03b40a480f1056a0acc497893f02db05b418382f503b108be2f0862681e30654076814f02921ef4279830701e207bc18a40f1832a03b4483814f02921ef414789c1027e1adc34789df12b603c428f897281e306540768149045e24ec4e0814f0f7a04fc483828f0d6e1a3c17689df12b614744b885e30ffe1cdc3cc80f105fa13a42cc86270b2a16cc4b6848913c908be09f819501da241c14786b70d1e270411780e293cb038c0898407003e00844394599832a0a3c07689bf0292052c17e8307138625d434b86190b3214e449d842b13c705740df49df8052038a483c1490c7a18ec4b8851b12e508be0a4819501da13cc183822f0c7a0c562c58970845f06540a480ed1382053c3de801f01e2008432d870b0052256c106828f137e13bc09f814b09e613a417685e30226114c117896d062a0c745f583a10a62198420a422f829605341fc80c0832b052c17e84e9029a08bc4838627032a24162d585a901810bde01381eb05ee038a0cac14b045e))) (q (q (ReplayFast.packedGroup 6 0x58a02ec14f05fa13a43128b8d0be61f2202ac0f100aa0b645bd837905fa13a417a837506e214c43128b8d09821ccc5c0814f02960bf41838b05038601640d5805d11a217bc46942d986f2053c0a5835d05b101560a580f11702053c02a81a3035601ac582405581e20524079814f00aa2dec1e183e080ab03c40a582e115ba053c18382fd00aa070c3428b7301e61124289cb2b0eee2de2224c00d08910b8618382fd00aa06fc151c14f029a05b60c8803480ab0a8c0a580f101e613cc2748459160a0e9c021816d05c2233402a819f0da2053429b883c82db116458280430296234402a851302da2024368814d107e14de29b8add003e195a29bc14f029a0d5401b45138296234402a8043165601e403b84f1a036202222cc14f029601aa224c079009201dc48c42e181e612ac15b835d01e22e04582804305c22cac09886af0e7a1124813816d829e05240b64449890217cc23442e181e22c1402180f3170201e40ce86c90ea215142f982e10a622e321b5c19102cd0b865c686110c1a16445c442a381e2052c07982fd060e1ccc0e188cf13a6271424184ab056e0a3c17082a305fa13a43128b8d0be62762170c3c3049704c43579031021d071e27082f50c61065e28085e50a4105f628085e50a4503ce12582e101e613a417e822e81e703cc1b5828f05c2092c0e3814901e22e04270814f05ea18cc2c8860d0a622dec0cb817d0a6e09bc1f0cb2b0ef60ea40b6886484df0eb40e8886482fb13840a7814905fa13cc18389750f7e249c24181c300a605f403a83ad078a25aa0cbc28f029e052418382f50a72065c0d589750f7e24cc241826f02f90e0e12884370ca10dae07981491296120c0a787b905c2092c0e380f11702138427984e905ea18cc0ca85310bfe2dec4a8829d0a6e14e44a28709074a0eb4029817c832b164417e84e903290b8612581c701e603c40a482fd09d21914304853105c2254c2ba836b12550b860a480f1038e0bf4079814f060e0bd414782e1090615b43e0838303ba01d40be805300ae070c494438382920bf41838935032e2dac49488d5037d0dae18382f503ba1dec27482fd0c4e138427983c10d522dec5c0814f029213cc2748b7307421e741be87bb160a015c23742e1829215b44bb424b81e2052427082f5171a092c15fc63104af095c2f985f112ed095e4dc894a849705240788b8d09d20bf431284e105ea25d44a885f50c6225f20e3c0f102920bf427984e9060e071c3128b8d0b1625344b885f312f1071e0a480f117020bd40e382bf0c52095c0e4891712d215bc12585910c221604306875b0eba14c438c865d0e422dec4d7836284af0afc0e3814909c2053c279830705ea162c31989690b22092c308860d0a62095a15fc1c701e20bf427486450c1214c4308872116f62e040a7814b057e0de416cc06d07010afe1b190250e25071e0a484f3060e0bd41d481c70496162c4bd857f12621dec0ee424b89e60c1c2c5814905fa13a41178978838f0ea407884e105ea184430486330b221834298824b16f503ce0a4814b09e60c1c079858b117903ce0a4814b117622bc0788b8109c20bd407988c10be614dc29c8b8d0c1218cc2c8860d0a622dec0e383a904970eb43bd8b2a838f13840a78149029613cc45a8865078a05b60e4808881e705240a582fd09d2189431385e10ada230a078c16d029603c407980fb029e052407a87a7122e22f41ec863d029a1fa44df84ef06060bf427984e9038e189c4608481049608fc30482b9183e14dc2b988b3116a07e4218842d086a10dc45b88b9116222fc18e85eb0a26170c82783a083f304fc0fc42b3a0aa18ba125c14b01e203cc07d814901ea092c45584e905fa189c4608291090205b40a787a7122e22f41ec81ef0c7a05343f489bf09c204fc279830705ea18cc31882c10b22183437c87430a620b8c267861b0a6e14e4459842b074a06fc029815d013e009c452424b81e6052407880fb01ea052c27482fd0c4e2304148848102da053c3d38917117a0f640f7863d029a1fa409f8249057e0b0437d86fd0d120acc12588ad062a22fa160c14b029205343f4842d086e22e416f88be857f03c407980fb0292052c07a8917117a15b411f41c782da052c07880f301f6053c0a480f50f4e245c45e83d903de18f40a687e9137e04fc2ca81c71182120414886190f2e1d2c218842d086e22dc45c88bf0b5a0b7c455823f04920daa0e3c59502da052c07880f301f6053c0a480f50f4e245c45e83d90c7a05343f4813f038e16ac2d988bf116e094421b847d12221bea0e3c4e905fa18940b6814b01e203cc07d814f029203d43d38917117a07bc31e814d0fd204fc279830705ea22ac1458249038e08fc32282b90a620bb433485751152077403a866700a60e940e188b300b610aa0e3c14b029213a417e86250b1e053c3d383d9029a1fa409f85ff09fa168c2d388b7117e11f416c416d81e203cc07d814b029203d40a684e105fa13a417a84a70952117422c88b9047e18cc31885cd180614c427e860d0c4e16bc2d880c081e7053c0a484f3060e05b43dc80f307b2162c4a640f389e60c1c2c58149029605b4079823f0ada2532079c0f10fe603cc4e88149029605b44578483027e071c16c426584c6038a0e3c0f101e627440a4814b02da22bc24187f3094e117422c8949086e) (ReplayFast.packedGroup 6 0x197c0ca85e30f420bb206fc4e90b2a053c3ea80951392053443f805d09de05240a583cb14be037c246848908a629bc18e841481bf053c3ea814d10fe02544e483cb14be015c0f380eb0292252c02e813f0cbe08dc35285e3004e1a3c4cd80df0a3e047c0ca863b05d90a560a787d5012a272402b81e7029a21fc0a4894b00ba123c14a8195086e0944371811f05b90a560a787d5012a27240f3826914e218e4075814d10fe017409f87a10a3614644cd8a5f049a1a44176409581d6053c3ea814d10fe05244a5805d00aa0e0c1178639091e0a5417481eb03de266c538851b0ab20654531843707a6016418880950d4a048434780de852b0e0c117848f029e1f540a4894b00aa14d427084f304d229c42ac8a6307a601641c384cf0e3e026c1c4807500f60a521c3c14f0faa01541c1822f04d229c42ac8a6301d61a9c0894269891e18e4075814f0faa053443f81491296017402a8535027e052c18283d9032a1e841a087690ed60e1c33487ff04d2090c4cd81310a3e0c5452f823f086a12c43a1438381d6053c3ea80550aae157c5388a6300b212341c186a706210e0e0a787d507b2015429a84e109e6133c38f8667071201d41d6829586ba0f1453340eb80ba05244a580eb029e1f540a6887f00aa0b9414c8107052a0a744e48a2b14ea155c53883a5004e0e0c4cd859510190e960a787d507b2015429a809f0cd226321c1c9c900aa153c515814f0faa053443f80270052008400f899b14be195c0ae86bd02aa0c2c2d28ba0870318741e9842e84bb07bc1ec825c8643052c0a787b111da017402a81e703de23442ab828885c315544d842d987b21b341a042c3829a052c482421d8292052c02e80550c3e071c11f88bb056e27042ca813f04da26ec13b85ab11ba0924166895504390a260a4814b120603b44b8424b8bca092a134c027049a027c08387fe8497053c3ea814d10fe146c28c899b007a009c57d419580ba0654539422f80ba05240a584de842b0ae431741958292052c4e5413180ba05240a58a3f127a03bc46f405d80aa01745c4812f8b2241b2088c2170e5e0fca086c0550a5a183430780f38a5a156c41840f180323fca02ec0f3171a138417e84e905ea18c402e80f10c46043409782890bea0442097c14f029207440974111851217cc513410d970a2b2c09f814d16de09d4144887f14ea29dc16181e50aea18545388b6b02de0e0c28d8a7281e705240a58b8d16de09d40e380f1170a0bf4274862300ba072402a830705ea05340ee81d900ea03cc08884a90bde18b4479888512a204c4241810d0d5e1ac436790310dd23fdc0ca8205042a043a0cac0c3048608c2088c14d110e04442738add004e060c4ce411196de2e1418182fd0ae22d92086c19b0342043402b8721072e2c12079c1c714ee2e3417e84e90c5203c431181110292052c5c2894b11da29d416284b1091e185412540f181e203cc02a850700ba08bc0ca84fd0a92152c08689c8845f04445c6419580aa29dc53884fd0a5e2dec2ba8573203d03ce5c680f100aa0c0c17e830705ea03cc283852f09f9058e297839706e904360d1814f029601cc582805b00ae239a078c58d171101765c6816301e204345b7814f045e015429a814902960c0c17e830705ea053413a87b90f861e943d687db0f9a12ac2af855709060b1414a805d0fae1c3c08783d101861a9c48d89a50e3e11841c4410d85fa13a40a4814b171a053c0b1822f0c4603c45658055027e0c1c0a686a316de09d43dc87c30f4a1eb43e984ab0abe155c241843100ba1f5c1e882250df206f481880530219058e0b18b8c81e3068c0a58b8d00aa0c0c0a782fd060e0bd40788b65034e2c14039839701e72dec230891a81e30bf42748b8d029e08bc31181a3204501763e885f50fb901560a5805d029e01540d1806a80ab017402a83790e65015617e805501e2053c27480f30c4a2e340ca81c7045f08bc2f985ef0fb508be3ec85f50fcd06560788b8d00aa058e0a787d5022309d45b740f381e604440ca872102c5065627082f50a620654319416381e603c45bd8fef0e3619740ce81c9029e0524137812f81122caa088c05501e2053c17e84f309d20c1c32287e10b1614c411787de81e7015407880f30222058c097422f88de2dea0b1c7210092144a097c14f02961eb45c0819f0d921d44097829d0a8904be0a7814b0f5a120c0a687a509562dbc40382bd01861c3a088c0f3095617b402e805300aa03c40a5814f029a0adc09787a309060a3c0b18110825f03cc25585ed00ba0bf4029805501e213a41348b7b0a6219140978483051e0444234873b0d4104be15b84ab0bda0c0c0a7814b05ea08bc234873f064204bc06280c30f5e1eac2e88238845f053c0a582fd09d2120411787b484d30bf418380f106060bd413482d9089a246a134c26916dd0b6617080f3095603cc15b805501e2052c5c08acb09c2053c09f84f3060e0bd416c847b0b161ecc137846f0b0a161c35987b70cd61eac319842d0ba21eba16cc0f105b203ca170c0f3056e12ac02e805301e2120c14781110d4211ec16cc26f0261058e350847b0e7604c4137846880bb01540788b81029e0bf427984e9060e2c140e181ab00ba0e941c087c480bb052c0788055060e0bf40e18b81160a06ac0a787c30f8e01742f687a9051e120c07984ab06ba)) (q (ReplayFast.packedGroup 6 0x7ac0f788cb05120424039807b00ba052c476814f0f6207bc144809b03d6232c0f288d905d2052445d814d0ff20bd421b80df01c2030c12a88e081bf01cc03d8321045e052c0a787b103ce234402a805d11da07bc144855911f2122c17285350d1a0b8c06f861a81db0474092856701c1026e0a5814f0f6207ac465814d0ff200a428e88f680f705240a58073013601ea075c30705ea077203dc07b029601cc476805d029222ec15b814d0ff204fc17e84e901d617b413686230b2a071c11f8637043a065421b825112221ada075c14b00e623b402e826b029a052c03987f900f6053c3d880eb004e232c01488f70a3e0654128863b11da052445d82b700aa04fc35b868901da14b407b85fd061503de02a814b00e623b40a488bb056e05343fc805d060604fc17a823f124612c4359810c81db05340a580730ff2232c47b851f032a094421b82fd09d2188c2ca85de81d701ec076814b00e623b40a488bb056e053c3d8805509de0c0c09f809d0cd203ac09081950bd603dc12f861f11ba2b4c14582ec8243052c0a780730f6203b40a488bb029a1fe418182f50846030c086c23911c103ae0a5814f00e61ec4076809d0cfa415433488ed029222ec15b814d0ff2017407581950846030c062812111c2240431785d1047d03ae03d814b00e623b40a488bb056e015409f80f7021a0bb4146828b11a223742a7855d01d6170427e410d829601cc476805d00aa052431e863715a60a2411f852d0bfa154c27e40f7829a052c03987f90486092447088dd062a03aa03dc0ed029601cc476805d029222ec07b82b7029e1ec41178123098a122c243845311fe037c03d823f0c120434125809d056619f2125c14d02961fe40a787b10052008400f88f710e6049e18e8bea821b05240a58073013722ec0a787b1060e0bd403a807903ba236203dc14b0292017411781230916114c03984e105ea01ec47e856f0c621644086407b829601cc1178123090e23fc0a4805d0916114c26288ed052218e407688bb056e05343fc814f0f6204fc03d86b311c20c540ca82510c8e133c392809d013600a402988f7094a0d741d84123845e048c06fc5ed09c20bd40a4814b00ba08bc03980df11d9048e0a5807311da0a4431c814911760adc0a687f900ba015429a813f0c361e343cc90550ffe090c12888e1032a0c5411f84b10c5d03b60a5807311da052445d82b7029a1fe40a787b100ba015429a813f09aa13341e983d908a60a242ac8555045e034c076861b0f321ffc12682511196042628d819481db0174270814902960bd42f680df8be20256318823e80e7017404a810900e609c406f4073829e052402e809501da1ef402a814b0c7a18e414489750aaa155c4b0807300b22b22084c14f0292017404a80ed0f7a0154270814b05ea079c0f7842b0512152c2ab81090c6218cc089c5910c1904260a7814900ba025407687bd03de0a2402a814b03ce10ac2ac89610aae270c117828f0a6a095c34b87970bc6044a06fc14900ba0254076828f138204fc0a582fd09d2037c263842d086210dc21a896f12da06544ad82df0b8e08fc3ff82f70bda26ec2d4862281bf052402e809501da270402a85350296037c1218251049224fc0ca893b062a08fc075822f138626ec34b878d20aa18bc256896f0b961662075c05509de0bf4274825f0b56248c31140df829e052402e809501da1ef414789c100aa14d409f814b0c8e0b34176871f0d22037c07581090dfa270c24684530aaa0974144410980ba0254076814912b6131403a814900ba0254076814f0f7a015429a84e1029613cc17a83af12ce0f141e3835d0a5e0cb44b784ad047e18c431985910c1a03cc4b08059071103ae09f8095051e0b3406f87ff0f32191c267814f0292017407687bd00aa14d4270814b05ea042404d84c500ae016421584530abe08bc30d85ed057d037e0a7814900ba025407687bd051e015429a814b07a60f6422982890aaa1564117842b00ae0ce204ac05d00aa053c0a4813f029605344a5887f0faa03ac04a80df0496065431d84370246187c0e3823f058a049c12c8a708213191c37e84cf0212026a091c14d10fe092c0ca84370c76037c075814f0faa05244a5805d00aa04fc0a582fd09d209a4538830503de0f640938a75058a048c08f8623047e108c29685fd004e00a44cd830b14bd09a60a4894b00ba0154270814b05ea09a4162823f052b18c4097863284d3053443f824b032a10dc06f809501d6053c3ea8055027e096631d853505ce177c53a877f0aae1ffc0f389c88497037c04a80eb029e1f540a6887f00ba015429a813f0f42092c568825d14e2146c28c899b007a009c57b424b80ba1e8406f809501d6053c3ea814d10fe05244a580550a6a04fc0a5861f038e08fc31b824b14e207bc09387ff099610c43cc8a6f0c3a16a453a40df812a03ac0a787d5029a21fc0a4894b00ba015429a813f02960bac1218251049204c40ca8a2b062a08fc25880df0b5616b41178a6f091e10c430e86030f2e015c02c874b1392114c1ec855914e1037e0a6887f04a206541218131049a266c174805509de0bf4274851b04b229c43118269045d02560a6887f00aa13bc17e84e90b2a0a5453a8623012a090c128813104b2065204ac14f0faa02544e481e701d6053443f805d027e037c26884cb086e) (ReplayFast.packedGroup 6 0x52c07d87e904a210dc0a787a70c76015429a813f0bea12a415c802911821204148861b0f2e1e643a587ff07a60f640f388b3117a15642154029803e0ae4039803d00ba03d40a4814d029603ec3f48251029e1e9c31d80550a6a04fc014847f116615542af88bd08560a3412e402980aa0174039801f01ea03ec01082b9095217d401e8149029a052c3f484370c7607e2010c14b029e05243d383d307b222cc2aa88bc803f00f431d807300ba01540a78149027e052c3f9843704a2016430f801f01de120c3dc81c7047e12a404d80730292052c02e805500b2187c00f80ef038e08fc254814f0f72120c2ca803d0fe610dc31d813f00420f4c3a5877d0e010086039805d003e03bc0a4814b00aa016430f81c7047e12a40a787b9090600f43f98251086e18ec29a89450042015c0a4814f0f7204fc4a683d900f5009e071840721221a32010c1491286053c3dc84370c76009c03b8914803f015402c861f00ba01cc3f9814f0292052c3d688af01f201e40148021003e239404a847f08fa115c4738873024e23a204ac07300ba05240a588af029e1eb43f9805500b2187c0e3823f058a12ac2ca803d04a210dc31d813f012a02743be877f0e961ffc1e983d911ce23bc2ac855501a5027621b8700812b052c0a787ad00ba01cc3f980790052239401388c703de147447740798292052c02e805500b2187c0e3823f00e622bc255814f0f5a165401e87f304a210dc31d8535027e01e404a88ef013a0b940f388cd0ab2155c4738381023102760a5813f0fe6053c3d68149115e12ac04a88ef058a02ec1e980c905c2239a04ac1ef07b202ea03cc05d00aa016430f807308ae114460b4059829601cc02e805901de03e43f980dd08fe11f422888e901be015402e807300b203bc0a5814f0f5a02544778535013a01d403c80eb11ad037e0a588e7029e1eb40148021003e2394439831d17c102760a7814b0f5a0f640f7809d0cd2263a06ec14f029601cc02e805901de1eb404a88ef095600f43f984370c76015429a813f05b102560a5807300ba016407784ab007a1fcc21b863b00aa04fc06f8095118e038426b8263029e052c3d687f304a210dc071802901b90386039805d00b203bc0a58095118e053c3d683d701bb1474472409580aa017403980ef01be053c0a587ad095600f43f98251086e18ec2708149027e0bd406e83d311ce155408c80e10bda17bc04a40e181de052c0a787ad027e1fcc25580df01ba0f4c473855502321564069802703d614d4064861b023e1e4c34780e081bf052c240847f0232155447340dd804e07ac05dc0ed09ae02ec04e40c9829e052c3d68535027e13341e988e70ab2155406981190ffe1e6430d4059807a017403987f304a210dc02a814f0292052c3dc88af0906016448a802701ba03241e983d9128a253402bc55908560a6402b823681bb052402c8915029e1ee401e807300ba015427082f501ba0f4c1ec8945129a18cc31885490aaa044a06ec7f30292053c3dc8027029622bc2418251086e18ec29a813f05fa13a4132879909ae117c34b81190c4617f4836405980e605240a588af0906053c3dc803d00ba1fcc12884370c76015429a813f00b208fc254809b00ee250a064c05d00e605240a5823f01ba12a44578483007a1fcc21b863b00aa14d427784e1060604fc17e84e905ea05343a587970d2e04643118923028a08e420f80c881bb0bf427485ed0c4626c203bc149029e1ee409f851d00ed026e01483d700f7099426b405980b2015203bc2d91299016627082f5052900f6039805d00aa14d40a78149027e052c0a6803d01de120c07a87b9100a253c02c851f0a36250c0bd894d086a18f41a087690d221d2c12184a9049e04c202cc07300ba00f4077814901ea253c0a68805029e1ee402a814b122a009c02c861f038e0b0c11f89b108862bf202cc05d00e600f407a814d029203bc402814f0f72009c0f5894f00aa14d42778303029617ac0bd8077013e014c02b8059085625142af85510f1e04642e085c50b86164412b80c916c501de0a4814f0f7205ec0a68805004e07ac12686810cd21a3c3b48589129a146406f8942807b01cc02e80550a6a053c0a5809b00ee01ec3f987ad007a03741ec83d711de146447240dd829e052c3d688c7004e07ac07b809c807b053c0a587ad118e009c1268149115e14d408e803d11de0d043b485bf01b900f60a7814d0a3200f456d40f7829e052c3d688c7004e07ac12686810cd21a3c3b4858911de146447280df886a038a03dc07300ba053c0a4814b029a03ec3d387e901be229412681eb004e01ec45e8519116203dc363817881ef052c0a781490f4e0f5c0a687e9086a03da03dc149029a052c02e807301f61fa40a787a7004e015429a83410ebe1da482a807b058208fc2fa821480f716fc12680e280ef0174039809b00aa14d403d851f0212053c0a4813f02961fcc3d688af11de239407c84ab0c7a07bc1ec8341086a00a43b486690de21d2c04e809f067a11fc23e807700222122084c07300ba015429a814f0292052c0a680fb0f4e1fa445e88b107b20d0421a80290ed203de378833a81bf01cc02e8149029612a4253823f05be22e204dc1490296274407d88be80f7052c03d851b11e101ee039805d0292052c07d851b117d01ce02e814f029601cc47687b100f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49e0ba8126849b0a9c152826505f60a9c15280a900d5092e14684ff049a08346b38da51b52004c125424d89fe36ac1068d67167a093405780b305720bec152829f00e201ac156838d072a11b4054808706b2085215cc253044d0ade30985f88567056c2a287450d7109366d780131b52184c2d0824d0edd0ab627c84f706ea18341ca888a85430de40f5c0b300e100b60e3802d09fe07aa051c399014601ba14cc39f052f045c038429184e61b844c280d1041509ae414879a83d707ac146828f0522004c14b83ff1ab2351c6d8804f06fa225400b8c4d027e1a0c1358dbb083a0f1214bcdb91b6a35746a4882706fa0d3c09d801718a10a4613d828f0026035c148829707fe085c1388d58852f35746a48c51009a09cc4ac819e852b09cc4f0429183520a3e6db83ff1b7d0a366d583ff1b4d0a2e026827303520a263378229100d09ee6c683ff1b2109c6139811e84db0bcc180818510b109ae0c580a306ae00e2134c2d70ba9099603883e700d5044e1c6811284c7062c0b8424f858e093a12fc34d0665093e164817283770cb40dd832d10e214a2125c1a90542226a124c2f10e0908fe0d4819e846f0b5c31841bb83ee14a20dac1bb036a01a207bc6290ba900b60e3824b09fe00b411f80f71b6236e46db8d8d043b085c0f640f7968636e40098dbb09fe035c10e870b0d7e03da10ec01309ee158418c8379066e0dd41b981b7066612d423583b30836021a092c6bf0dc2093a016c23f002600b40928db51aba118c41383f5066e1bb20f6c01311360df4385824903d90496016823f09fe049438587070dc2401c1fa83f3082e0ccc28b81710452212c6c584631aa1049600985610632049419b83330662105c1d481111b6620946ad402d847e004c18784f7005a2d146e084ff01ae352411b8c50805b00b411f4119842e093a016c01309fe035c08c87271fce097c01682171a7d046618784f707ea0fcc225841706ea0ccc10e83950696105408c402d80261bbc1d9856104be0de410b81fb166a311405a8017005a364a12fc4ff002613dc2b0831906f20cdc1ba837308960ecc1f886bd0eda05642cf81750bba05bc4c4852884af116c18c42498dc20922125cda7038e08fc125825684bb118c139900a84af004c27f8da51b52226c383900704ad0966231836484af0fd42318d5484ab1af4128c6df049f09240ac424b847e13fc6d58da91b12004c10b824b0ac21c2c126c6bf108d092e27b837906ea112c1fa87810e4e14f42a04111842e004c1f981110e4e3fec7f3815b0a7a1582124c17512ae081a11fc23f1ad235ac6a68463009e0fd4395871506ca0df4121c4ff1ad908fe27b8b2d1ace35ac1878d7109fe34ec06b8c41001a08de00b821d005a10e4117841481af04fc1a7868303160ecc0b7817113120164294402d8dde08741dc83b3082e106c04383f3072a045c39480c100da07ec58b80db005a255c06b4215831600ea0e3c1c71b020ffc6be41eb9ade0ffc6b541c79ac208546bc81eb038d08566c18d7d042a3602117c49109320dd210ac4ff1afe35e40098b2f042a087609f84f70dde0ccc4b183b90696021c1ca837502a607ea10acb2f09ee105c20d841d07e61cac39387851fce15841bc837506e6112c1d980871a9e11ac6c28d750c2609dc2fc41f9809e196a0f5c417002635ec6be833506660ea419b83190e0a1c546a781e788c61e6a0e3cd7b1afa0fcc00987271fce226c27f8d7e832b0ea434141318e1604c20bdc21702b205167fd86d91ff104fe1a783328277118c0278ff48263259418c4127827a1b6207bcd8d01ee2142092cd8b06fa363a091c275023d0486026827311223fe208fc1a912be265208cc14d02960302089c395010d0436239801e8213085c07cc27708ca402a07bc1a91b6d03d60eb837681e71cc437a40e38896038a077c37301db190c1bb40e386f20dd2070c10501bf068c03840dd82760fd2069c04d0ea5032614882fe804f10c401340bb809219ea04dc29704f5025600789a880f70e3c3f240798a5e268203bc50d0cc901ce0f883088043142c010405d85a2269a02dc50b0e19016621e840080af142416540558a220c9a01ec2ad09361892014c47909b211da010c1b902cd007e270814902960bd402a805d005208fc00f86310c6614b4089401f8292052c02e8029047e01cc00f80fb01ea015402b802108ba1324262803d029a1fa4128814f0f4e18ec29a813f038e14b42fe80f309fa22cc2ae842b00b60e24391827100b1015e2f681c68043017400f82710292052c02e8029047e00f4039801f01ea053407d87e9086e18ec02a84e105ea015c03b842b051a0084240847f118222cc079863080431e6429a8149027e052c26b861b0042230203bc14b029e05243d3813f00ee135c1e983d91166156445e40778292052c03b4057807a0174039801f01ea05240a6814b01f61fa4128814f0f4e18ec02a813f00b210ac02b8077890211fc460855f1165015e02e814b029201cc00f80fb027e00f431d80f5029e1e9c0a687e904a201642158029047e015427082f500ae23042a7855d106218c202cc28d03ce1ffa02bc03d00ba01cc00f80f5029205340a580fb0fd2094421b814f0f4e18ec02a8535027e0a4430d87ff0f2e07bc0f3874b117a10ac1e98559116500a601e805d00e6007c07a8149029a) (ReplayFast.packedGroup 6 0x11b423582be81b70064064c1d11231018e06d806306fa071c24080130396013c23183d704b204ec389871b002e06a47fd8fe70ea219744f0815702b615842a2819d03c6091c1fe80c90d8205e20e5c29508f1071e2808e6b07ae3d5a031c0db0a6a0d8c0318013001a3b1c63c850103d9018e06d85350a02018c7b08e6d07fe013419c865b002e3c1464f8107837604fa031c0db020e072c1ff81c706720eec33986bf0cba095c5998b370636018c6b141cb89ee3b345e98f09095203b46c841079ce60ffc0e383390776123c6a840638352261402683850c0a018c04a810702b6005c0e781cb048e1bda1b1c4f70a023d5c1ff8ec51cd63d4400983ef009a06a435e86d102ae06740ba81c902de3c0a18dc02d19b507b606b8eb0828700644db40db8a0a036c1be814303da013c23182590e2e1a6c8038711082e0cd41d4827308621d020f6c14301b60df40f6829587fe014443a41ed81b60df40a184370026140418d81a900a221ec3bc819d0afa0d8a0a1c0db06fa07b423183d7028606a414a41ed81b639242808e8d07fe085c0f68e5a8997040c067820a89931a6c081428783920a1a21ac259104e1c4c19b88768637398c09d8827002e0d3c64a429f869e209a06dc50501b506be1bb829f06e9047e0d7831a81b7047c06d8434898f13dc1f7825481b7047c1ff845d01b601341398eb71db60a0c28b818b066631fc20b800d002e21a208fc505023d13163bb80ec8983128419cc7310e160ae206dc3ff06723ad426080010006003406d8c77098a1a0a06dc11d18ee035609f8683082e0ea41f987290cea2c5c04080d50122036a260c3ff06723ad40e384c1098b0eec6b043398a6a16541ff84f7098a035c19c80010006003456f827301da0a0c6208517023a074419883a901750ce61ff81c709820eec620804d0671131602682730506062c63e800d0673005c19c44c18032011c19c44358a6a16541ff84c1086a390c27b8e4916ca03b406b8d4d18c60064024800d06710cf600c833c89830ffc27b80130222105c260829307de0c6419b83331d0d130610b84778d7a211a1f7c29320120f462b081af81c60fd208fc11f035d095e00c840c8497047400c8273009a0ce4325864f04960fbc447424b808e006427b82570495047e08f83d100260f441458476823f14d408f81430a0201341398ebd0a022e8427b80ed01ae35bc642822d83a2266444e41438a023b8208fc01309ee06a402682730972047c40386d10d92083c109822d0d3a402432b885b1ff61d4406880cb1fc240b41fb80fd0896050c1ba86f706f2161c2a144b983520b92255c013051512a60d484a58026006402480070c9e3fec7e982f6891f006425043c58bae0b4e16984c0835f13dc21b83c50a022e1474681af01da35720d7c0750a0213dc7468b850a6a398c75580d7091a31cc24784a506e60ecc0a981fb19f20e140d744a586d2190a247cb8506ee0dd41dc8379022606bc67c448d8696106c19941af835e018212fc41b04bd03b635a83bb01d9122e02784631fd509660278258890f13fc705448380a2196a240ce450a02140c7668ec308fb0df41eb44798a0239ca23bc5011e5511be22e8dd285db140c176445f8392215222ec1a903c309cc17286dd1ff1036e06d89b28237046c0f0445b8a0a13fc6f4445789fe3bc2200c4ff0801114e716850f1bc911462828de6889b14146f244498a0a371a221c27503410f4628283d0886f14142808e50886b141472542e5809a0b92218c0cf020510ae27f842a885f13fc719442d809a09cc47a44018a0a1002215c5011e71108e80482548803140477c43f189fe1414774438189fe0e021f3c4ff0a0238ea1f0c4ff0a023f021ebc04f08c64104191c3ff06450f4e038810501fd0f462808eea879714047dd43c58a023a5a1e1c1ab033d0ec628085051de50ebe2808f68874b13fc2808f6e871b003c02181a71fb50e262808e34870f130c09c438389fe140475243818a023f2a1acc5011d3d0d5e27f8f66869b0ffc7064341870a212219ec04906710cee1c2804110e50ce627b88490cb60de4398890906e90c8604a875910110c7627f8f4a862b040c34e86de8613012432b43059d72012427f8fdb03523cc2180c1c91fad0ace30882b2817302e40d042ff83521af436882f78ece3f82179c6d1033d0bc6139832e85db140427f8f9685d73a141398f4e85d309dc453424b823a092a173c5031c350b96139819e85bf09cc16cc18b050705c4496816e84af0a0c0b0424b8cea2c5c041898301b1071e1ff81c682230ffc08840e787fe095a056c24b014202b405084f705b226cc1bb814d01ce0b7a056c06d015a26ca125c24b0a06365a16cc36905b10b8e0168d9a85c31b843c542df877a044a06ec463009e0372155c0a105561fea16ec5011f550b6605082d10972022a168c0a11fca022c126c2d50271071e27b837706e6112c1bc84d2805b00b4125824d038d0b361cf808685973fe436c86db1ff63f4c0ac875903410b2640f8334858f1af4161c2930e3220542bb41bb8d06062c0b7817100b206ea160c1a902b61af414990090573238c18c424d849a02bc1a78214849b093415c42bf8226021c1d98372855b105c09f42a786fa2252152c37706e612cc249429f8772044a146c06b106601c2132c34f0075092e016824b1af1)) (q (ReplayFast.packedGroup 6 0x13c43c43bf891e353a1dbc3bb0d05009646a818302d200940b343b191aa060c0e4890c873f040c065820a8713005c64741b3830606ca1acc5d70ba60b4c19a4357913a194c7e98ff701a50c86006801706b106ce0b481670b2e05c40b7825303e2070c167879d03650b762988178859b005420642c19fa61b8406942bf8c2208342de41cf8c2216da06bc3ad0705018e03180d7039e035c0318e051b9e14146f18013051637d20e7c4ff1c41072e232861304f21faa06bc0630396372c0e58063090e072c0318e090a020d34706847d1c0e07b429a8d3f008e073c00a80d71be1073e0e7801309ee196c15f40d781ae31620e7c1cb00c614146ef41cb80c6072c0e784ff1ba9073e0e7801300c6072c6e985011bae0ffc10b82c0839f018c22481cb839e072c166821705ba0ffc12e42dd80c610bc16681cb00c611ba166c063039e072c166847d08b50b3603184508397073c03182cd00260b740e583e685e309cc2318819082e0cd41d4874113061d9216ec06307110b36031850505990b2e139804d0731073e165806305ba0c841ff82f1039e1b841398ff908b50bc616e832107fe0b2c03184f909ee38ac3e58de50026085c178833886430b2c03183e685bb0b2c031842e85970c841ab85050595073e27b87310e160fd40e783f2859707b403182dd0026117414582ca85bb14d4031804d04e60b3428083ff07320ce400682dc8733197437081a1041607240e8822902e635821abc06306ae0544228435780c6379c23783888643018c190801308990c860318e29009a09cc190845307fe0ce432e86e10342082c0e4822902e637da190c28b1bed0c1602680b984e602e216ecddd020e3152166c5011bd50b2e2808dfc854f147c2eb40918cae07447ea406380c60b2c182809105b90a3e028828e81231414028809100c60b342ca84570122018c29a8321001a005c1534321820e3202182c2cb0122018c18285051dce07b46b543058a0a0064048806309ee3b245cd8ee701de0ea40e88e4d05c7047413980ba85bb02442828eb8859b018c04883b08597018c04885051db90a1e1cc82cc82870e0417f41158352067207fc3a906620dcc19b8379028502fe05f8fe911350246182804d00c60b2c7838bcd1ea60b742ca80911b1a07b47ae80ff002e3284171806b1a42069c1bf82c30d7a1b44190406b81421b94072839f036a074c035811500d103fe009877103520d5a048c06305963d4c182801309ee006408e86570c9e192c14386bd20761a640ba8fe1012a068c69083a51eba22541bc806f00e20244082808106be03fa1d2cbcd070b0e1407743058596018c73742e39e0e041c65042cb860a013418282dd05c6004c03183a5042e0b2a1d7c0511d290e9627f8f3082331afc3708118827b05d409e42cb84e60b2a182c2e300c613fc74e42e385ba117403182dd060a0e940a8830f0b2a0ebc17181ed00a23a4a171c04305c50ebe00982dd042e11dc1d283af0702018c74943af85ba0c141d2806303da3562184c1a910250c1600c806302a2085c009830506120952171c2e319c10e9622e80631d110e7e0508fe501120efc09c438587520e0e0e8867687030df4161436383a20682143c17102de08a4143431186221aac39b42dd80c60b741d74359809e0a9a19ec3bf076e021a18dc41d077e0cd216ec31b0026018c1c0853505ba0cf41e5837d009e225400b85011e66041c666433d80c60b740f6833d0a0236e219ec0630702004c00c80470c9e3f4c25c431b80c60d6218ac0190cad018e27f806286270cdc41342ab897e022a147cfef0c6a040a0c3c087022f028408b839f00d9035618a820a815b028415586e501120e1c7f240638a0a061c06a800d002602b40318e4f053e320a0c3c0d50026018c2828ede81ab02b4031818701aa16541ff86ef06720ea42418017051e39840838c70851f118c405832281ab03540568063030e09ac14783a9066a105c1d2881908550a3e4128291074909ae23187310e36092e388841704d5061e05680631eaa3a2c231833d07ea1cc478f8291103103560318382815b141403180ad030e004c1f881ed0022004c03180d51ada3364283802c81ab003400980030002018c12583ff09fe393c641811d01a9092e0318400848707444de4187815a018c125818707e202b41258187048506ee09f85010375090e27f80631ebe0c4c19c86bf0dc2090c10b8159040e20e4794424380c60f820c3c06303da090c27f81ed00c6363c280828f1b7e085c2638d7e81cb061c072424b815a092c18d435b87fe130218dc3130635092e056824b06370064260424b80c60c6c1ff83a5049610aa18dc3ff07050c4e03183ff07c102b603183130636004c008800d1db63b7c6818c7d0a0e02b218dc35b00c60c6a1adc36300c613fc76f8f551e3e131c28082171f610c061058229060205ca19ec06307fe0d6a189c31300c6000c00980111d8a3b6c76f8d031c92141c0b1811d04e63b8422583ff21050c4e031831b067a018c1ff831309fe018c7aa824b1e3d0d8e1ff806309fe0d6e2808fb0863713fc7d043139d16141c74642f783520bda15fc7310e16212418c8379066e0dd4199844b1f9d018e2828062852b0d6c18941ed89ee13120e7c41708960ccc1ba833706f20c4a0e5c37d0869071e0d480da835f02840364179835e) (ReplayFast.packedGroup 6 0x174c169866e826b13ec74b8533031a179419687f10bae17fc11485b7041a203a06cc4fb014e004c03183f907fe03d406c8e631cba14c42f285bb041a048c73340d987fe0fe405381a909f6004c29a806301b212a40c0824906f204d41dd81b10bca06342dd832d041a220c2eb4135814e14d40318331066a0dc41a3841708960fdc3938ffb026a3f82124c0a709520fe40d484fb0026018c04d83bb036217942dd85b5048b083415941b187fe35720c6c5e5032e149c10088708137029c1988335066e105c04d418189f63a5c29985e50b7616d410685ff0716203a06cc4fb1ba214c46eb85e50b7608340918dda813712a40d480130aee0f5438187050e161c1c0ba8b171fa61d1435f86e1200e05c42a1854502b60bdc1fb82290b0e0014105809b01b104d60ba817102de172c4c4852281eb029c0d484fb0026018c1be805102860b0c73186bd0eaa056c15f8544814f029c07a8ebf014e03d4758818d04e63774031818103621a4c760806508ca072c18284fd03f6105c19a83b907760dbc43181351ac1063605380f51c8505960b9817107760c6c0ea83310c620632061c57b0bf5029e07a80c302ca06040d880a701da377c0268ed11ac609e423281d10da615e44de40ed80c61a4c76740a782ca013407a80c300c606040d8853504e60b2c14187310f1603b403282450492119436285fb0af63f5c3fe86d1019e029a124c04d00c635cc0e883ed1fae2574643424584e601340c080f51bde11940e586c50dea17ec20b84ad07f615b42bd833308321ff428f851d0e7229e43b982450bbd03b62988693174a35c407781d11bda0ea41fe40c383621ddc076853102ca01940c080f507760cd420b80c31da207f613c81fb88ca1b143b1872b1fa615ec7eb40c382ca013429a818101ea06c403183bb0eee03b42988331052a0cd420b81fb04e60a0c1f681b107760cc419a843b082e0cdc3bb80ed0a6203d40c081890a3a410c0618c8703fa003400b833b1a15030e23282e920061d8c061856d110107f61dd8331066a10ec20b87771dfe321c18d800d002e044c21b816083f7377c6f7827308ca01948018763045215b40b98579131229a20b2c06301ea06c4722816504ea39543498e5282cb03d40b28d4d0092371c0e880630a6a06847e9889d07da318a0b2c0f51c8a06040d883bb0eee03b4198833509f614c419b84170876395413a8e5306360594225837106f2044c67480110356010c124831682cb3914729827502ca1d8c114862902e2063628f85d482f312740fd40f5830206c429a81fd01ea06342158179075202442288d7507c63222228c27301ee310c226c1d107fb047400c80ba82f3063421580f506620cd419b83470696105c048844d1aea2eb46448019001a0ff419d853102f23432226c04d082e03dc5718c43192e047420e82e9010e3264235853106ed02466f88273009a315c69e800d012103de00683be81eb063421583bb06620cd407a84fb0a620d3c07b43f188ca1d8c2b6857914d103de19a841707e20ff464488c51932072c2328c9502ca1d8c64b85e5045203da1fec04d001a005c1df86531e16401c36243f180c6315c700800d03961bbc6fe83f9089a37fa1f1c00d07050efe00b806307f9024600a809087131b441f8428d9a7a114462b418d8856372403183891a9e02bc0248c65001a036c0d181ab02d6059c67580b3031a0a321c4c3bb07121bbc00680af18c90e261dd8331066a03d427d806307f20ffc731822512810c861df8dc8859f009407588d4852b139426e83e308e60dc20d8c2cf0362018c29a81b3861e06ca0d8c181059e0a546e4806303020b3c190837d052a013c23e848b104e21d438983f90ea206c46fe4321852a0e241904451802a12821c4c06316aa0092190cdf7052b14d4031830f071206cc1be8295015e0c84632429586fa018c231847d09161c4c38b871b1fce1d447fb90070cba0a541fc88270362034c78443898a6a018c18781b306af018c72e8f05009a02bc6478389001a0d5a0b4c18302d11016273812c860b3afc2c68ebc859f0b3c6f28dc70302122c4138713066e3f9c2028304859f14d403182cf1c96390c1be83ed18c60c86028800d11310c062c68448859f0604180848b06421c5c22890070e22105c17882ce860314d40318ec71d6e09cc02683ed18fe003400b889d0ca63f4c7fb830088a70ccc1a78c7e88a33adc14f8c7683970ffc0e5444d844a11262f285ba81eb1ddc1dd80f50d6910de2258370886b1bd4160c72b05821cc2218c0af18e906c6112902302d2068c2a286110a3e06c2217c0af193d0a961528334860b0d3c62a42cf827e31e20c0c063060a10041678305030210ac0f88f068857018c206c8d5004a0bd4183877703b907c603180af03e2005c00683fd809a0d5a1f8c6df01a50c1629a80631bce3b2475c8e4d009a0fb4640800d002e227432b8fd30dbe0c120c0c06303020fc41678e4c87e3018c1f883fd080337e45ab802487fb018c19080af03e10fc629a80631bce3ae41908c8107db0d3c0c5816f0a4a00e41f6898884cb119c1b240af83221e5405782648303060477343e78da21b7c3a743e18bca05ac2dd803d0b6d0b3e5be80251cbd094e1a3858a83e32bc40128c908303300c0128f26825b18ac4cf8181025a05c40b481f1059e094c03443cb86fa))) (q (q (ReplayFast.packedGroup 6 0x38e407a84fd124a38d410b81cb04ee3fe436f86d90db63fdc7fd878502b605640d18175064238a42628d47008e194c00a8df918b605c42e7813e8643119c02782c30bf20de430885688397038c6e940f59c7214bc714827500a2374c014806508ce37e41418175091a0a140c5904310fe03d40bd8e3481eb16542f2864914e5038e0e5806301ea13f42c6859101e6038c0848dfd064213146a4804708ca09dc0e881fb05061ff43698417045218a4199851f0bb104261ff810886430bc471640e39c0239041ff8217024a1cc4385832307ea15840718e308397018c07a84fd0b1a164407981cb1bae37246ed83ff042e0fbc09286df0eda1cc410488fb0be60fd20e5cdd11bae37246ed846107fe085c21183f481eb03d40e58320865b17941ac432189f6023c196852f1c7e37ec13b804d03f60c84141432d89f60cb413b81fb082e0cd41998249066e039c19d85e51c590cee17885e51bf90cb670082f11c6103d607a852f039613ec6e48dd100a2376c13a8283062e0c8620b83350666147c124431788c20fdc3b1872b0e2a15e41b341cb80c61a4c29680f5011e072c6fd431380a20d9a182c59120c50bde18982068597018c14042bf86fe2782073c46501cd0a3613b846501f217943f5820d039d03ce07981ad011e018c6fd8ddd1bf238040578dc9050237f41ff86f50dde1cac39883a90e2a1dd46fb83bb05190a06492858d044a408c2f2854f0b6d081e1ff86ed064507a60d085fb0afe0d9a079c1ad00c607a407984011bcd03ce031808f0336081c159852f124a03ca086c2f509d20bf4140810c81e71314031840d1bd60b2c1ff80f28567018c0148065003e00941788de483d3018c0f4427b88c2088602587f4840f2d8c10341e9968e07a2103c0251bdd07a60128dc683970bc471541c788c20ea443741ad811e018c2c884fd0a5a37ec0478063033737a45ac802481eb023c6ea4097812e1a0a053c04d0b35026e385871b0795025e1598662811f023c04d8f070336071c0478097013603d40538013098a06b46ba41c7812e07a404d808f1e09066e0538013011e025c04d81e901ea3c140cd81ad808e071a0cdc5311e1635d413c83bb044207ea07ac09b011e37c204dc06301ea13f404b808f014e004c02682d3013613140cd8e09074a36320cdc04d00260bfc32b90090d3a0fbc09884a902ee09ec2c78d9482630d342c68e0e81eb023c07a8e09012e029c29a8063009a0bfc42d83ed194103d604b81e909f6023c0538013009a0bfc34e90090cae026c29880f5095205dc7bb81311b2905de026846504f21b140b2c0cd020504c629a806300b903d6298808f0a6a018c70881cb04f207ec7068417057e383a04dc0a705fe023c703885b0a6a018c1f68c9e812f023c72b808f012e372c05382d3095239b42628d50812f023c73a808f1cde026c73685311b96029c25484fb0a6a018c02e8d50811f023c031813109fa025c053801305163cd422e858d1e65023e04b808f1d2604c407a80a71cbe12a42628d58811f025c05382d31cbd01761dd816506620cd42e5805d052a023c4c487f6826303d404b80a7002604c472f84b9009a1b4432b885b070200647938d7d076e3242098c4fb01ea025c053801300c60a2c16984a91d2614c40988ea082870eec19a413185163a8c6ac812306361ddc1dd820d042e0cc419a843b068e021c74f8411089103d604b8dd3014e004c1458df881b306a40268790817f0e540db409b86fa0364028859510ea0fe407a4097817e07a404d8143014e004c0cd813105ee37fc5dd8f3f07fe085c08886ef07de105c1d483bb0d7a1b7c3b6813f1b0605640ad82070b3e325c33b8177035a025a17bc0bf0956029a098cf2d02623f1a0cdc0bf00c6026c27e8143014e004c2c781a90972013413988070da2066c80486571bfe3d0c06886c4833706a40268288817f026c0a18e65017e3a640538dd9098a12a46af40bf80c613f405f8eaf0b1e0362098c3ff0261050e03184fd0b1a164405380130352050c22e84b9009a09cc36888072012195c114866f1e821b140688dfc8287029c0d4806309fa16342c8801301b2050c17b83ef0d7a1b440ad8fe1042e05d47568e6302de09d40e4819a85ef018c27e858d07fe398c26281b1094a375a0a1ce9b1d2e085c09140d9814e0df4028814310ea0ffc73140bf88c2036204dc0bf014e004c0d4809b03d212e402682730da2195c40382290cde37fc79680cb01a214c41748f42813702fc0538e6501360b4e0288142813702fc0538dd90952357c74c83bb06620cd404d843b06f2107c2598370857f0acc19a4181841a112205fc181017d04c60538013042e0444092841702610a9e0928417130d09c60238019023a132432941e988c603620c0c0a70026018c138845d035212e40268273041a1b44403829320120e0432b82290cde06041fc82b8830313ec2248f2b0a623d046fe80d103f504d627d85e50fe217fc2db40d986fa029c00980d907520d8438987171fce401c18b88db07ed03661988335066e105c0f48576817f029c00980d90dde0ea405f81351cba0eec1908338826b029c0d484fb002604d40888813082e08a419982a702e104d605381a9002614d403181350a620eec0c084a91aba0ace27d818d0bca0cb4124c3c50ba5060627d8dd71a7206342f28049065a) (ReplayFast.packedGroup 6 0x2fc182852f0052019400f82610643018c1828013055a0a7c19d42ad85e20c82130c063060a072e13981cb193203e419d41cb85e2098205fc00d0026018c05f81cb0d26023c139813f015e105c0fd8efc8397004c0478063053e072c77440bf811e018c5798c83004a324a04bc05d00c6025c349852f017e0a86047827305420ab479e42a180c60fb205fc0630d26038c04780bf03d301341398c9303d23cf205fc0630d26038c04780a3809a02e434e90090cae005c0bb8cd2812f038c02e80bf0052025c032801f01460a841ab82731e5e0ab615681fa86af0a8416fc04d05bd0d36190833b86ae3ada190c01d00c61014777827303f6105c22942a18542013412dc3171e5e096c64743178592332405c869d201205dc32b42c990b602e636f86d101710a86140804d0337066c647428184c201340cd426180c6009463f419b80c6005c32d833907fe066c12dc27703d311940d8419b9f920a0477740a3904e0d3c051418784be361468d831b030d028e0c082f1193209dc07c409781c6023c03180a303363f1466381cb1dd2042404b8fc083971014794419b88c6013c0d9804f08c609ac34f86e104e60e7a051c4fb01c6023c0c08fc5180e09dc23280a302123f0479481b1008e066c6d941b1802e227432981610d323fdc265418188c6013c16440bf89f6023c031852d0362060405f8cc707da3ca205fc08f104e0d3c05f4181811e0134031801710b6196c03786df06720fe41ff82731f82060410441b1811e018c05181b103963ba420283568397023c031826b0cba1b8406982f11d7506c60478193998e02fe1788c928147023c026801700de03dc774406f88c606ca02ec0bf001a004c008800300c6017427e858d0b22072c0c981e900de0a940d8825f04b6058c051844b1caa0fd439882750731096e0318ce9080a33aa0d8c1b7185d01be03184fd0b1a072c0f48591036100860dc8021006201ba0f4c3ff1ca202bc63941938396018c27e858d0b2213140c983ff036306c434180af062e0ea43208e4a836331b46318c2f10ea06e4150805a83270c6c5c28cf918e6054e08b825f067a0b4205fc06300ba13f42c6859101c607a426282a507720c840d883390d7e02fc057834f027e105c2e187470a42149c1bc81750316064c1ba887108e612542b481a302ae390a05fc08f00c613f42c684c50b220a941d983b9091a06c405f81b704b6021c1c9822f06ea112c0a9849507ea15a43938fe706320cdc19985c30a4e20340608261208502fe1dc83b31ab62e0401f8087017e33da0d8c049036106de1cb81b68643131403184fd0b1a1644190834d0672196c00c8d4f067630fa1a6c3ff06990c8600b889d0cb63f4c19c83ff03623ab413a836283d30d84190806300a207a21b0c32100c613f42c8806303d20d341ff8339038e0c5c08c8e66869b16346398e63067704fc0c585cf02e10c8603184fd0b22163400b83210676014474b8b7b07fe0ce4370834c8677014474d43218676196c1908eac838f071c377434d84ea3fe472e80251c950cee153865b1d2e0c861ff8338854f11840d9c65b03650176031805d002600340e583050a5e0a9c18bc4311ca9084613a80f88397023c72780af18e10176031805d03960c142978211054f018c13a80f903d331b472e834f03d204fa108c06318ea0d3c09f8e6703d3062c29381710bca01620e5c05d011e018c63883ed1cc106ce0b0871b105903e62308051062e105c19a83a906ce407c38b857b0fc5037e1bf81a713c10176071806301f20174182852f0052019400f80de833717941088359041a0a9a06fc52f002e018c18281cb03d20a14246815109f609d40d9819b0092010c6ab8cf306360a1c06f82111d2e0ffc10b86ef0e5a0cf414cc1a305310846246806308920fe4208833d0ddd037e10680b301be1cb20e5c4fb00c63a6c02886570ca622543b6900706f20dfc67d821103963ab41ff82170b3e0fcc2ee841706b1072e2f2844903960d62164c01705910176047832101f205442998e61011e3aa413a84fb01c6018c142805d033601246ad419b802e007444e86571fa61b7c0cd4323850a066a164c161113a105c164432181f2038c00b808f00c61a4c74a83af0ca6196c44a90070e160de41bf8cf7042204d475282b987fe0ae2108c20d0166037c7ed413589f604d422481cb882e200a0cdc20b03420a0c11481c9030a225a07cc0e3011e03e40cd8e4f0a5e072c725419b81c6066c297821103d10ace0288275112508460cd852f0bda018c0148065003e00920f4ce5d039709d40d9c46100a222747e987150f0a07a20d6c57f0bf5066e0478e61011e018c5c0802481f3018c07c8e4f060a395207cc06301f23aa42978e9b00a222747e983b11ccd03e603186930a5a3984079c0630365038e07180f30026379c00680af18b503d624680a281e7038c00180110026003403180f309fa16442c680f48147264c0dc80a302c60e5c0a9807081eb018c07a819b07fe06b413b846501f21bd484182110e561cc434c86e10202082c15e82310dd6178c35687ea833737f46f5840518b903d66e38c53080a3722079c0e3002600340798ddd015e315a079c0f501c6004c00680f3011e018c0cd852f056506b66f78e01080a318207ac0e3002606b2079cdc7015e314a071c0e301e6023c0318e33060a)) (q (ReplayFast.packedGroup 6 0x246010818101c6381c297806309fa13146e58b4f026202446ef83ef0da2383c3498e11039634fa048c4c500c602bc012809081c706040108dcb00c6064c6ef801305ee38340718e1101f309e407c419380422d3c03180251be10606010808f1c1505ee0478ecb015e328a0bbc01900e7012c32b405d8372016c1cb81ea804305dc0bd80730042017479a8273009a02e4141885b0316333a0bdc02100ba3a820bbc0730042017477a8ea1004207c2039c02100ba38da010c02102f609cc0c980730302004c02e808f00c63cec79f80e31e8601940db81770a5e13143688d830397074405341b79e861194139804d047600a47968a3f0366034406582e88327004c0f44181809a0bc4069801300ba06040c980b902ef0134047869d2012195c00c81771b8a3f340cdc52f0989064e026801305be0c5a0c0c08f00c6060429884c509fa163c61183851b8106067e180e31f8d00860bd80730042017475f802100ba023c17882731dda2e9477d852f01de13141d4844d1ae105ee02e8e6500e6008402e8e5301a6004c031818109fa05ec2628eab0b1e3abc6af818784ea00640c1c1d100921cd20bdc063030213f40c1858f02f5060e0698eaa8303023c753852f011e3a9c296817b9d3208447574153809a02e2093c58f20d903de37a9009017101ce039805d1bb237fc010805d011e37b471e8013009a09cc05c852f0506195c2628d4b002a062c62f407380ba37640398dfe81c714b411140d380260ffc08c8338815b14c4262402180420174056806301ee02bc4c08c96815b018c4c08e648043008402e8063081a37fa010c0d3015a008472e80f7015e323a010c0d3015a0174732808f1e76209c231827301ee325c0718f3f05ee0f5c008837900423462071c2252046016c0d182bf1a31035e23182730e8220ac80140d380ba37fc056c06300ba260204bc471003d01ce1788e2e80e309d41418127041101be01288d5030613cc0b3807302f90176031806f00e214bc492869300ba038c04b80ad04e60a9403283b30772034c06b8c9104be06042498473092a15a40d182e50d9e3fdc75c8ff91e65035e00680171d72048479940d380c61a4c29782a50752038c139804d098a02e414180bf031632046268013070502fe006881c815b025c03780710a5e1314031869300ba038c7518d591c9a09d400c80490026028e32b86d106c5025e02e80e3012e397c07b80ac812f018c03780710a5e1314349805d01c6101404b827301ee0a9462683a90899025e031840500de01c429784c50d2601740718ea31ab231bc13a8049045901c6047805d00c63a74071804d1e6202e40388ef110b6028a038c06301ee02fa037c06301c6017404b806f00060044009800d01a60c140388eb901c6017404b806f0006004406980630026003418280ad00e300a41398065003e01c46828ee71dee3204233806b017235ac34e80b3823a040a038c40519a230e466284670372016c05c80b30e3221f403840d380de0034009805d011e3bc40578cca81470fb4665406f812e0174051806f00c60c140148065003e09cc07180d31d723cdc793846701ae037c6be8d15063605ec0a98c9082f709cc026889d1fa61c540d08f371e4e15f43ba40d380c60c1407180d305be09cc0268cd1198a119c05c869d0e32195c0818775019615f43fe40d3809a038c00b8657017101be04b806301460c140148065003e017407183bf00de02b60578c908147025c02e808f1f72023c07180a31de2013479880b910b6195c1618ccb00320de41bf8db7015a34ca051c063077e028a05fc4051995028e66584051e61025e02e80970026003472680af18dd025e02e8063011e3a741828ea31d2609d40288e5f050605d40518e9f017e2df404b40bf82f63932051c05d1d260144031808f1d3a0c14751827501c6397c14182cb1c9a028c0c58c6e8147007444e885b1fa61b7c19140979cbe01be031802480bb017404b80a300c613f42c6859101c60134139806500de004400680bf098a0a941d983b901a6097c0c0844b092611cc24a856903460b9436884a3027d06061ba801f0726021a069c1b7185a30ec61e811d07fe421a05fc06f001a004c02e8063012e13f42c880a301c600a4190806309fa1644032801f039501be02e827300c6025c27e858d0b22038c05f806f098a0a941d480d303d209cc02681810da202e40d081d11b010606026869d2012195c0bb80191b85034e139806301a606041c18d8083030134031840501720c546b7406f80ba025c05f806309fa16442c6806504e6028c0718029003e060403781e905be3caa037c273009a118c413806f05e2037c1a4801901f2061a0c0c273069a0ab44138337040e03e47a040bf80c613f42c8858d04e6028c07180bf0302131415281b70336064c0f4c3ff1ff21b8419c4193809a064c36880b905ca069c68b419b898a09cc031819b01a70ffc19c865d0dc2095c14880d303f635ca0cdc04d00c6064c36886df0172034c75e4193809a1a74804865702ee005c66a418180ca01340718029003e096c140819a817f209c0c082f1066e081c64a40a380c613f42c882a100c613f42c880e3011e09cc05f84c5054a0ea4051800d19a6313c23282428147028c0f440bf811e02fc0068192817f023c0518c9303023ca204bc0e300ba018c04b8013001a) (ReplayFast.packedGroup 6 0x11c05941cf90ae0fd20e6cd591b62119c6de41c7838e072e0e5846308ca3e320e5cf9508ce3e120e3ce851cfa118473d41b7836e395472684611c9506de10d846708ca3b9a0afc15f08e506c604483870119064e24884390966021a0c6c329064e10e43034181868e242c290417b87220c9a0b4c46504e10596112847481cf1404073413d87ba0a52013c489004d02d628080b482631404098407b8a5e01ea09ac34f0a4d04b60968501026900962828024826b041c27f812d8d0604fc1a7818b0976149c21e841e823f14c433041198bca14040c5816f02fa149c1f4898881ff062c0b78171039208a4079c04f1191039e341834f031902e6398870b023d00e6341834f031600e205ac58d0e39000600080b9016a373a05cc03d016a0004702403d807a02d40008e24807b02d4000803d0006004c00682731bea24e40c0403d825a000405a803d01ce01340b2852d1c4237d405c8719091606c2073c001016a018c01e8df520f20a2c2968e20816b039c0068013016a04f2073c001016a39ac0738001016a3a3a073c001016a039c07f8e4881cf000405a8063007a03cc74390790a5a3a2c02881a91cb60bfc3378119201208a474680e7101d04b601e80630d2503ce01e80b50002018c3498e8e816b02d4009803d02d214b4298800101e605a405a8063000200f42988013001a04b41398463016a0034001803d02d214b4000813510460df4245828f0e2e033c436413584e6064a096cedb17de32e40968f1a81cf083409a40b5807a05a4298852d01ce02d400080f39d8a03cc78140e7816a00f40b4852d0a6200040bd82730362118c411837d01cd06c676d80f31e3505ee76f804d04e60efc0c940b5816a05ec01e81690a6202d40008f51016a06a4026800109161de4781417b807a05a429680011ea902d601e81690a5a14c4000804d04e605ec23181b1032606a405a4193997a0b6478f417b9e360a2c7d0416980c600f483c816900023d620b4c16902f6004c000819282f705ec000816903273c8c0318bfb004a3b8a0bdc00102d23c8c01e806302f6088c7da417b84e601340008121002e064a0b4c03d02cb018c83c40918cae0bfa01ec001007a0244748403d807a00340098091027b00040318e4918d6101472d4125846a07540b9410f8c6e18e42fb410b82e617542eb84bd046d00f60008091007a3924000809101ff018c72d8b79004900f60008091007a3a3a05ac37d13c1027629380718402162a01ec0710122042c0008e6b1d16048c10b8e8d042608340d48e5b09f609d403180650bca112407f85b7016a02c4227803d107a2734466809d039a043a038c0010122042c72d8e6b04ea018c2978e8708c201447478071042e03fc746410b800239ac0858e5a82330ffc10e410b9d1e000403184031d1a0ffc08c810b0e620fd42308e86812300040488e27012200047ad8273009a3c9414180b9017e062c661410b87fe0464385873107a103de02680f6821314bc33140918002018c0848f0301223b145e280248123000408482791c0a3c0c026806508ca004c0fe8f59082e02441fa83ff1eae16342f285d70ba6092411a86290c621b4c25b857d14cd04260848279021604f40008063024a01340bd8165001a05a40c0c2d918f905ee6f18169844a05a20b2c04d08ca07f4148878b0bf615ec05c87fd01a2195a09ec3ff0dea1cac3988fd30dc2082c11480e282170004031810b1e4204f40068eb5191a0894489410b8002018c1ff86f505823ad207fc58d0bca03fc1fc80b7039e1faa084c00104f2018c009810902ca05ec0c0810b1c490606031800104f2004c084816508ca060402681b103270b646604181800209e40318013021205940bd810b8b1a042a0bdc109002611940008e23009a06c4141818b197d0596790813d88ca37d402681fd052202443c583f50bf20fe43088f23026316342f285b4824b3b845fb80248217004c2328063051a0fe407fc5e5089216d41068611024a1e2c2fc40f5809a042a076c52f0b15039e14780cd0275024639587310d3205944c2408588ca118c7d3406f88ca3e9a035c3ff038d0006010809100de04c409e806300d614bc262808500020044009800d01ea074408e80e701da02bc1678c8881cf0a941d480bb04f232a40578ed0810b14bc262808501fe0e0a042c0630042364c18289251b2a36440fe88db01cd01ae03581b7010901ae00c806b1b15021602680630cae1b443c48f63060a3d9413c80a708ca030a035cbc9002e3c1464f834f0d06062c035803982de021401c413d811e018c7af813d1b1e0604009800d02f506060e88019009a195c3688f71014e1a4c7b9413d811e0eec26283350a62105c0fe8f7281eb14bc26280211b26336c6b180f5188904c60378131012102a60ff80a8826300840e58e6d0a5e13146a88181009200642978063091e193c398870b1fa639d472b8925076239cc72283ff07a103e62c6832c80df01440108091011e018c037882703260d3c6518ca7060a03e4654406f9cea014472b81cb0262018c1828e7708c2071c1fc83ff1ce624942c685e5089201bc1ac85b5041a391420b854707ee05f409e87268397023c73841b7802600342178ec68327118c0068017113a07e438a873104950606009800d1c8a02bc633413180c6004c0068e45080a319a071c817014d)))) (q (q (q (ReplayFast.packedGroup 6 0x34aa0dccff7200e1e1c10483f50b3a17e20dac30d0a1201e401b82488333404c08987ec832700340088c30831b118413a864107ea1cac7e98785035a068201ecc79190231ec01e8c6282ff118c139828e82db069c00784f082bb004c44d414f80a2010c689414d87b60d44193401f89760c9c1ed801e82973a8c13a8e6e803f007c0c64149803e07fa089c01f0325043600f8286804b007c01240ef803e03ba076c01f0679028e00f82dc812f007c0894087803e06d2036c01f081101a600f89ac80c3007c0eb4037803e05fa01ac01f010d00ae00f806880470e3c2848022804f02c410a402386860c9200fc02317f613842778023083e214c00f4023803e140c086401f803e01b403084ef09c200dc20f8332803f00ac051806d072e00d40308777004e007c1bc8337069e008c439406d8056028c00f81b909de138427984e900d9018601580a3003e06e427784e109e613a4030806d83aa0e9a030cbfb006f13fc08640358146007c0dc80130022003458581f915a9009e026802700862c12015c4e909e6028c1d1802780da007a011c2070055007e00f844b0435007e5f080a309e613a400f80530746070c011823b1781008e59c80a306f2008c0d1801f00c22b94116800f02da2e4a011c4e909e6028c00f80530746070c00f8023001e00240ae8b9280472dcc11682731781007e04b8b1900462b940e18b3901da007c13380a3072e00ac0a7814902960bf4274814d006e00d428e819910221ef445d897107b207bc04f867f20621ab45b98975008e189c2ca8bc101aa420c11580268333070c59c802b023a2dca011c1c301da2ce400f82670056053c0a48b73045a047401187bc81db03b40cc87571671066605183970056053c0a482fd05ea26ac1518ae500462dcc5e0827d023a09cc3dc40ed81460da4076877b167103b605183690d1600ac00c8161082e0cd45ed40a38146071417e82f50332028c5e080ed001e00245c98ae502db139c5d740ed814603b45b98273045903b605181c3012d028e051801106060bf418382f50e6605b2051c02b05fa0bd405181d9007e00640f0864f0d3209f400f844b016608ec07641e186060bf418382f50002246a0ecc09700022d0c3bb8bf28147025c39981e103b2007c13380a283b3112c0ec4207802e006456c41e196021ddc58e41cf88ce09c20e2c7331631070e3bb8bda814701240158019014505b6000891e82bb07e457240fb834e0782076c261178102ae4c187ee8113216c179402b81120de40158b5b16ae000403e8b50811302ac3b080fb16aa02242978b5901562c0c0d582fd060e070c29882f509c218c427980ed02ba0db4108415d93aa15b44ed408982ba2ca40e8802b16b60224283840316bd059e0d3819c811302ac5818b5901121b44302408981562c0c0ae8b2916a600ac5ad85010112005410e8adb080604b2044c0890cad057607d820682ab14b482240fb86ba025a015c02b160602ae0a7814b00da05545a8402b812e00ac0e78b2881130024007823880570a04044859506060bf40158226812700541c6402b80ea014c044814d0056068c0ae8b4f038a2d1c5ab8adb007a01845a883790e9100ae0498b53007e053c0a68b4f00422d4407d80ab0daa144456d833702ce00240ba802a812702242ca8303029e0bf40a6809315b605b41134281816e022213fc00f1fb5081e5aa81cf8eee2d4a044c0890b2a09fa07dc14f029a005456d80ab16a502260a582fd05ea053406083f9168e2d5c5a780fb02a214440b581a3039e2c0c140804101120fd40ccc44b040d02260a781490e561cc47e9865b051a2ca404481c904e60662146c2cd09da0872140c0fb039e2c0c0a88009047313b45a541cf829e052c0aac685012d03ee5a7814d029603045ab8b4707f22d2410b823901f605540ac81a3001e116458140fb8292052c35e86bb20123fdc1fa81cf041203ec455423986060bd40ba8b4b0a0605c4086823884ff13bc0a584e9029a1054060422d96e62ce41388b50805708b4015426180022f3212dc44b02c1092e009815881d714242b4406d829e052c22c80eb00d909261c7869484873fe40058890821b04343498096847708ec000827316e508ee1398b7c821b1384086422d8cda192a04bc4e105fa13a417a8096843f1bfc0ce409784fa025a10ec019169506e618784f309d203ac1d181b906d2086e00f82fd05ea09f20dcc1b905fa0c1c07581a306f20c0c0a7814905ea00040458af11686018448f41d9962a2c0c58281bf84e609c20dcc0eb060e0bf415181bc81d703ac0008bb481d70c3c0df81b90f3a03ac3bb800117e503ae07581d8842309fc00f41d991aa06fe0ec82fd060e06fc1cb821083b30c3c0d1837909e613a41ae83a1074606e40ec821b043e0874270814f029213cc1e0808a843f086c1ae84e109e60c1c17a83c10ef61d340ee816f02ea3f8435e86b90e323f4c7f7819f0896099c00f421b800200845e641d986f2053c0a4830705ea076404481a3043508761378b2c843709bc59742118002300a103c27d003d080680487190ac507fe205840f010d07f6281852683f712ec20f41f382e207cc0b941f98a0a0daa037c1f91d0e01bc7cf41f983f23ebc2338e8883f3118c2308e9083e31be439e846883d71e4c83d821e83d314440b341d588b2021c08982968167) (ReplayFast.packedGroup 6 0x228c09582028333198c03e841303d208ac098415d842e0ffc80540e982ba0a4c07440b583520df4009822f07f2066415d8611041a02d20fbc051036507561338051047d03a6028819681830894811807701d203020b7c1f7003e3a1a036c5e50b1a140c429816f03020a1420e8185005601b40f4416f8c16214c25d83430a1a05bc3e78527113e0f7c0ea806d07360c920fbc2a51cf500ae11a802b04d205ca0bec16f02fa179428081f7040d0aa6112902300ee00cc060c41301821d22152c0011d2507f61fc81fc8547039c08342a18086069c00788f4853b069c4c841e383c63c3a14bc1a9034e348a14ac001011e00847b3414d838e0534037412b86f20fe41b2903f02550a46429860b082e0ea427a40eb8a5e03aa147c27704110986130827304f23d6a130ce6b04ea3a42045c08b04c20cc2129c41d04a50a367028d89023a39aa059c279014e412c05941138046089c0898078806b258c01a8332850f09e40b44281809210ca13ec2eb04cf09e413a8e6884a300540b64245848a003c0048c7a848b34040058c34846f01240268d52806b0d2c01a417b80863f740bd422f83fa0914098421f8b1e18842db41ed80023b9a0f1cf1908c23c420ccc15d06fa1e0a04ac217000501161bf8051012a0b0c0ba86d102de0724022409580a20dfc163809482f705b43ac809482f30eb40e8901e80d301841c8901302f601a41b88345092e0cfc1dd83b902f200d2034c06100d20dbc0cc41bb80c2404c0bd89b5045e11041de803480c3140c03040ab80a2118410086d10dbe02ac13241b185e235a2090c04d008633c208bc1171a7a00640904129887e218c26183348247048c7b684671eb9048e23184651ec9001e00a800680c707440314121802a315a08bc019002e310a076c04f08c6080205dc26b04ee0cba001c1a90006048a031c01905c5001e00386571ff60942030c0ed00c6018405d8dcc81db018c28284ff0a02018405d8de105ce117470c408389fe06ea030c0ed02a2018c0418d871cd2380c00c806081db018c2828ec28107018c78080631e8a07b47a38f491c0639a428284631d86018400b8f4d19360c6c092825f010606c416881c9075203b410f811703523d2a041c06300723d12030c0631d8601847a38f01024207240b780631e8a13e427b80830616209a090c0631e8a3b0c041826b0cba045418e408380c63d22030c0631e8a013403081ed0752361c0e8811d010619e433a869b0d96023410e8f4b0346069c68e8163072e112c1e940d7905e1fba05dc0630252141406b82291d663b4c0b885170242099c41380ba8253035c114812904c614040318f1509fe09f4789412981ae08a427f806309f204a41768f7d19623c4c7cc8217002e002c0b88173091a05d428a838d02b217540f18d270d7a08dc051885b00a23e1a094c0d704521404031812919663c54017804d1d0104a6031812908ba39e2094c063025209f622e8e58825305c40b98175039204a410b86b90d763f4c7fb820900c609cc08a808d1cf607b46a9412181ae08a428084ff0a0a018c7bd8f8f1f223b5c7888217020e05c40b98caf02ea072400581590d7a1ae47e9885b0092366c0f681151f09035e06b850109fe018c090827d050231a40838e588503140427f80630502041c06c8f12850332cc22e8cb084fb13fc0318f7d01b239e2090c0d70016005c27f806304fa0bb40908e7e84fb002c280806301b20c2474040d78a0a018c76b8e4701ae02ee05d8ed481af141403180d71da502ee0318e471bc2018c76981ed00c20ea46b281d1017609cc76140bb80c6359400c80bb023a391a030c33109ee0cd41bb806106e509960288442848f0cd4155808a81830b6c060418d80a206320b6c04302d9036e02480da833b00440ce41dd888a07720f5c29d03d5015602a907482cf013c132411580a20452022c04502cd04ce162813283f314040fc421d8092217a0c9c01303250866009831883fb14041804005800a0e7a0f4c5e50b1a14042da82a90601078e2eb84bd0ba901560f4844700aa1b9c28e82f8833b010c1a04197802606a435e86d11fc2056c0cf819d048e078c10b8219056a1bca038c327043a065c2f284dd00e207f2133c0251c8d027604e8520835706ac0d381a919c504ce258813284c310ec1f58034843f014410f4253883600d2126c051033d08ee11d8d7c849336640008db0847700046bb422188c6088211ac235046600aa0d5ccd9035635b20a4ccf11a5a347c695845d1a0501ee284838f061a01ec0a442398526402415c414986560c9c1ee8148836302840d8408d80920452045c08b049a0232116c00b106908ae24f854d0c49089e1d98860843b0ca40cb83e500d9086e1da837283f70ccc0fd8330803f140c00f403d80260094006830f0079000e00182750479066619a886103310856025853a84230cd44b184b50922125c01a41eb8b3a07ac29542078a4e094c29141ff8a06053609f88a3068a1a0c21c84990976053401a41f98bca1634180849b0b6d07d629883cc804f0d5401388a283df01241b1401f90a6182c1a1801e817b085c00781a7101d00ee0fa803b017a1b520f0cedd042e3eaa020c0410012194a0eec4eb087a0ccc1e341d985de0bec0ee40f1875a012c07841d784ea3e0a0eac5e9006907160e18edf0356340a0e1c1a9034e)) (q (ReplayFast.packedGroup 6 0x3efc02b8f6c83cb07947cf8d2904c201bc06f41e59f5e09e47a98f9f1a523dec03780fb034e22347d589e11f520de409641a1846a05ec0d08c9c839f09d404141cd9da20bc477741cb9d86391c0718ed880f301e4764416d9d86380c64d801702d905de13a8176837f003c11a40d78c9e3f4c06b41b780ae3daa094c0430251022602181a70111038e362829b0e5608a47e980e28343005c70241218242070c14440838086020a05fc0bf05fd0656026802e83173e0c0018f7c829b140c0a684eb0bce0d4c04e413f813a10f40fd4135802a060a06ec01701b9016609a813f023e016413141138002359203cc0571dcd008e08980790422008a0a6c84f029a164a0bbc04302ee002480d41818da2035e13a81a101ae194a0bbc043078505861fc9012829b143427583530bd20272096c413088d04a60d3823c81ff007c01080ff1e2d047666e809f834e027a07fc05706ba03f6178806a81e307441284077802a01ca02bc0f11d720d7403580f101fa03fc1a180571a2a03ec03b40ff86863cc422e807780ee3cca07ec0f100423c42078c01f06ba01ac0278005004232bc76b82c91c2d00be06c8229005d027e007881b0179007638c8254800b001400e409b84020f9a041c1a7033d020669b81271a6901fe096813f04c6172c09a401d815e01aa002c1ff000a01fc782807f000a00740578ec6803b01fc0028e07003a3d1c04080391b150206009804d0032095c32b87310e160bfc15c8f5f1ec2049c1438f6480ff01fc04080af000a07b2040c07f000a020a03fc07f0002007203fc081000a3c3c13980391b3204b470a8129023a026c03f8f8920f211742968f868137001401c8d9904e60204094811d00fe163c103407f8052053403f4083815e3b52040c01d000a020c0008f0e803b0d3c0028f27000a0ccc13181350b963ef2002c1ff053e00740028f0700730d3c0c588450071007614f802101fe3c42002c0af013600140e5829f02463b246c6801301e23822002c1cb0136001414f8eb91e6e09dc6be8013039e37e2002c1cb01360bc400e8d6b1b7a073400982771a8e0654002401d805200740db8ef704ee04a46f3811d00ff01944a5401d80520074009808104ee04a4032894b030201fc0b04081837e38e200ec4671c72004c02780190c9e40ec329869b02ee1b4408e8455003a22541bf837b06be19dc04081e5013e19fc13982e52062197c07e41cb8136072c14f8f951b363d2413b8e17023a09c41d6902a81370a7c04d4207a0da081a04dc24b0b2241b41038eb91e22004c7988df90476095c04d424b825a0a7c79a40118026004467e416f80a201340b74235808608d209ac0830269091642d8114848714bc835423f87662222023ce45008e074413c873482db05b468e4235834e19bc1148990846709cc0c1422b84ea060a10fc3ad00c5086e759800f1a1d086676c800b196d07560ea8c8b0012343a006c2190026003463c42199d86002c64d41f183e231040098c4683e3002c0068d6483bb0774005800f18590776620800919b107560068011007a30ca08ac1a9022906162c681848377136c0ee416585520592075c38f01d5064e0c98244836705042b541858a0a0f82038c50100e10016027879b1fe61c5c34d8ff7000906063ba831f0e2e035e0e48ff701ad05f60be8c45003231620bec015002e34fa079c27300d50356231804f04e603cc3a0845f01a9056e05882ae82b33d7c0478f46824b085c0924157852640242b0821907e60fd4253847f08520f3c0f8413b86f2219a06ec0dd07f20cac1bc813a828b000476141398722086c0dd4125828a056a072c0610d2500de1c889b506ea140c01b8326819b004c7a4408788ba3ea2035c08700d605bc0728125027203340ab8dcf1d2209d4013805118d6002c00b824305663a34085c2290b1a17940854157819a39aa0aac275045504e609280e5010e01ac0b7801f0b2205540138c6b00a2002c74581a91b9e216c08ac6bd0da2055c3ac8114824b0334724410d802e06ca072ce8f019b007c04340a1834e2172043c1811cf205640c08e6902de0144723823500d605f401481c71d0a019413e80871cfe075410086d0810f021c0bc8d52810f37340288e47024a0c6c09c894b019a06cc007800b19de31a408680a101ca021a0bec06b030239a40b78e47046a08fc0be800b054631a20bece7f0352014433782290466203c409820d1d0216440be85e50a02061410f802a819b032c0668484847f04bc11a41d383a621aa11ac1811d0508be00a804b036508ae00a800b02c1001e10b800b000d081e0c5853f020e0d3c34185011141060600081599d4239f403581591c99043612f831b021a1fea0acc20702de3a247378ea305a6056474e820d042e13fc74f858d0bca07e40c0825306b1081e0b785911d120b4c8368e9c840b014416c416180a20acc4c1873482b3004c13a81610452081436c86db1ff63f4c0ac875904c905860b8817302ea0724125901104c904d60c5813480d7081c03540e9833e265c15b406b9c8639640b780e91cca397c72d8e6700260584731805100d505860288e6708c2004c6e480f9082e10940b08821002e0d3c63240e981d23964103c01f1cb503a67328e431cbe16442f68b6d16d205bc1038e6307fe03a48368e60840f05bc05a81271cc107a61ce84468257) (ReplayFast.packedGroup 6 0x9cc23181788103021c7d5403986f209ba003c035000e14c403090791b59001e2988035000e3b740008ed3006e0202003c53100c2088c298806120f200d4003803701063eb2003c53100c241e401a8007010600e41318fab1a5208a405e408380023e02003c0350092001c7d5809f1a51001e01a8027000d02060138c7d1c92340c0048015046500e60f08cbb012634a2003c04900720204024800701ca3ed2040c35d0bda32ac5758ae9197e0ffc660859120da32f422e8157032d00e62988503006e1a4c660803901e233c201cc015001608ca01ac0350102034c01c8d6905e2353201cc03501a6008401c81270106007c0678d9c8107007c1244039806a007c01c4081806a020403c801f0105020601a80050042007c06a8081024e036c06780cc81b701246568f87013b08b40e881a9106d020601080d50092001407e8cad000e3e2201ac02100c201d43498da100c21a4c29880ef075201d40108063006a3e4a031cde100c6391a01ac0610a6203bc1dc83b300ea008404080a30376016402480a309c61a4c01a834b013a105c65a81630016005412d408180ea020402c80da81030124003808081a7015c6d8403981fa00e2046c08d19ba010c071408d811a034c672817b002e3522071c11d1b3d023662380d318a10206024822d0da207440788061011a1a4c04040db8092064c08f80db01a6027c61a40db9876069c06d8c5c81bb36340008d8681b300047bf40c79b4e00046cb408f8026002c6554075844e14c442785030686214c2c88023027d00e66da8d9901a636c2001c003011e04bc0018039015a06dc0008003011e04bc063803901fe01d47a640c78006023c09780750072000c0568f8a811f031c0018039015a023c7dc80571ecd023e01c8003015a01d4063808f01ab3e1402b8f48818f00e40018075015a031c066c0011f0e03f47a540c7800600e40568075018e0334067c0510002001403582f1001a380c1228c9a819b00040028159195a065403540c7807201d400180ad0107000476a80fd1d8501d600f803880df003c0058c36807301bc7a9806f00c2000c76e80750d263e7c028803880eb3eb4037c06f1d8a000c03a8f511cd6381400080dd1e8901d6030853120f23d62037c001000601d4037808317ba3de4028806b04e6118c06c408380c201ac01883051f4a054c38c9009010500c60a987192012020c0188fa48107018412c8463027501be0008061000614c483c806f00f63e02037c061000614c483c80011f020184001853120f201bc09c81f51d1e0524139800f024101be7248de3009a09cc0378edb08c60354114881902e6033c0e4865480df0184001853120f23b8a01cc0f300dd00c676d8fa108ba06547d18119197100be063883a8007000c018808301a200bc0cd800503da00e47a48f5d019a328402280511a42382442d8017113a1b4444a869906f239bc09180668073015c0108f84805f0a547c78f491cfa01340178039195d034676480211dad020e0018083009a3a22041c0031dba3ebc7a9827500df387c744815305b2216c65d4031803e000c041806b00623d4c0f2816f04e63ebc0a9869d0e32387c7cf806f10b61dd40818cbb0752046a055c39d0259020e001807b1dba3d4c029ce891f5211747d581991f5900c676e80038106014c0018001038e00c4002806b02de02ac7018f47001a043464d40ab82a60bc4656885b1c2900c60008ed51d8602ac76c400380a60eec198813d0286105c0cd8083000209f4032808501a2094c0e982470b1600c400183f11cd1000e0718e7f012a000c74080e1841a07e2018c00104fa3d3c7428f9b009a00bc1418031196d034602980830286105c0008f9d1e9a038c74140858002072a041c01f00a7014c000807501063e0c5ee8f4503ae3de4230805100d6054c06a80f70d3a1c64804810302023fbc1898711095e0af424483c901a1020e0708053010603d4042802900ca00cc7a88e0501bb0414062c06100160372019c279009a018407b815307f21a7438c90090aca0cac08186c506f2059c70e885b018a32e443f8033050504160138c9c81eb014c03540e180a601d47ad8bff1f4e0144035808504e603660a980d50d3a1c6480481030202079c1fb83f5095e0af424483ab01a3033c21381b28107014c0308ec51dca378c0358edb031a03541fc832b06f22064067817e80cf09e402680f501c20402029c08301d20004068806704fa3d1402980011cf21194026815301ee1a7480481010d8a041421380d9072e06bc655885b1c2503662448f7d031602541098311080d019e068808301d2018403d901307f203641308e6b1eaa013437a81a900cd042e37a813701e90366030808320260fe403d80d101d203dc7458413012a3a32068c0011f063d6c041807b00c2404c0748fb31d2211742098fb6810703a400081a101063d1400081bf1a49020e0d080e90106347c007815e810701ec0e081a101d2020c0df8cf11a56052408580d8810701946978275001e010c0d3829d01061b4432b8421138e034471241a181d23d6c698800f0086069c337822904c226920afc027034103a600080611da63b147728e4904c2019403d804d08ca3b7c77180e920260fe420987eb0c263b82074cedf1dca340c0e081c513922644074815f04523b8425b84b30bb506de0db8fbc83db))) (q (q (ReplayFast.packedGroup 6 0x8aa00ccc811882318c23281d101663152009c00f000e35cc6858c87001200541198e54801f001c00d8013001e3d4c7ad8f5108c236241308178801f006c0098f53000e006c0098261001e00047a2400f800e006c0098f5b1cd611946c480490032003c68f8391051a018419583f9210500667358d8902d23812009c01b000e004c6d7801904ea00741028da4803b369c0df8cdf1aaa0184063816101ed006600d8013000e36bc624801d1b4e3694230827500d6006406380931b5602ac0ca8da88033369466f80df0032365a00ec01b000e004c6aa8c490016369c6d7846504ea36b41458da9036a04246cb815d1b5500660628d428027004c01a801c8027007400d80070026001c00d8023004e006471340279f4e01cc0a9806a803b00ac003801b0046009c00e81551975007601580070036008c013801d011e009c230802900d60194019401d84f60072015c0070036008c0138faf1986002c110806a804f3e9c0158cb88027004c013401d88c2012c660801d075a083410b864103fa32fa00ec01d0429009e0138f828047006c0038023004e00d401640238062008c00d8007007e023c01680371326058c25a8053000232ec00a804904ea0112029c4b503ae32ac0248015008b23d414c8472806f00b4047804500023ea465d804904ea00da022c08f03ae3df46558049006f06a401b403f872201f201bc01511e900c601f80070036008c0188053006e01140b1844b04c239e40ae8e8880a700c403d8e8d008b0254745403f8036001c1398023006200fc01b8ff90dbe1b6c34e8fd3008a0e5c0b1844b00cd011601b821703160004040403f806201ec030901307f203dc029403781b23eaa018cfb71d2209cc7fc86db1fa607ba011c023006200d613182290a7e072414040318046006c0378235005630da011c01b000e008c013802d9f0600047d740238036001c698803f198608b436881a70439006e003801b005a36546c68023000a362c6228051001600c2011c02300d20372011ccdb001e01fc011403182fa0a9a016c01b000e01fc0168ca1002a002c7b6818304f2052a016c0070036000403f802d003e003464d801f002a099c0c1402d803e00047a7402382fa05ea00dc023005a00c402b8db1003601a40108d9a8037015c6d8807f189a002c11f8ce1014a006a018c023005a00c4002801f03e200dc0b7803501fa351201bc0fd189500c60038023005a01fc018806903e20084034823700d201fc6238d41006b005c42d8180806301fc11f827503ba029400d801f011a00c4673810901f206ac12980e10e5900c600f8cdd00fe30b4673810919ae02fc671401b84ea069c14e81cf054204a411486d10d9e083c109817303e6076c338878703b206f4158824f05ae0b5402f810f1242273c3e180cb02661ac423d801b01322002016c023000e007c0108da2805700540058049045a0602011c023000a001c018802b00ae33140058036805709d40f786cf0f0e043c7fb86c91ff61b4480481d1009208243fe822d041e084c114817302e2076c0ba82b1003e00b40098fe10056061c0d2823112c6196420b8801084a2bba018c007004600140f68031002600d401bc015046601aa01ac0fd199100c6003802303da007c07e8f8c8047001c0108022805709d40f786cf0f0e043c7fb80490412082c115820f042608a400c817302e2076c33780a90562093c16a81a5046219644008141028e1ee2011c03104ea07bc3678ff70da201fc024820b045a3fe4114817302e207cc0ec81890046007c65985e50b1a00aa011c023196900c603f801f043232dc00a82331d09008e11f8343004609b40fd858b13160532016ccad196e03fc02583ad09ea105c07c8cb3042e02ec0354007800e00b401881451d9100c60168007003e3b12016c02d000e00c47a280011ea500c6003802d1b12140c01880351eaa0c147ac4035804e327400581a91ea2005410e80730da100c6003802d004e32746c48531006e347c00a800b02f500b6003802d024e00c46c780351b0e0b4c08f8d8a806b01b46c94031805a163c0938007003e047c0188f671e920b4c7ae4031840e0034018803500023d2a01ac207001a04541698077193500c60248f5f193e3d1c00a8090805b001c0188035003e361c16980451b1e336c296802d20f2364a01ac03106ba001c01a801f01aa0b4c7b3852d09fe41e47b5403580620d740028007006a164400f800d02fa01cc25081150e621c2c8368f6f05723d2a01ac031000e007c1ae8005001a3dd47a68035194d00c600380311eba03947b54031800e00c46c580590106364a02ccd911b1e364c34980751b0e041c1ff802d02fa067466d4031800e00c402c812f1ec50166003805901071644121405980ea14b402c800d1e9a3dd465383ff002a128405c4035802a0d6a018c049000e00c40028c9f013a3d7a018c007006a01d4083848d001a028c14b8083009200c4368821c810707440b64035800e012402c8075001a3d3401882ff1ee100c611c822d1949001e0188007006a3b747248edb0106359a018c007006a021c04f8da7018e01ac0938030813f001c01a80871b56369c6d2806b0127085c139845d01f6118c12e8da919be05741fc81e91b2d021e0038035012601ac0438f9e812701ac024827302a608b416c80831971021e10f8e1e8107) (ReplayFast.packedGroup 5 0x3c040d380071e2e0424097803b0031004e00a8eb31e223c5c780800b0212268c0b1812f0052006c2258f19002609d436781ee802b3c0401e8f170a0a1a4c78c8f1100ba3c4c00a80291cb209f423280350026068c36782e4802b017400a403d815e07546878f170a0a1a4c78c8c8b04ea04d400d819b1e2605dc00b8df2807709d478c40398a16396c02682791e060e244bf871900760834112880d051e00a436d8785007a17e430880391e3603ac7868f1d07fe10d201cc03902cd00ee72d803b007b119478e403b9cb609e4026850b02d6068c0cf86cf0f0e3c0c11e880704820e2434e853502a204042fc81eb086a3c7201cc37900723c7c285804f08ce09e401d8f0d06fe344402d820d1e060e2410487190db60d9c7e98785035a099201dc5ed00aa1d240d18f1d07f2042a01cc03704ee3c0a01bc0371e423c7401c86d12046068c12640398e32402424588411e1900de027846704f20adc3c4871920120d941be8f0d10823c7201ad02302d600a410682b705c20a3a016cf1d1cb607a41fc807b003a118c1fa872b005a1e147e98f2504f2030c05340339e0e00047804031804a000a016c12f1e4500ae0a8800310b6007c6f9402980523c540008f328053007c790402384d6007600e80231e1d009e10b80a080470004793401d803e3c6a00dc23b003e35e200ccf01024a3c52006cdf5003e37cc0008df88017002c0068021003e3c4a006c00b003e002c00d801d109a06a40a88019001a01ac22e842d002e37dc6fe80b51be5003618d884d0352050c1dd84170836003404b837109221254098802308ba10b400b8dfc8047396472f81111cc5006608b842d0032353a00ecc910002322a00dc00504be01a405182951e263c6404a80e71e29006602480c88017006478f8df5191a06a40058017085a396a00cc019003635e4451835502b5006e00c8f1f0352077c10180391e35006678e80011e1900561128184802709d40dc401183220d5401d400f8a22210a003c0110435000e0018006801b022c0a1400988c204aa003c00f00123b7400780091d8a39240038ee504ea359c232800d02f23b6a006c009001e001c0744009801e004c76480071da2002476384611ac6012c0028c79045e0a44006400980fe003c00980071da2358c63c801919fe002400a804680333b240348144802701fc007801300f201ac0d8800f002601ac026801900f2007c1788c7f1daa005401e80d68027004c0078007003601a40108d64803701a401080d100c620ac04240198026003c0038ef70032073472a401980d2008476c401380fe003c0098d6b003e044a009c00f0026006400a801f0326)) (q (ReplayFast.packedGroup 4 0x3ad40048029042e3c8c349812f0016053c0e18d11038202f405b80b1005e09fa004c0050002007c018812700e23c8a003c01100010016000801f006200140038eb500223232003c0090006005c018800d0052001c000801f003200540308e5b007209dc2328f1f0372184c01b80410fd600740b08d10801b0004004818f001900260028001003e00c475a40078062000400f8f24800b000400f8031003200147928f1f012a00a40cc8f22800b00c400a800100f60074028801f0032000c792802d04ea0024688808919190006018801500023c340098f19000e3c3c0f180051d66005400c806104ea014404d40058006005400080311e1a001c0028c8b002e004c0f18f0f109a07da003c015000200c40038f0c802700c400a80011e1a001c018801500023c3400c80611e1e006c0978f131cb2004c07683891d65006e018801500023c5a00cc0310032007c7814019806200ca00ac01500623c74010801f1e2100560188f06801b05940604003801a000c00a801f004a37d2001c0031bb900360a880030019005600a80311be500560008e090042387a009cf01097219747868023000f004c68780151d663c5c78081a7000e0064056811f003600a410e9011004d006678980431e3202540e780290da2039c0158c8a800f005475980131a1e) (q (ReplayFast.packedGroup 1 0x1403080090d2600740038001003e005400c8003191a396c062800f1d690026000801f00623c8a003c0070002228c1aa8005003e00c400c800300c2) (ReplayFast.packedGroup 0 0x62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30948 : (runProg 6 (evenMask 217) (s30948,get4 s30948 0) p30948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h55 h57 h67 h73 h74 h85 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u74 (R u73 (R u65 Z434 65) 73) 74)
  have u77 := (R u74 (R u73 (R u65 Z437 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z440 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u55 (R u51 (R u49 Z2576 49) 51) 55)
  have u59 := (R u55 (R u51 (R u49 Z2586 49) 51) 55)
  have u35 := (R u55 (R u51 (R u49 Z2587 49) 51) 55)
  have u19 := (R u55 (R u51 (R u49 Z2588 49) 51) 55)
  have good : Claims4 f s30948 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4924,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 Z1245 96),Z5540,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2158 u10 10),(R Z6600 u35 35),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3138,(R (R Z7331 u19 19) u75 75),Z3138,Z3138⟩⟩,⟨⟨Z322,Z5008,Z322,Z322⟩,⟨(R (R Z1515 u77 77) u89 89),Z5771,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2351 48),(R Z6799 u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3394,(R Z7450 u77 77),Z3394,Z3394⟩⟩,⟨⟨(R Z643 u9 9),Z5178,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1652 96),Z6030,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6949,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3632,(R (R Z7578 u19 19) u89 89),Z3632,Z3632⟩⟩,⟨⟨Z1018,Z5337,Z1018,Z1018⟩,⟨Z1934,(R Z6330 u77 77),Z1934,Z1934⟩,⟨(R u55 (R Z2811 u53 53) 55),(R Z7104 u19 19),(R u55 (R Z2811 u53 53) 55),(R u55 (R Z2811 u53 53) 55)⟩,⟨Z3866,(R (R Z7739 u35 35) u59 59),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z152,Z4940,Z152,Z152⟩,⟨Z1348,Z5582,Z1348,Z1348⟩,⟨(R (R Z2239 u75 75) u105 105),Z6688,(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨Z3191,(R (R Z7365 u35 35) u75 75),Z3191,Z3191⟩⟩,⟨⟨Z380,Z5044,Z380,Z380⟩,⟨(R u96 Z1547 96),Z5816,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2389 112),(R (R Z6832 u89 89) u105 105),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3451,(R (R (R Z7472 u59 59) u77 77) u105 105),Z3451,Z3451⟩⟩,⟨⟨Z737,Z5211,Z737,Z737⟩,⟨Z1752,(R Z6074 u105 105),Z1752,Z1752⟩,⟨(R u116 (R Z2675 u115 115) 116),(R (R Z6985 u89 89) u105 105),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,⟨Z3677,(R (R Z7602 u19 19) u35 35),Z3677,Z3677⟩⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5374,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1971,Z6390,Z1971,Z1971⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7135 u59 59),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3886,(R Z7771 u35 35),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4966,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1414 32),Z5662,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2279 112),Z6734,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7396 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5071,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1580 32),Z5865,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2435 112),(R (R Z6854 u35 35) u59 59),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3509,(R Z7500 u19 19),Z3509,Z3509⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5257,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1846,Z6138,Z1846,Z1846⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7058 u75 75),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3756,(R Z7631 u19 19),Z3756,Z3756⟩⟩,⟨⟨(R Z1144 u85 85),Z5441,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z2024 u119 119),(R Z6494 u89 89),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3026,(R Z7170 u59 59),Z3026,Z3026⟩,⟨Z4783,Z7809,Z4783,Z4783⟩⟩⟩,⟨⟨⟨Z270,Z4986,Z270,Z270⟩,⟨(R u96 Z1456 96),Z5714,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2312,(R Z6778 u75 75),Z2312,Z2312⟩,⟨Z3333,(R (R Z7418 u19 19) u77 77),Z3333,Z3333⟩⟩,⟨⟨Z590,Z5133,Z590,Z590⟩,⟨(R u32 Z1629 32),Z5976,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2476 112),(R Z6894 u105 105),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3561,(R Z7536 u35 35),Z3561,Z3561⟩⟩,⟨⟨Z924,Z5280,Z924,Z924⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z6288 u59 59) u75 75),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2781,(R Z7082 u19 19),Z2781,Z2781⟩,⟨Z3827,(R Z7709 u89 89),Z3827,Z3827⟩⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z5487,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u112 Z2065 112),(R Z6542 u105 105),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3077 u52 52) u59 59),(R Z7310 u75 75),(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩,Z4897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4928,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5557,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2176,Z6612,Z2176,Z2176⟩,⟨Z3154,(R (R (R Z7346 u75 75) u89 89) u105 105),Z3154,Z3154⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5013,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1519,Z5795,Z1519,Z1519⟩,⟨(R u48 Z2361 48),(R (R Z6807 u19 19) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3424,(R (R (R Z7454 u35 35) u77 77) u105 105),Z3424,Z3424⟩⟩,⟨⟨Z680,Z5186,Z680,Z680⟩,⟨(R u96 Z1656 96),(R Z6044 u77 77),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2554 113),Z6956,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3639,(R (R Z7585 u19 19) u89 89),Z3639,Z3639⟩⟩,⟨⟨(R u116 Z1024 116),Z5346,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1948,(R (R Z6342 u59 59) u77 77),Z1948,Z1948⟩,⟨(R Z2866 u52 52),(R (R Z7119 u35 35) u89 89),(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z3871,Z7745,Z3871,Z3871⟩⟩⟩,⟨⟨⟨Z159,Z4944,Z159,Z159⟩,⟨Z1360,Z5597,Z1360,Z1360⟩,⟨(R u48 Z2247 48),(R Z6710 u59 59),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3211,(R (R Z7370 u75 75) u105 105),Z3211,Z3211⟩⟩,⟨⟨Z404,Z5059,Z404,Z404⟩,⟨(R u96 Z1558 96),Z5832,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2404 48),(R Z6838 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3456,(R Z7482 u77 77),Z3456,Z3456⟩⟩,⟨⟨Z741,Z5221,Z741,Z741⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6106 u75 75),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R (R Z7002 u35 35) u105 105),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,⟨Z3699,(R Z7607 u19 19),Z3699,Z3699⟩⟩,⟨⟨(R u21 Z1102 21),Z5379,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1977,Z6398,Z1977,Z1977⟩,⟨Z2984,(R Z7140 u35 35),Z2984,Z2984⟩,⟨Z4753,(R (R Z7777 u35 35) u105 105),Z4753,Z4753⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4970,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1425 32),Z5671,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2287 112),(R Z6739 u35 35),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3318,(R (R Z7402 u35 35) u77 77),Z3318,Z3318⟩⟩,⟨⟨Z522,Z5078,Z522,Z522⟩,⟨(R u96 Z1600 96),Z5879,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2458 48),Z6862,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3517,(R (R Z7515 u89 89) u105 105),Z3517,Z3517⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5262,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1851,(R Z6238 u75 75),Z1851,Z1851⟩,⟨Z2763,(R Z7065 u75 75),Z2763,Z2763⟩,⟨Z3761,(R (R Z7690 u89 89) u105 105),Z3761,Z3761⟩⟩,⟨⟨Z1148,Z5459,Z1148,Z1148⟩,⟨(R u48 Z2032 48),(R Z6502 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3032,(R (R (R Z7294 u19 19) u75 75) u77 77),Z3032,Z3032⟩,⟨Z4811,Z7816,Z4811,Z4811⟩⟩⟩,⟨⟨⟨Z293,Z4993,Z293,Z293⟩,⟨(R u21 Z1471 21),Z5728,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2319,(R Z6783 u77 77),Z2319,Z2319⟩,⟨Z3341,(R (R Z7434 u77 77) u89 89),Z3341,Z3341⟩⟩,⟨⟨(R Z616 u75 75),Z5141,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1636 32),(R Z5993 u35 35),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2480 112),(R Z6932 u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3575,Z7541,Z3575,Z3575⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5288,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1899,(R (R Z6297 u19 19) u77 77),Z1899,Z1899⟩,⟨Z2785,Z7087,Z2785,Z2785⟩,⟨Z3831,(R (R Z7715 u89 89) u105 105),Z3831,Z3831⟩⟩,⟨⟨(R u32 Z1216 32),Z5501,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2073 112),(R Z6564 u59 59),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u116 Z3092 116),(R Z7315 u75 75),(R u116 Z3092 116),(R u116 Z3092 116)⟩,Z4904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4932,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1311,Z5564,Z1311,Z1311⟩,⟨(R u74 Z2181 74),(R Z6636 u105 105),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3158,(R (R Z7352 u75 75) u89 89),Z3158,Z3158⟩⟩,⟨⟨Z353,Z5020,Z353,Z353⟩,⟨(R u32 Z1523 32),Z5807,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2375 112),(R (R Z6811 u19 19) u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3436,(R (R Z7460 u35 35) u77 77),Z3436,Z3436⟩⟩,⟨⟨Z695,Z5195,Z695,Z695⟩,⟨Z1723,(R Z6050 u19 19),Z1723,Z1723⟩,⟨(R u113 Z2558 113),(R (R Z6962 u19 19) u35 35),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3658,(R (R Z7590 u19 19) u105 105),Z3658,Z3658⟩⟩,⟨⟨(R u116 Z1031 116),Z5358,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1957,(R Z6360 u89 89),Z1957,Z1957⟩,⟨(R u113 Z2930 113),(R Z7125 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3875,(R Z7751 u105 105),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z186,Z4948,Z186,Z186⟩,⟨(R (R Z1385 u19 19) u59 59),Z5611,(R (R Z1385 u19 19) u59 59),(R (R Z1385 u19 19) u59 59)⟩,⟨(R u48 Z2255 48),Z6717,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3261 u119 119),(R Z7376 u75 75),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u74 (R u73 Z489 73) 74),Z5063,(R u74 (R u73 Z489 73) 74),(R u74 (R u73 Z489 73) 74)⟩,⟨Z1572,Z5837,Z1572,Z1572⟩,⟨(R u48 Z2411 48),Z6843,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3463,(R (R Z7490 u19 19) u89 89),Z3463,Z3463⟩⟩,⟨⟨Z748,Z5231,Z748,Z748⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6120 u19 19),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u113 Z2724 113),(R Z7008 u35 35),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3706,(R (R Z7613 u19 19) u105 105),Z3706,Z3706⟩⟩,⟨⟨Z1121,Z5403,Z1121,Z1121⟩,⟨(R Z1999 u35 35),(R (R Z6416 u19 19) u35 35),(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2990,(R Z7145 u105 105),Z2990,Z2990⟩,⟨Z4763,(R Z7788 u35 35),Z4763,Z4763⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4974,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u32 Z1432 32),Z5697,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2302,Z6745,Z2302,Z2302⟩,⟨Z3322,(R Z7408 u77 77),Z3322,Z3322⟩⟩,⟨⟨Z532,Z5097,Z532,Z532⟩,⟨(R u96 Z1604 96),Z5943,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2466 48),(R Z6868 u105 105),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3524,(R Z7521 u89 89),Z3524,Z3524⟩⟩,⟨⟨Z883,Z5266,Z883,Z883⟩,⟨(R u116 Z1856 116),(R Z6254 u75 75),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2770,(R (R Z7071 u77 77) u89 89),Z2770,Z2770⟩,⟨Z3810,(R (R Z7697 u35 35) u89 89),Z3810,Z3810⟩⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),Z5473,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u48 Z2044 48),(R Z6516 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3044,(R (R Z7299 u75 75) u77 77),Z3044,Z3044⟩,Z4850⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4997,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u21 Z1480 21),Z5743,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R (R Z2343 u77 77) u105 105),(R Z6788 u77 77),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨Z3378,(R (R Z7439 u77 77) u89 89),Z3378,Z3378⟩⟩,⟨⟨Z626,Z5145,Z626,Z626⟩,⟨(R u96 Z1644 96),(R Z6002 u105 105),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2484 112),(R (R Z6937 u35 35) u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3613,(R Z7547 u105 105),Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5303,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z6308 u77 77) u89 89),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u55 (R u51 Z2794 51) 55),(R Z7093 u59 59),(R u55 (R u51 Z2794 51) 55),(R u55 (R u51 Z2794 51) 55)⟩,⟨Z3854,(R (R Z7725 u59 59) u89 89),Z3854,Z3854⟩⟩,⟨⟨(R u96 Z1229 96),Z5510,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6572 u35 35),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3109,(R (R (R Z7321 u19 19) u75 75) u89 89),Z3109,Z3109⟩,Z4909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4936,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1325,Z5577,Z1325,Z1325⟩,⟨(R (R Z2214 u35 35) u59 59),(R Z6652 u105 105),(R (R Z2214 u35 35) u59 59),(R (R Z2214 u35 35) u59 59)⟩,⟨Z3181,(R Z7357 u75 75),Z3181,Z3181⟩⟩,⟨⟨Z365,Z5033,Z365,Z365⟩,⟨(R u32 Z1533 32),Z5812,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2385 112),(R Z6817 u19 19),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3445,(R (R Z7466 u59 59) u77 77),Z3445,Z3445⟩⟩,⟨⟨(R Z721 u77 77),Z5199,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R Z1736 u33 33) u50 50),Z6062,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u116 Z2671 116),(R (R Z6969 u19 19) u59 59),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3668,(R Z7596 u19 19),Z3668,Z3668⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5365,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1966,Z6372,Z1966,Z1966⟩,⟨Z2959,Z7129,Z2959,Z2959⟩,⟨Z3879,(R Z7761 u59 59),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4952,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5636,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u112 Z2269 112),(R Z6724 u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7382 u75 75) u105 105),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u74 Z497 74),Z5067,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1576 32),Z5849,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2431 112),(R Z6848 u35 35),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3491,(R (R Z7494 u19 19) u105 105),Z3491,Z3491⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5237,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R (R Z1839 u35 35) u52 52),Z6130,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨Z2749,(R (R Z7053 u75 75) u77 77),Z2749,Z2749⟩,⟨Z3716,(R Z7624 u19 19),Z3716,Z3716⟩⟩,⟨⟨Z1140,Z5427,Z1140,Z1140⟩,⟨Z2014,(R Z6440 u19 19),Z2014,Z2014⟩,⟨Z2995,(R Z7155 u105 105),Z2995,Z2995⟩,⟨Z4773,(R Z7798 u105 105),Z4773,Z4773⟩⟩⟩,⟨⟨⟨Z262,Z4979,Z262,Z262⟩,⟨(R u96 Z1446 96),Z5707,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2308,(R (R Z6768 u75 75) u89 89),Z2308,Z2308⟩,⟨Z3326,(R (R Z7413 u19 19) u77 77),Z3326,Z3326⟩⟩,⟨⟨(R Z538 u9 9),Z5110,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1608 96),Z5958,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2472 112),Z6887,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3553,Z7530,Z3553,Z3553⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5270,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u116 Z1864 116),(R Z6274 u75 75),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2776,(R (R Z7075 u77 77) u105 105),Z2776,Z2776⟩,⟨Z3823,(R (R (R Z7703 u35 35) u59 59) u89 89),Z3823,Z3823⟩⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z5479,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u48 Z2050 48),(R Z6532 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3050 u115 115),(R (R (R Z7305 u59 59) u75 75) u77 77),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4857⟩⟩,⟨⟨⟨Z308,Z5002,Z308,Z308⟩,⟨(R u21 Z1486 21),Z5747,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R (R Z2347 u77 77) u105 105),(R Z6795 u89 89),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨Z3386,(R (R Z7444 u35 35) u77 77),Z3386,Z3386⟩⟩,⟨⟨Z633,Z5160,Z633,Z633⟩,⟨(R u96 Z1648 96),Z6020,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2508 113),(R Z6943 u77 77),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3617,Z7558,Z3617,Z3617⟩⟩,⟨⟨(R (R Z1014 u19 19) u52 52),Z5308,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨Z1924,(R (R Z6314 u35 35) u77 77),Z1924,Z1924⟩,⟨(R u55 (R u51 Z2804 51) 55),(R (R Z7098 u19 19) u35 35),(R u55 (R u51 Z2804 51) 55),(R u55 (R u51 Z2804 51) 55)⟩,⟨Z3861,(R Z7733 u35 35),Z3861,Z3861⟩⟩,⟨⟨(R u96 Z1238 96),Z5535,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2136,(R Z6592 u35 35),Z2136,Z2136⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R (R Z7325 u19 19) u75 75) u105 105),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4925,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1255,Z5541,Z1255,Z1255⟩,⟨(R Z2159 u10 10),(R Z6602 u105 105),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3139,(R (R Z7343 u75 75) u89 89),Z3139,Z3139⟩⟩,⟨⟨Z326,Z5009,Z326,Z326⟩,⟨(R (R Z1516 u77 77) u85 85),Z5785,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2352 48),Z6801,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3395,(R (R Z7451 u59 59) u77 77),Z3395,Z3395⟩⟩,⟨⟨(R Z644 u9 9),Z5183,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1653 96),(R Z6038 u75 75),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z6950 u35 35),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3633,(R (R (R Z7579 u19 19) u35 35) u89 89),Z3633,Z3633⟩⟩,⟨⟨(R u116 Z1019 116),Z5340,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1937,(R Z6332 u77 77),Z1937,Z1937⟩,⟨Z2840,(R (R Z7105 u19 19) u59 59),Z2840,Z2840⟩,⟨Z3868,(R Z7740 u35 35),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z153,Z4941,Z153,Z153⟩,⟨(R u74 Z1350 74),Z5583,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R Z2241 u75 75) u105 105),(R Z6702 u59 59),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨Z3207,(R (R Z7367 u35 35) u75 75),Z3207,Z3207⟩⟩,⟨⟨Z392,Z5053,Z392,Z392⟩,⟨(R u96 Z1548 96),Z5819,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2390 112),(R Z6834 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3452,(R (R Z7473 u77 77) u105 105),Z3452,Z3452⟩⟩,⟨⟨Z738,Z5212,Z738,Z738⟩,⟨Z1755,(R Z6076 u105 105),Z1755,Z1755⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z6987 u89 89),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,⟨Z3679,(R (R (R Z7603 u19 19) u35 35) u59 59),Z3679,Z3679⟩⟩,⟨⟨Z1095,Z5375,Z1095,Z1095⟩,⟨Z1972,Z6392,Z1972,Z1972⟩,⟨Z2978,Z7136,Z2978,Z2978⟩,⟨Z4733,(R Z7773 u35 35),Z4733,Z4733⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4967,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1419 32),Z5665,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2281 112),(R Z6735 u19 19),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7398 u19 19) u77 77),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z518,Z5072,Z518,Z518⟩,⟨(R u32 Z1581 32),Z5869,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2436 112),(R Z6855 u35 35),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3510,(R Z7512 u89 89),Z3510,Z3510⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5258,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u116 Z1847 116),(R Z6142 u105 105),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7059 u35 35) u75 75),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3758,(R (R Z7632 u19 19) u59 59),Z3758,Z3758⟩⟩,⟨⟨(R Z1145 u85 85),Z5453,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2025,(R Z6496 u89 89),Z2025,Z2025⟩,⟨Z3028,Z7171,Z3028,Z3028⟩,⟨Z4802,(R Z7810 u59 59),Z4802,Z4802⟩⟩⟩,⟨⟨⟨Z272,Z4988,Z272,Z272⟩,⟨(R u96 Z1457 96),Z5720,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2313,(R Z6779 u77 77),Z2313,Z2313⟩,⟨Z3335,(R (R Z7420 u19 19) u77 77),Z3335,Z3335⟩⟩,⟨⟨(R Z591 u10 10),Z5137,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1632 32),(R Z5978 u19 19),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2477 112),Z6896,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3564,(R (R Z7537 u35 35) u59 59),Z3564,Z3564⟩⟩,⟨⟨Z927,Z5283,Z927,Z927⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6290 u75 75),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2782,(R Z7084 u89 89),Z2782,Z2782⟩,⟨Z3828,(R (R Z7710 u59 59) u89 89),Z3828,Z3828⟩⟩,⟨⟨(R u32 Z1206 32),Z5490,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2067 112),(R Z6544 u105 105),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3078 u52 52),(R (R Z7311 u35 35) u75 75),(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z4900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4929,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5558,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2177 74),Z6620,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3155,(R (R Z7348 u75 75) u89 89),Z3155,Z3155⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5017,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1520 32),Z5798,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2362 48),(R Z6808 u19 19),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3425,(R (R Z7456 u35 35) u77 77),Z3425,Z3425⟩⟩,⟨⟨(R Z692 u10 10),Z5189,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1657 96),Z6046,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2555 113),Z6958,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3641,(R (R Z7587 u19 19) u89 89),Z3641,Z3641⟩⟩,⟨⟨(R u116 Z1025 116),Z5353,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1950,(R (R Z6344 u59 59) u77 77),Z1950,Z1950⟩,⟨(R Z2890 u119 119),(R Z7120 u89 89),(R Z2890 u119 119),(R Z2890 u119 119)⟩,⟨Z3872,(R Z7746 u59 59),Z3872,Z3872⟩⟩⟩,⟨⟨⟨Z164,Z4945,Z164,Z164⟩,⟨Z1363,Z5603,Z1363,Z1363⟩,⟨(R u48 Z2248 48),(R Z6712 u59 59),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u55 Z3225 55),(R Z7372 u75 75),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z405,Z5060,Z405,Z405⟩,⟨(R u96 Z1559 96),Z5833,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2405 48),(R Z6839 u35 35),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3458,(R (R Z7486 u59 59) u77 77),Z3458,Z3458⟩⟩,⟨⟨Z742,Z5224,Z742,Z742⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6110 u77 77),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u116 Z2680 116),(R Z7004 u35 35),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3701,(R Z7609 u19 19),Z3701,Z3701⟩⟩,⟨⟨(R u21 Z1105 21),Z5380,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u55 Z1980 55),Z6400,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨Z2985,(R Z7142 u35 35),Z2985,Z2985⟩,⟨Z4756,(R (R Z7779 u35 35) u105 105),Z4756,Z4756⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4971,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1426 32),Z5679,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2295,Z6740,Z2295,Z2295⟩,⟨Z3319,(R Z7403 u77 77),Z3319,Z3319⟩⟩,⟨⟨Z529,Z5083,Z529,Z529⟩,⟨(R u96 Z1601 96),(R Z5895 u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2461 48),(R Z6864 u105 105),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3519,(R Z7517 u89 89),Z3519,Z3519⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5263,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u116 Z1852 116),(R (R Z6242 u19 19) u75 75),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2764,(R (R Z7066 u59 59) u75 75),Z2764,Z2764⟩,⟨Z3762,(R Z7692 u89 89),Z3762,Z3762⟩⟩,⟨⟨(R u55 (R u21 Z1152 21) 55),Z5460,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u48 Z2035 48),(R Z6504 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3035,(R (R (R Z7296 u75 75) u77 77) u89 89),Z3035,Z3035⟩,⟨Z4812,(R Z7824 u105 105),Z4812,Z4812⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4994,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u21 Z1474 21),Z5730,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2329,(R (R Z6784 u35 35) u77 77),Z2329,Z2329⟩,⟨Z3343,(R (R (R Z7435 u35 35) u77 77) u89 89),Z3343,Z3343⟩⟩,⟨⟨Z620,Z5142,Z620,Z620⟩,⟨(R u32 Z1638 32),(R Z5995 u35 35),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2481 112),(R (R Z6933 u19 19) u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3578,Z7543,Z3578,Z3578⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5290,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1900,(R (R Z6298 u19 19) u77 77),Z1900,Z1900⟩,⟨Z2786,(R Z7088 u105 105),Z2786,Z2786⟩,⟨Z3832,(R (R (R Z7716 u59 59) u89 89) u105 105),Z3832,Z3832⟩⟩,⟨⟨(R u32 Z1218 32),Z5504,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2074 112),Z6566,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3101,(R Z7317 u75 75),Z3101,Z3101⟩,Z4905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4933,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1312,Z5565,Z1312,Z1312⟩,⟨(R u74 Z2182 74),(R Z6644 u105 105),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3163,(R (R Z7353 u35 35) u75 75),Z3163,Z3163⟩⟩,⟨⟨Z354,Z5028,Z354,Z354⟩,⟨(R u32 Z1530 32),Z5809,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2376 112),(R Z6813 u19 19),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3437,(R (R Z7461 u77 77) u105 105),Z3437,Z3437⟩⟩,⟨⟨(R Z697 u10 10),Z5196,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6052 u19 19),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u116 Z2668 116),(R Z6963 u19 19),(R u116 Z2668 116),(R u116 Z2668 116)⟩,⟨Z3661,(R Z7592 u19 19),Z3661,Z3661⟩⟩,⟨⟨(R u116 Z1034 116),Z5360,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1958,Z6362,Z1958,Z1958⟩,⟨(R (R Z2942 u89 89) u105 105),(R (R Z7126 u59 59) u89 89),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩,⟨Z3876,(R (R Z7752 u59 59) u105 105),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z187,Z4949,Z187,Z187⟩,⟨Z1395,Z5612,Z1395,Z1395⟩,⟨(R u48 Z2259 48),(R Z6718 u19 19),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3262 u119 119),(R (R Z7378 u75 75) u105 105),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u74 (R u73 Z491 73) 74),Z5064,(R u74 (R u73 Z491 73) 74),(R u74 (R u73 Z491 73) 74)⟩,⟨(R u32 Z1573 32),Z5845,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2428 112),Z6845,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3465,(R Z7491 u19 19),Z3465,Z3465⟩⟩,⟨⟨Z749,Z5233,Z749,Z749⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6125 u89 89),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2731 u85 85) u119 119),(R Z7017 u105 105),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z3708,(R (R Z7615 u19 19) u105 105),Z3708,Z3708⟩⟩,⟨⟨Z1133,Z5405,Z1133,Z1133⟩,⟨Z2004,(R Z6420 u19 19),Z2004,Z2004⟩,⟨Z2991,Z7147,Z2991,Z2991⟩,⟨Z4764,(R Z7790 u35 35),Z4764,Z4764⟩⟩⟩,⟨⟨⟨Z247,Z4976,Z247,Z247⟩,⟨(R u96 Z1440 96),Z5701,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2303,(R (R Z6764 u75 75) u77 77),Z2303,Z2303⟩,⟨Z3323,(R (R Z7409 u59 59) u77 77),Z3323,Z3323⟩⟩,⟨⟨(R Z533 u9 9),Z5100,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1605 96),Z5951,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2467 48),Z6877,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3525,(R Z7522 u35 35),Z3525,Z3525⟩⟩,⟨⟨(R Z904 u17 17),Z5267,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u116 Z1858 116),(R (R Z6258 u35 35) u75 75),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2771,(R Z7072 u77 77),Z2771,Z2771⟩,⟨Z3813,(R (R (R Z7698 u35 35) u89 89) u105 105),Z3813,Z3813⟩⟩,⟨⟨Z1180,Z5476,Z1180,Z1180⟩,⟨(R u48 Z2045 48),(R Z6522 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3046 u115 115),(R (R (R Z7300 u75 75) u77 77) u105 105),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4852⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4999,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u21 Z1483 21),Z5744,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R (R Z2344 u77 77) u105 105),(R Z6790 u77 77),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨Z3380,(R (R Z7441 u77 77) u89 89),Z3380,Z3380⟩⟩,⟨⟨Z627,Z5146,Z627,Z627⟩,⟨(R u96 Z1645 96),Z6010,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2485 112),(R Z6938 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3614,(R Z7549 u105 105),Z3614,Z3614⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5304,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6310 u77 77),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u55 Z2795 55),Z7094,(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3858,(R Z7726 u89 89),Z3858,Z3858⟩⟩,⟨⟨(R u96 Z1232 96),Z5520,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6574 u35 35) u105 105),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3115,(R (R Z7322 u19 19) u75 75),Z3115,Z3115⟩,Z4910⟩⟩⟩,⟨⟨⟨⟨(R (R Z113 u19 19) u35 35),Z4937,(R (R Z113 u19 19) u35 35),(R (R Z113 u19 19) u35 35)⟩,⟨(R Z1328 u10 10),Z5579,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2223,Z6680,Z2223,Z2223⟩,⟨Z3182,(R Z7359 u75 75),Z3182,Z3182⟩⟩,⟨⟨Z377,Z5034,Z377,Z377⟩,⟨(R u32 Z1534 32),Z5813,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2386 112),(R Z6829 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3446,(R Z7467 u77 77),Z3446,Z3446⟩⟩,⟨⟨Z724,Z5201,Z724,Z724⟩,⟨(R (R Z1737 u33 33) u50 50),Z6064,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u116 Z2672 116),(R Z6970 u19 19),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3670,(R (R Z7597 u19 19) u35 35),Z3670,Z3670⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5368,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1967,(R Z6374 u105 105),Z1967,Z1967⟩,⟨Z2962,(R Z7130 u105 105),Z2962,Z2962⟩,⟨Z3880,Z7762,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4953,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z1410 u75 75) u89 89),Z5648,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u112 Z2273 112),Z6728,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7389 u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u74 Z498 74),Z5068,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1577 32),Z5859,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2432 112),(R (R Z6849 u35 35) u105 105),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3493,(R Z7496 u19 19),Z3493,Z3493⟩⟩,⟨⟨(R Z774 u77 77),Z5242,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R Z1843 u35 35) u52 52),Z6132,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨Z2750,(R Z7054 u75 75),Z2750,Z2750⟩,⟨Z3733,(R (R Z7625 u19 19) u59 59),Z3733,Z3733⟩⟩,⟨⟨Z1141,Z5429,Z1141,Z1141⟩,⟨Z2016,(R (R Z6441 u19 19) u59 59),Z2016,Z2016⟩,⟨Z2996,(R (R Z7156 u59 59) u105 105),Z2996,Z2996⟩,⟨Z4775,(R Z7800 u105 105),Z4775,Z4775⟩⟩⟩,⟨⟨⟨Z263,Z4981,Z263,Z263⟩,⟨(R u96 Z1450 96),Z5710,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2309,(R (R Z6772 u75 75) u105 105),Z2309,Z2309⟩,⟨Z3327,(R (R (R Z7414 u19 19) u35 35) u77 77),Z3327,Z3327⟩⟩,⟨⟨Z565,Z5114,Z565,Z565⟩,⟨Z1624,(R Z5966 u75 75),Z1624,Z1624⟩,⟨(R u112 Z2473 112),(R Z6890 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3557,(R Z7531 u35 35),Z3557,Z3557⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5272,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1866,(R Z6282 u75 75),Z1866,Z1866⟩,⟨Z2777,(R Z7077 u77 77),Z2777,Z2777⟩,⟨Z3824,(R (R Z7704 u35 35) u89 89),Z3824,Z3824⟩⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z5480,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u112 Z2058 112),(R Z6534 u35 35),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3051 u115 115),(R (R Z7306 u75 75) u77 77),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4858⟩⟩,⟨⟨⟨Z309,Z5004,Z309,Z309⟩,⟨Z1489,Z5748,Z1489,Z1489⟩,⟨Z2348,Z6796,Z2348,Z2348⟩,⟨Z3388,(R Z7445 u77 77),Z3388,Z3388⟩⟩,⟨⟨Z634,Z5164,Z634,Z634⟩,⟨(R u96 Z1649 96),(R Z6022 u59 59),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2515 113),(R Z6945 u77 77),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3618,(R Z7559 u59 59),Z3618,Z3618⟩⟩,⟨⟨(R Z1015 u52 52),Z5309,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1925,(R Z6318 u77 77),Z1925,Z1925⟩,⟨(R u55 (R u51 Z2805 51) 55),(R Z7099 u19 19),(R u55 (R u51 Z2805 51) 55),(R u55 (R u51 Z2805 51) 55)⟩,⟨Z3862,(R (R Z7734 u35 35) u105 105),Z3862,Z3862⟩⟩,⟨⟨(R u96 Z1241 96),Z5537,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2138,(R (R Z6594 u35 35) u59 59),Z2138,Z2138⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7327 u19 19) u75 75),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4926,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5543,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R Z2161 u10 10),(R Z6604 u105 105),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3152,(R (R (R Z7344 u35 35) u75 75) u89 89),Z3152,Z3152⟩⟩,⟨⟨Z336,Z5010,Z336,Z336⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5792,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2359 48),Z6803,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3397,(R Z7452 u77 77),Z3397,Z3397⟩⟩,⟨⟨Z671,Z5184,Z671,Z671⟩,⟨(R u96 Z1654 96),(R Z6042 u77 77),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z6952 u105 105),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3635,(R (R Z7580 u19 19) u89 89),Z3635,Z3635⟩⟩,⟨⟨(R u116 Z1022 116),Z5342,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1943,(R Z6338 u77 77),Z1943,Z1943⟩,⟨(R u55 Z2843 55),(R Z7106 u19 19),(R u55 Z2843 55),(R u55 Z2843 55)⟩,⟨Z3869,(R Z7741 u105 105),Z3869,Z3869⟩⟩⟩,⟨⟨⟨Z154,Z4942,Z154,Z154⟩,⟨(R u74 Z1353 74),Z5585,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2242,(R Z6704 u59 59),Z2242,Z2242⟩,⟨Z3208,(R (R (R Z7368 u35 35) u59 59) u75 75),Z3208,Z3208⟩⟩,⟨⟨Z401,Z5057,Z401,Z401⟩,⟨(R u96 Z1556 96),Z5830,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2401,(R Z6836 u89 89),Z2401,Z2401⟩,⟨Z3454,(R Z7480 u77 77),Z3454,Z3454⟩⟩,⟨⟨Z739,Z5217,Z739,Z739⟩,⟨(R Z1759 u97 97),Z6084,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z6992 u35 35),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,⟨Z3684,(R (R Z7604 u19 19) u35 35),Z3684,Z3684⟩⟩,⟨⟨(R u21 Z1096 21),Z5376,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1974,(R Z6394 u59 59),Z1974,Z1974⟩,⟨Z2979,(R Z7137 u35 35),Z2979,Z2979⟩,⟨Z4740,(R (R Z7774 u35 35) u59 59),Z4740,Z4740⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4968,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1420 32),Z5666,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2285 112),(R Z6737 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7400 u77 77) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z519,Z5074,Z519,Z519⟩,⟨(R u32 Z1582 32),Z5870,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2456 48),(R Z6856 u105 105),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3512,(R (R Z7513 u35 35) u89 89),Z3512,Z3512⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5259,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1848,Z6158,Z1848,Z1848⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7060 u75 75),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3759,(R (R Z7688 u35 35) u89 89),Z3759,Z3759⟩⟩,⟨⟨(R Z1146 u85 85),Z5455,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2027 u119 119),(R (R Z6498 u35 35) u89 89),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3029,(R Z7172 u59 59),Z3029,Z3029⟩,⟨Z4804,Z7811,Z4804,Z4804⟩⟩⟩,⟨⟨⟨Z287,Z4991,Z287,Z287⟩,⟨(R u96 Z1458 96),Z5724,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2314,(R (R Z6780 u19 19) u77 77),Z2314,Z2314⟩,⟨Z3337,(R (R (R Z7421 u19 19) u59 59) u77 77),Z3337,Z3337⟩⟩,⟨⟨(R u74 Z605 74),Z5138,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1633 32),Z5990,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2478 112),Z6898,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3566,(R Z7538 u35 35),Z3566,Z3566⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5284,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6294 u77 77),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2783,Z7085,Z2783,Z2783⟩,⟨Z3829,(R Z7711 u89 89),Z3829,Z3829⟩⟩,⟨⟨(R u32 Z1209 32),Z5493,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2070 112),Z6552,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u116 Z3080 116),(R Z7312 u75 75),(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z4902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4930,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1307,Z5559,Z1307,Z1307⟩,⟨Z2179,(R Z6624 u59 59),Z2179,Z2179⟩,⟨Z3156,(R (R Z7350 u75 75) u89 89),Z3156,Z3156⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5018,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1521 32),Z5801,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2363 48),(R (R Z6809 u19 19) u35 35),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3433,(R (R Z7458 u35 35) u77 77),Z3433,Z3433⟩⟩,⟨⟨(R Z693 u10 10),Z5193,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1658 96),Z6047,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2556 113),(R (R Z6960 u19 19) u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3653,(R (R Z7588 u19 19) u35 35),Z3653,Z3653⟩⟩,⟨⟨(R u116 Z1028 116),Z5355,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1954,(R Z6346 u77 77),Z1954,Z1954⟩,⟨(R u113 Z2921 113),(R (R Z7121 u89 89) u105 105),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3873,Z7747,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z184,Z4946,Z184,Z184⟩,⟨Z1372,Z5607,Z1372,Z1372⟩,⟨(R u48 Z2249 48),Z6713,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u55 Z3226 55),(R Z7374 u75 75),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨(R u74 (R u73 Z486 73) 74),Z5061,(R u74 (R u73 Z486 73) 74),(R u74 (R u73 Z486 73) 74)⟩,⟨(R u96 Z1560 96),Z5834,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2407 48),Z6840,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3460,(R Z7487 u77 77),Z3460,Z3460⟩⟩,⟨⟨Z743,Z5225,Z743,Z743⟩,⟨Z1796,Z6114,Z1796,Z1796⟩,⟨(R u113 Z2712 113),(R Z7006 u35 35),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3703,(R (R Z7610 u19 19) u59 59),Z3703,Z3703⟩⟩,⟨⟨Z1113,Z5394,Z1113,Z1113⟩,⟨(R u55 Z1993 55),(R (R Z6406 u19 19) u89 89),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2988,(R (R Z7143 u35 35) u59 59),Z2988,Z2988⟩,⟨Z4757,(R (R (R Z7780 u35 35) u59 59) u105 105),Z4757,Z4757⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4972,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1430 32),Z5683,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2300,(R Z6741 u105 105),Z2300,Z2300⟩,⟨Z3320,(R (R Z7404 u77 77) u105 105),Z3320,Z3320⟩⟩,⟨⟨Z530,Z5091,Z530,Z530⟩,⟨(R u96 Z1602 96),Z5934,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2462 48),(R Z6866 u105 105),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3521,(R Z7519 u89 89),Z3521,Z3521⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5264,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1853,(R (R Z6244 u19 19) u75 75),Z1853,Z1853⟩,⟨Z2768,(R Z7068 u77 77),Z2768,Z2768⟩,⟨Z3763,(R (R Z7695 u59 59) u89 89),Z3763,Z3763⟩⟩,⟨⟨(R u21 Z1162 21),Z5461,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u48 Z2039 48),(R (R Z6506 u89 89) u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3037,(R (R Z7297 u75 75) u77 77),Z3037,Z3037⟩,⟨Z4827,(R Z7848 u59 59),Z4827,Z4827⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4995,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1476,Z5731,Z1476,Z1476⟩,⟨Z2335,(R Z6785 u77 77),Z2335,Z2335⟩,⟨Z3352,(R (R Z7436 u77 77) u89 89),Z3352,Z3352⟩⟩,⟨⟨Z621,Z5143,Z621,Z621⟩,⟨(R u32 Z1642 32),(R Z5996 u35 35),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2482 112),(R (R Z6935 u77 77) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3589,(R Z7544 u59 59),Z3589,Z3589⟩⟩,⟨⟨Z967,Z5293,Z967,Z967⟩,⟨Z1905,(R (R Z6299 u19 19) u77 77),Z1905,Z1905⟩,⟨(R u55 (R u51 Z2792 51) 55),Z7090,(R u55 (R u51 Z2792 51) 55),(R u55 (R u51 Z2792 51) 55)⟩,⟨Z3848,(R (R Z7717 u89 89) u105 105),Z3848,Z3848⟩⟩,⟨⟨(R u32 Z1219 32),Z5505,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2076 112),Z6568,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3105,(R (R Z7318 u59 59) u75 75),Z3105,Z3105⟩,Z4907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4934,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1314,Z5568,Z1314,Z1314⟩,⟨(R Z2183 u105 105),(R (R Z6648 u59 59) u105 105),(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3165,(R Z7354 u75 75),Z3165,Z3165⟩⟩,⟨⟨Z359,Z5030,Z359,Z359⟩,⟨(R u32 Z1531 32),Z5810,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2377 112),(R Z6815 u19 19),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3439,(R Z7463 u77 77),Z3439,Z3439⟩⟩,⟨⟨(R u74 Z714 74),Z5197,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1734 u33 33),(R Z6058 u89 89),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u116 Z2669 116),(R (R Z6964 u19 19) u105 105),(R u116 Z2669 116),(R u116 Z2669 116)⟩,⟨Z3665,(R Z7594 u19 19),Z3665,Z3665⟩⟩,⟨⟨Z1036,Z5362,Z1036,Z1036⟩,⟨Z1959,Z6364,Z1959,Z1959⟩,⟨Z2946,(R Z7127 u89 89),Z2946,Z2946⟩,⟨Z3877,(R Z7753 u105 105),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4950,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1404,Z5621,Z1404,Z1404⟩,⟨(R u48 Z2260 48),Z6721,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3264,(R (R Z7380 u75 75) u105 105),Z3264,Z3264⟩⟩,⟨⟨(R u74 (R u73 Z492 73) 74),Z5065,(R u74 (R u73 Z492 73) 74),(R u74 (R u73 Z492 73) 74)⟩,⟨(R u32 Z1574 32),Z5846,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2429 112),(R Z6846 u59 59),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3467,(R (R Z7492 u19 19) u35 35),Z3467,Z3467⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5234,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6126 u89 89),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2734,(R Z7029 u59 59),Z2734,Z2734⟩,⟨Z3710,(R (R (R Z7616 u19 19) u59 59) u105 105),Z3710,Z3710⟩⟩,⟨⟨Z1137,Z5414,Z1137,Z1137⟩,⟨Z2007,(R (R Z6422 u19 19) u105 105),Z2007,Z2007⟩,⟨Z2993,Z7149,Z2993,Z2993⟩,⟨Z4766,(R (R Z7794 u35 35) u59 59),Z4766,Z4766⟩⟩⟩,⟨⟨⟨Z258,Z4977,Z258,Z258⟩,⟨(R u96 Z1444 96),Z5704,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2304,(R Z6765 u75 75),Z2304,Z2304⟩,⟨Z3324,(R Z7410 u77 77),Z3324,Z3324⟩⟩,⟨⟨(R Z534 u9 9),Z5101,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1606 96),Z5954,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2468 48),Z6882,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3531,Z7523,Z3531,Z3531⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5268,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u116 Z1860 116),(R Z6262 u75 75),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2774,(R (R Z7073 u35 35) u77 77),Z2774,Z2774⟩,⟨Z3816,(R (R Z7700 u35 35) u89 89),Z3816,Z3816⟩⟩,⟨⟨Z1191,Z5477,Z1191,Z1191⟩,⟨(R u48 Z2047 48),(R Z6524 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3047 u115 115),(R (R Z7302 u75 75) u77 77),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4854⟩⟩,⟨⟨⟨Z300,Z5000,Z300,Z300⟩,⟨(R u21 Z1484 21),Z5745,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R Z2345 u77 77),(R Z6792 u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3384,(R (R (R Z7442 u59 59) u77 77) u89 89),Z3384,Z3384⟩⟩,⟨⟨Z628,Z5147,Z628,Z628⟩,⟨(R u96 Z1646 96),Z6012,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2487 112),(R (R Z6939 u77 77) u105 105),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3615,(R (R Z7550 u59 59) u105 105),Z3615,Z3615⟩⟩,⟨⟨Z989,Z5305,Z989,Z989⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6311 u77 77),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u55 Z2796 55),(R (R Z7096 u19 19) u89 89),(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3859,(R (R Z7730 u59 59) u89 89),Z3859,Z3859⟩⟩,⟨⟨(R u96 Z1235 96),Z5528,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6584 u35 35),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3121,(R (R (R Z7323 u19 19) u35 35) u75 75),Z3121,Z3121⟩,Z4911⟩⟩⟩,⟨⟨⟨⟨Z141,Z4938,Z141,Z141⟩,⟨(R Z1330 u10 10),Z5580,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2232,(R Z6684 u59 59),Z2232,Z2232⟩,⟨Z3184,(R (R Z7362 u35 35) u75 75),Z3184,Z3184⟩⟩,⟨⟨Z378,Z5035,Z378,Z378⟩,⟨(R u32 Z1535 32),Z5814,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2387 112),(R (R Z6830 u35 35) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3447,(R (R Z7469 u77 77) u105 105),Z3447,Z3447⟩⟩,⟨⟨Z735,Z5203,Z735,Z735⟩,⟨Z1749,(R Z6066 u35 35),Z1749,Z1749⟩,⟨(R u116 Z2673 116),(R Z6982 u89 89),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3672,(R (R (R Z7598 u19 19) u35 35) u105 105),Z3672,Z3672⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5372,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1969,(R Z6376 u105 105),Z1969,Z1969⟩,⟨Z2965,Z7132,Z2965,Z2965⟩,⟨Z3881,(R Z7768 u59 59),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4955,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R Z1412 u75 75) u89 89),Z5649,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u112 Z2274 112),Z6730,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7390 u59 59) u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u74 Z501 74),Z5069,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1578 32),Z5862,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2433 112),(R Z6851 u35 35),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3495,(R Z7498 u19 19),Z3495,Z3495⟩⟩,⟨⟨(R Z775 u75 75),Z5247,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R Z1844 u52 52),(R Z6134 u35 35),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2754,(R (R Z7055 u19 19) u75 75),Z2754,Z2754⟩,⟨Z3735,(R Z7626 u19 19),Z3735,Z3735⟩⟩,⟨⟨(R Z1142 u85 85),Z5430,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2018,(R (R Z6444 u19 19) u59 59),Z2018,Z2018⟩,⟨Z2997,(R Z7157 u105 105),Z2997,Z2997⟩,⟨Z4779,(R (R Z7801 u59 59) u105 105),Z4779,Z4779⟩⟩⟩,⟨⟨⟨Z267,Z4983,Z267,Z267⟩,⟨(R u96 Z1451 96),Z5711,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2310,(R Z6776 u75 75),Z2310,Z2310⟩,⟨Z3328,(R (R Z7415 u19 19) u77 77),Z3328,Z3328⟩⟩,⟨⟨(R Z586 u10 10),Z5122,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u32 Z1627 32),(R Z5970 u77 77),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2474 112),Z6891,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3559,(R (R Z7532 u35 35) u105 105),Z3559,Z3559⟩⟩,⟨⟨Z920,Z5274,Z920,Z920⟩,⟨Z1871,(R Z6284 u75 75),Z1871,Z1871⟩,⟨Z2778,(R Z7079 u77 77),Z2778,Z2778⟩,⟨Z3825,(R (R Z7705 u89 89) u105 105),Z3825,Z3825⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5484,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u112 Z2061 112),(R Z6535 u35 35),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3052,(R (R Z7307 u19 19) u75 75),Z3052,Z3052⟩,Z4875⟩⟩,⟨⟨⟨Z310,Z5006,Z310,Z310⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5749,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2349 48),(R Z6797 u35 35),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3392,(R (R Z7446 u77 77) u105 105),Z3392,Z3392⟩⟩,⟨⟨(R Z639 u9 9),Z5167,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1650 96),Z6026,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z6946 u19 19),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3619,Z7560,Z3619,Z3619⟩⟩,⟨⟨Z1016,Z5312,Z1016,Z1016⟩,⟨Z1930,(R (R Z6322 u77 77) u105 105),Z1930,Z1930⟩,⟨(R u55 (R u51 Z2806 51) 55),(R (R Z7100 u19 19) u105 105),(R u55 (R u51 Z2806 51) 55),(R u55 (R u51 Z2806 51) 55)⟩,⟨Z3863,(R Z7736 u35 35),Z3863,Z3863⟩⟩,⟨⟨(R u96 Z1242 96),Z5538,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2141,(R (R Z6596 u35 35) u59 59),Z2141,Z2141⟩,⟨Z3132,(R (R Z7329 u19 19) u75 75),Z3132,Z3132⟩,Z4922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4927,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5554,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2162 u10 10),Z6610,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3153,(R (R Z7345 u75 75) u89 89),Z3153,Z3153⟩⟩,⟨⟨Z346,Z5011,Z346,Z346⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5794,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2360 48),Z6805,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3399,(R (R Z7453 u35 35) u77 77),Z3399,Z3399⟩⟩,⟨⟨Z679,Z5185,Z679,Z679⟩,⟨(R u96 Z1655 96),(R Z6043 u77 77),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2553 113),Z6954,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3637,(R (R (R Z7581 u19 19) u89 89) u105 105),Z3637,Z3637⟩⟩,⟨⟨Z1023,Z5344,Z1023,Z1023⟩,⟨Z1946,(R Z6340 u77 77),Z1946,Z1946⟩,⟨(R u55 Z2844 55),(R Z7118 u89 89),(R u55 Z2844 55),(R u55 Z2844 55)⟩,⟨Z3870,Z7743,Z3870,Z3870⟩⟩⟩,⟨⟨⟨Z158,Z4943,Z158,Z158⟩,⟨(R Z1355 u89 89),Z5586,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2243 48),Z6708,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3210,(R (R Z7369 u35 35) u75 75),Z3210,Z3210⟩⟩,⟨⟨Z403,Z5058,Z403,Z403⟩,⟨(R u96 Z1557 96),Z5831,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2402 48),(R (R Z6837 u59 59) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3455,(R (R Z7481 u59 59) u77 77),Z3455,Z3455⟩⟩,⟨⟨Z740,Z5220,Z740,Z740⟩,⟨(R (R Z1761 u66 66) u97 97),Z6092,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u116 (R Z2678 u115 115) 116),Z6996,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,⟨Z3697,(R (R Z7605 u19 19) u105 105),Z3697,Z3697⟩⟩,⟨⟨(R u21 Z1101 21),Z5377,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1976,(R Z6396 u59 59),Z1976,Z1976⟩,⟨Z2983,(R (R Z7138 u35 35) u105 105),Z2983,Z2983⟩,⟨Z4751,(R Z7775 u35 35),Z4751,Z4751⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4969,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1424 32),Z5667,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2286 112),Z6738,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3317,(R Z7401 u77 77),Z3317,Z3317⟩⟩,⟨⟨Z520,Z5077,Z520,Z520⟩,⟨(R u96 Z1599 96),Z5871,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2457 48),Z6858,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3514,(R Z7514 u89 89),Z3514,Z3514⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5261,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u116 Z1850 116),(R (R Z6234 u75 75) u77 77),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2762,(R (R Z7061 u75 75) u105 105),Z2762,Z2762⟩,⟨Z3760,(R Z7689 u89 89),Z3760,Z3760⟩⟩,⟨⟨Z1147,Z5458,Z1147,Z1147⟩,⟨(R Z2028 u119 119),(R (R Z6500 u35 35) u89 89),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3031,(R (R Z7293 u75 75) u77 77),Z3031,Z3031⟩,⟨Z4808,(R Z7815 u59 59),Z4808,Z4808⟩⟩⟩,⟨⟨⟨Z289,Z4992,Z289,Z289⟩,⟨Z1466,Z5727,Z1466,Z1466⟩,⟨Z2315,(R (R Z6782 u77 77) u89 89),Z2315,Z2315⟩,⟨Z3339,(R (R Z7422 u19 19) u77 77),Z3339,Z3339⟩⟩,⟨⟨(R u74 Z606 74),Z5139,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1635 32),Z5992,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2479 112),(R Z6899 u59 59),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3572,(R Z7539 u105 105),Z3572,Z3572⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5287,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6296 u77 77),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2784,(R Z7086 u35 35),Z2784,Z2784⟩,⟨Z3830,(R (R Z7713 u89 89) u105 105),Z3830,Z3830⟩⟩,⟨⟨(R u32 Z1215 32),Z5499,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2071 112),Z6560,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u116 Z3086 116),(R (R Z7313 u75 75) u105 105),(R u116 Z3086 116),(R u116 Z3086 116)⟩,Z4903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4931,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1309,Z5562,Z1309,Z1309⟩,⟨(R u74 Z2180 74),Z6628,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3157,(R (R (R Z7351 u59 59) u75 75) u89 89),Z3157,Z3157⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5019,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1522 32),Z5805,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2364 48),(R Z6810 u19 19),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3434,(R (R (R Z7459 u35 35) u59 59) u77 77),Z3434,Z3434⟩⟩,⟨⟨(R Z694 u10 10),Z5194,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1712,Z6048,Z1712,Z1712⟩,⟨(R u113 Z2557 113),(R Z6961 u19 19),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3656,(R Z7589 u19 19),Z3656,Z3656⟩⟩,⟨⟨(R u116 Z1030 116),Z5356,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1956,(R Z6348 u77 77),Z1956,Z1956⟩,⟨(R u113 Z2924 113),(R Z7123 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3874,(R Z7749 u105 105),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z185,Z4947,Z185,Z185⟩,⟨(R Z1383 u59 59),Z5610,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u48 Z2254 48),(R Z6716 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3234 u59 59),(R (R Z7375 u59 59) u75 75),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨(R u74 (R u73 Z488 73) 74),Z5062,(R u74 (R u73 Z488 73) 74),(R u74 (R u73 Z488 73) 74)⟩,⟨(R u96 Z1561 96),Z5836,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2408 48),(R Z6841 u105 105),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3462,(R (R Z7488 u59 59) u77 77),Z3462,Z3462⟩⟩,⟨⟨Z747,Z5230,Z747,Z747⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6118 u19 19),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2713 113),(R (R Z7007 u35 35) u59 59),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3704,(R Z7611 u19 19),Z3704,Z3704⟩⟩,⟨⟨Z1114,Z5397,Z1114,Z1114⟩,⟨(R u55 Z1997 55),(R Z6410 u19 19),(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨Z2989,(R Z7144 u35 35),Z2989,Z2989⟩,⟨Z4762,(R (R Z7781 u35 35) u105 105),Z4762,Z4762⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4973,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1431 32),Z5692,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2301,Z6743,Z2301,Z2301⟩,⟨Z3321,(R Z7406 u77 77),Z3321,Z3321⟩⟩,⟨⟨Z531,Z5093,Z531,Z531⟩,⟨(R u96 Z1603 96),Z5942,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2463 48),(R (R Z6867 u59 59) u105 105),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3522,(R (R Z7520 u59 59) u89 89),Z3522,Z3522⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5265,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u116 Z1854 116),(R (R Z6250 u75 75) u89 89),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2769,(R (R Z7069 u19 19) u77 77),Z2769,Z2769⟩,⟨Z3764,(R Z7696 u89 89),Z3764,Z3764⟩⟩,⟨⟨(R u55 (R u21 Z1163 21) 55),Z5463,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R u48 Z2041 48),(R (R Z6508 u89 89) u105 105),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3041,(R (R (R Z7298 u35 35) u75 75) u77 77),Z3041,Z3041⟩,Z4848⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4996,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u21 Z1477 21),Z5733,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R Z2342 u105 105),(R (R Z6786 u77 77) u105 105),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3375,(R (R (R Z7437 u77 77) u89 89) u105 105),Z3375,Z3375⟩⟩,⟨⟨Z622,Z5144,Z622,Z622⟩,⟨(R u96 Z1643 96),Z5997,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2483 112),(R Z6936 u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3591,Z7545,Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5298,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1911,(R (R Z6306 u77 77) u89 89),Z1911,Z1911⟩,⟨(R u55 (R u51 Z2793 51) 55),Z7092,(R u55 (R u51 Z2793 51) 55),(R u55 (R u51 Z2793 51) 55)⟩,⟨Z3849,(R Z7724 u89 89),Z3849,Z3849⟩⟩,⟨⟨(R u32 Z1221 32),Z5508,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2084,(R Z6570 u35 35),Z2084,Z2084⟩,⟨Z3108,(R Z7319 u75 75),Z3108,Z3108⟩,Z4908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4935,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1316,Z5571,Z1316,Z1316⟩,⟨Z2189,(R Z6650 u105 105),Z2189,Z2189⟩,⟨Z3176,(R (R Z7355 u75 75) u105 105),Z3176,Z3176⟩⟩,⟨⟨Z360,Z5031,Z360,Z360⟩,⟨(R u32 Z1532 32),Z5811,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2378 112),(R (R Z6816 u19 19) u59 59),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3443,(R Z7465 u77 77),Z3443,Z3443⟩⟩,⟨⟨(R u74 Z715 74),Z5198,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6060 u89 89),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u116 Z2670 116),(R Z6968 u19 19),(R u116 Z2670 116),(R u116 Z2670 116)⟩,⟨Z3666,(R (R Z7595 u19 19) u59 59),Z3666,Z3666⟩⟩,⟨⟨(R u21 Z1044 21),Z5363,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1960,(R Z6368 u35 35),Z1960,Z1960⟩,⟨Z2958,(R Z7128 u35 35),Z2958,Z2958⟩,⟨Z3878,Z7760,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4951,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1407 u75 75) u89 89),Z5624,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u48 Z2261 48),(R Z6722 u35 35),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7381 u59 59) u75 75) u105 105),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u74 (R u73 Z495 73) 74),Z5066,(R u74 (R u73 Z495 73) 74),(R u74 (R u73 Z495 73) 74)⟩,⟨(R u32 Z1575 32),Z5848,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2430 112),Z6847,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3488,(R Z7493 u19 19),Z3488,Z3488⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5236,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨Z1818,(R Z6127 u89 89),Z1818,Z1818⟩,⟨Z2748,(R Z7034 u59 59),Z2748,Z2748⟩,⟨Z3715,(R (R Z7617 u19 19) u105 105),Z3715,Z3715⟩⟩,⟨⟨Z1138,Z5423,Z1138,Z1138⟩,⟨Z2010,(R (R Z6424 u19 19) u105 105),Z2010,Z2010⟩,⟨Z2994,(R Z7153 u105 105),Z2994,Z2994⟩,⟨Z4767,(R Z7795 u35 35),Z4767,Z4767⟩⟩⟩,⟨⟨⟨Z261,Z4978,Z261,Z261⟩,⟨(R u96 Z1445 96),Z5706,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2305,(R (R Z6766 u19 19) u75 75),Z2305,Z2305⟩,⟨Z3325,(R (R (R Z7412 u19 19) u77 77) u89 89),Z3325,Z3325⟩⟩,⟨⟨(R Z536 u9 9),Z5104,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1607 96),Z5956,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2471 48),(R Z6885 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3533,(R Z7524 u105 105),Z3533,Z3533⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5269,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u116 Z1863 116),(R (R Z6266 u75 75) u105 105),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2775,(R Z7074 u77 77),Z2775,Z2775⟩,⟨Z3817,(R (R Z7702 u35 35) u89 89),Z3817,Z3817⟩⟩,⟨⟨(R Z1195 u85 85),Z5478,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2048 48),(R (R Z6528 u59 59) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3049 u115 115),(R (R Z7304 u75 75) u77 77),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4855⟩⟩,⟨⟨⟨Z305,Z5001,Z305,Z305⟩,⟨Z1485,Z5746,Z1485,Z1485⟩,⟨(R (R Z2346 u77 77) u105 105),(R Z6793 u19 19),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨Z3385,(R (R Z7443 u77 77) u89 89),Z3385,Z3385⟩⟩,⟨⟨Z632,Z5152,Z632,Z632⟩,⟨(R u96 Z1647 96),Z6018,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2507 113),(R Z6941 u77 77),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3616,(R Z7551 u105 105),Z3616,Z3616⟩⟩,⟨⟨Z1001,Z5306,Z1001,Z1001⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6312 u77 77),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u55 Z2797 55),(R Z7097 u19 19),(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3860,(R (R Z7732 u59 59) u89 89),Z3860,Z3860⟩⟩,⟨⟨(R u96 Z1236 96),Z5534,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6590 u35 35),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7324 u19 19) u75 75),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,Z4913⟩⟩⟩,⟨⟨⟨⟨Z146,Z4939,Z146,Z146⟩,⟨(R Z1333 u10 10),Z5581,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z2238 u75 75) u105 105),Z6686,(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3189,(R (R (R Z7363 u35 35) u75 75) u105 105),Z3189,Z3189⟩⟩,⟨⟨Z379,Z5036,Z379,Z379⟩,⟨(R u96 Z1546 96),Z5815,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2388 112),(R Z6831 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3449,(R (R Z7471 u77 77) u105 105),Z3449,Z3449⟩⟩,⟨⟨Z736,Z5205,Z736,Z736⟩,⟨Z1750,(R Z6068 u35 35),Z1750,Z1750⟩,⟨(R u116 Z2674 116),(R (R Z6983 u35 35) u89 89),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3675,(R (R Z7600 u19 19) u35 35),Z3675,Z3675⟩⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5373,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1970,Z6384,Z1970,Z1970⟩,⟨(R (R Z2970 u50 50) u57 57),Z7134,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3885,(R (R Z7769 u35 35) u105 105),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4961,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1413,Z5658,Z1413,Z1413⟩,⟨(R u112 Z2275 112),(R Z6733 u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7391 u75 75),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u74 Z504 74),Z5070,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1579 32),Z5864,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2434 112),(R Z6853 u35 35),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3496,(R (R Z7499 u19 19) u59 59),Z3496,Z3496⟩⟩,⟨⟨Z777,Z5253,Z777,Z777⟩,⟨Z1845,(R Z6136 u35 35),Z1845,Z1845⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z7057 u75 75) u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3741,(R (R Z7630 u19 19) u59 59),Z3741,Z3741⟩⟩,⟨⟨(R Z1143 u85 85),Z5440,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2021,(R Z6448 u19 19),Z2021,Z2021⟩,⟨Z2998,Z7164,Z2998,Z2998⟩,⟨Z4782,(R Z7802 u105 105),Z4782,Z4782⟩⟩⟩,⟨⟨⟨Z268,Z4985,Z268,Z268⟩,⟨(R u96 Z1452 96),Z5712,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2311,(R (R Z6777 u59 59) u75 75),Z2311,Z2311⟩,⟨Z3331,(R (R (R Z7416 u19 19) u77 77) u105 105),Z3331,Z3331⟩⟩,⟨⟨(R Z588 u10 10),Z5127,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1628 32),Z5974,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2475 112),(R Z6892 u35 35),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3560,(R Z7534 u35 35),Z3560,Z3560⟩⟩,⟨⟨Z922,Z5275,Z922,Z922⟩,⟨Z1873,(R (R Z6286 u59 59) u75 75),Z1873,Z1873⟩,⟨Z2780,(R (R Z7080 u59 59) u77 77),Z2780,Z2780⟩,⟨Z3826,(R Z7707 u89 89),Z3826,Z3826⟩⟩,⟨⟨(R Z1199 u119 119),Z5486,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2064 112),Z6540,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3075 u59 59),(R (R Z7309 u75 75) u89 89),(R Z3075 u59 59),(R Z3075 u59 59)⟩,Z4894⟩⟩,⟨⟨⟨Z318,Z5007,Z318,Z318⟩,⟨(R (R Z1514 u85 85) u89 89),Z5752,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2350 48),Z6798,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3393,(R Z7448 u77 77),Z3393,Z3393⟩⟩,⟨⟨(R Z640 u9 9),Z5173,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1651 96),Z6028,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z6948 u89 89),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3620,(R Z7566 u59 59),Z3620,Z3620⟩⟩,⟨⟨Z1017,Z5327,Z1017,Z1017⟩,⟨Z1931,(R (R Z6324 u77 77) u105 105),Z1931,Z1931⟩,⟨(R u55 Z2807 55),(R Z7102 u19 19),(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z3864,(R Z7738 u35 35),Z3864,Z3864⟩⟩,⟨⟨(R u96 Z1244 96),Z5539,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2144,(R Z6599 u35 35),Z2144,Z2144⟩,⟨Z3133,(R (R (R Z7330 u19 19) u59 59) u75 75),Z3133,Z3133⟩,Z4923⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30948 ok30948)
