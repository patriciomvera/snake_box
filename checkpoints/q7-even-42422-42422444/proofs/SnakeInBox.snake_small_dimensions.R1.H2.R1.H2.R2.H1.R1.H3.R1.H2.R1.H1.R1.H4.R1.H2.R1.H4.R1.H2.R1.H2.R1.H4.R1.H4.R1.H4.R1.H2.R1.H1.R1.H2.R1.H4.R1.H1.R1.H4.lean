import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s32803 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3309933) (lf 2113540) (lf 2113540)) (node (lf 32439284441139) (lf 8043681222930297585694) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465169) (lf 1098993768604794962) (lf 5436465169) (lf 5436465169)) (lf 1974385)) (node (node (lf 114361021759633) (lf 7600977371862391160848) (lf 114361021759633) (lf 114361021759633)) (node (lf 12416622761) (lf 8043618181331607306286) (lf 12416622761) (lf 12416622761)) (node (lf 12617996333166656897046) (lf 6567707499954620760076) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 69827377979451)) (node (node (lf 85837127537679366701088780) (lf 7379517368183718068248) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4228341807) (lf 765700456734605324) (lf 4228341807) (lf 4228341807)) (node (lf 6241869853) (lf 8707601874500905631764) (lf 6241869853) (lf 6241869853)) (lf 3227907)) (node (node (lf 163831125229611) (lf 7896026204447548293148) (lf 163831125229611) (lf 163831125229611)) (node (lf 4899512329) (lf 909815645750247450) (lf 4899512329) (lf 4899512329)) (node (lf 16443613413) (lf 93469494558756) (lf 16443613413) (lf 16443613413)) (lf 3391789))) (node (node (node (lf 40133852274697) (lf 3162491) (lf 40133852274697) (lf 40133852274697)) (node (lf 64324987412501) (lf 6715398561528040243240) (lf 64324987412501) (lf 64324987412501)) (node (lf 185823237144659) (lf 115454223958024) (lf 185823237144659) (lf 185823237144659)) (lf 2007157)) (node (node (lf 116558702772373) (lf 6641539518842936737816) (lf 116558702772373) (lf 116558702772373)) (node (lf 67623924883483) (lf 8043618185729653817398) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564384981) (lf 8707601870102859120652) (lf 14564384981) (lf 14564384981)) (lf 138004481663163)) (node (node (lf 52228882915351) (lf 7822338305145354944536) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819226783) (lf 1056782) (lf 12819226783) (lf 12819226783)) (node (lf 16980353181) (lf 7453367392674450538516) (lf 16980353181) (lf 16980353181)) (lf 3293449)) (node (node (lf 90671650296583557193433100) (lf 8043699236229295472668) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128656686547147) (lf 1062939682818326564) (lf 128656686547147) (lf 128656686547147)) (node (lf 1941739) (lf 97867943788586) (lf 1941739) (lf 1941739)) (lf 3375425))) (node (node (node (lf 9887652997286160605188) (lf 3408255) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 103915996881045) (lf 8043600163634562908200) (lf 103915996881045) (lf 103915996881045)) (node (lf 46734814781461) (lf 135250265194504) (lf 46734814781461) (lf 46734814781461)) (lf 136905641205941)) (node (node (lf 84628054252200188107210760) (lf 6715371531134182948888) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001260109995) (lf 9371927876426256826426) (lf 138001260109995) (lf 138001260109995)) (node (lf 67626341195803) (lf 9932275726) (lf 67626341195803) (lf 67626341195803)) (lf 114852675792886373586534460)) (node (node (lf 270361) (lf 7822131141761518780444) (lf 270361) (lf 270361)) (node (lf 2105535) (lf 765700457271476244) (lf 2105535) (lf 2105535)) (node (lf 17114587351) (lf 11945787414) (lf 17114587351) (lf 17114587351)) (lf 3277079)) (node (node (lf 130304812884133) (lf 7822176178857304195102) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323595) (lf 16375513121) (lf 130306155323595) (lf 130306155323595)) (node (lf 1639371844329504812) (lf 115461874925636) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3293515))) (node (node (node (lf 1216014782356914191) (lf 7822122127965194256400) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 135252279746738) (lf 9150512894450206359592) (lf 135252279746738) (lf 135252279746738)) (node (lf 134704470319253) (lf 882803388063301640) (lf 134704470319253) (lf 134704470319253)) (lf 140204310421687)) (node (node (lf 102815008792731) (lf 7600833261072361553944) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389107765) (lf 1318920) (lf 8389107765) (lf 8389107765)) (node (lf 122610245001371) (lf 135254023749646) (lf 122610245001371) (lf 122610245001371)) (lf 17114783967)) (node (node (lf 125355869667493) (lf 6641602571436743295004) (lf 125355869667493) (lf 125355869667493)) (node (lf 1459212463588810756) (lf 270358) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1827033) (lf 90170288537626) (lf 1827033) (lf 1827033)) (lf 3490077)) (node (node (lf 3288719401) (lf 6863008537417445982238) (lf 3288719401) (lf 3288719401)) (node (lf 8117504253868195217548) (lf 1125993376136511530) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127393965) (lf 137454792163436) (lf 139104127393965) (lf 139104127393965)) (lf 3539285)))) (node (node (node (node (lf 4630585349) (lf 3506545) (lf 4630585349) (lf 4630585349)) (node (lf 102816619602099) (lf 7822338308443889827870) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448525) (lf 1126029660020228204) (lf 14027448525) (lf 14027448525)) (lf 1153054011597390000)) (node (node (lf 46731190542357) (lf 6198808653873847435288) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622825) (lf 7896107279136445759534) (lf 16711622825) (lf 16711622825)) (node (lf 16577667287) (lf 1107966881589002252) (lf 16577667287) (lf 16577667287)) (lf 1702428837122097210)) (node (node (lf 86322065875085) (lf 7600896311467144855576) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228309023) (lf 909815644810723340) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 97866467393556) (lf 8389369933) (lf 8389369933)) (lf 3293443)) (node (node (lf 128654538801323) (lf 7600896313666168111132) (lf 128654538801323) (lf 128654538801323)) (node (lf 14564270277) (lf 1098966830100152346) (lf 14564270277) (lf 14564270277)) (node (lf 16443547813) (lf 115459727441956) (lf 16443547813) (lf 16443547813)) (lf 3522861))) (node (node (node (lf 9740205143287027277828) (lf 3277179) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 93091568025198314593222676) (lf 6715425583125804515368) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 133605361361107) (lf 801722100888010760) (lf 133605361361107) (lf 133605361361107)) (lf 68727329169461)) (node (node (lf 30238650343447) (lf 7526983234382605828120) (lf 30238650343447) (lf 30238650343447)) (node (lf 103916399648923) (lf 9150485880549023481910) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564368585) (lf 93467883945996) (lf 14564368585) (lf 14564368585)) (lf 9372081034554964132026)) (node (node (lf 34636696838159) (lf 9371873814539030609944) (lf 34636696838159) (lf 34636696838159)) (node (lf 516153) (lf 111061479538702) (lf 516153) (lf 516153)) (node (lf 8523604059) (lf 9224254823753788719124) (lf 8523604059) (lf 8523604059)) (lf 3293453)) (node (node (lf 97318390292621) (lf 8855419025868775440412) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921925) (lf 11409563690) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056427) (lf 129753781469226) (lf 2056427) (lf 2056427)) (lf 3506497))) (node (node (node (lf 112711552868493) (lf 5829855753602429288464) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002857885867424759956) (lf 7600896320263237877800) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 945846087204503560) (lf 64327135043605) (lf 64327135043605)) (lf 139104664330421)) (node (node (lf 118757994471572) (lf 7600815246673852039192) (lf 118757994471572) (lf 118757994471572)) (node (lf 9224227824150620029098) (lf 88520082333708) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 67626072629275) (lf 11408850958) (lf 67626072629275) (lf 67626072629275)) (lf 9445872513900345000124)) (node (node (lf 1319065) (lf 9150296715071022415900) (lf 1319065) (lf 1319065)) (node (lf 2105533) (lf 882794047583322132) (lf 2105533) (lf 2105533)) (node (lf 17114587295) (lf 15838576662) (lf 17114587295) (lf 17114587295)) (lf 3490073)) (node (node (lf 8707709976289488486564) (lf 6862963501421172195358) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 2015393) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639757) (lf 137452107808836) (lf 139104127639757) (lf 139104127639757)) (lf 3490125))) (node (node (node (lf 9346855575561) (lf 6862900443329807499280) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825655861) (lf 9372062974519473537064) (lf 3825655861) (lf 3825655861)) (node (lf 134705007206597) (lf 135253084110856) (lf 134705007206597) (lf 134705007206597)) (lf 1117028513516011702)) (node (node (lf 102265185861787) (lf 6715398552731947221016) (lf 102265185861787) (lf 102265185861787)) (node (lf 12685107381) (lf 111061479538696) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855771) (lf 882786895388655636) (lf 138003407855771) (lf 138003407855771)) (lf 1056895)) (node (node (lf 2751766537) (lf 7822194192156302082076) (lf 2751766537) (lf 2751766537)) (node (lf 125908377215173) (lf 97867339808790) (lf 125908377215173) (lf 125908377215173)) (node (lf 1810649) (lf 107762474844186) (lf 1810649) (lf 1810649)) (lf 3178789)) (node (node (lf 7583703057) (lf 7600896314765679738910) (lf 7583703057) (lf 7583703057)) (node (lf 44535523139599) (lf 1125997774183022642) (lf 44535523139599) (lf 44535523139599)) (node (lf 9298226494919463764140) (lf 7453367404769078444074) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3359067)))) (node (node (node (node (lf 2483200005) (lf 3309941) (lf 2483200005) (lf 2483200005)) (node (lf 1089973376620331187) (lf 8043744273325080887326) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16174948557) (lf 765688905285599240) (lf 16174948557) (lf 16174948557)) (lf 16443662515)) (node (node (lf 10182981046451145187332) (lf 7379400274593406222360) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 67624059232307) (lf 7379517383576880857140) (lf 67624059232307) (lf 67624059232307)) (node (lf 1777753) (lf 1062926485121318924) (lf 1777753) (lf 1777753)) (lf 140204713140443)) (node (node (lf 121506572181645) (lf 7600959361861928157208) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341855) (lf 1098966829160628236) (lf 8523341855) (lf 8523341855)) (node (lf 14832853197) (lf 129752305074196) (lf 14832853197) (lf 14832853197)) (lf 3416479)) (node (node (lf 26941055131661) (lf 8855274910680699322396) (lf 26941055131661) (lf 26941055131661)) (node (lf 181424653697099) (lf 11007172644) (lf 181424653697099) (lf 181424653697099)) (node (lf 925769) (lf 137449960325156) (lf 925769) (lf 925769)) (lf 3227955))) (node (node (node (lf 15944059559941) (lf 3391869) (lf 15944059559941) (lf 15944059559941)) (node (lf 103915996995749) (lf 7896017203845363302440) (lf 103915996995749) (lf 103915996995749)) (node (lf 133055269994707) (lf 135249862492168) (lf 133055269994707) (lf 133055269994707)) (lf 1675407238955171892)) (node (node (lf 1252030385236410391) (lf 8043492068447412797464) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 138001394393243) (lf 9150485882748046737466) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564270233) (lf 115458116829196) (lf 14564270233) (lf 14564270233)) (lf 68727732084845)) (node (node (lf 122608365592731) (lf 6346391615862070296604) (lf 122608365592731) (lf 122608365592731)) (node (lf 499761) (lf 16510099470) (lf 499761) (lf 499761)) (node (lf 6376054815) (lf 1108015260638216212) (lf 6376054815) (lf 6376054815)) (lf 3440913)) (node (node (lf 130303739125925) (lf 6346436652957855711262) (lf 130303739125925) (lf 130303739125925)) (node (lf 59929625469003) (lf 17248436274) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250155) (lf 107764085456946) (lf 16846250155) (lf 16846250155)) (lf 3227973))) (node (node (node (lf 112161729937549) (lf 7526956208386795044880) (lf 112161729937549) (lf 112161729937549)) (node (lf 1499191) (lf 7527172394363048755240) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400518164) (lf 11945787400) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 9150688575524852891828)) (node (node (lf 32437673631771) (lf 9150341748868272947224) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227823600260169882) (lf 111061479989322) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003542139091) (lf 14093533198) (lf 138003542139091) (lf 138003542139091)) (lf 1720445434923532350)) (node (node (lf 1315075283132653572) (lf 6420223628153316507676) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1450145) (lf 945844442366623764) (lf 1450145) (lf 1450145)) (node (lf 778321) (lf 945863679390810134) (lf 778321) (lf 778321)) (lf 3244315)) (node (node (lf 8707709976289488437388) (lf 6862972508620426952734) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 16778272890) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057823949) (lf 16510435402) (lf 132507057823949) (lf 132507057823949)) (lf 3162451))) (node (node (node (lf 44533509398537) (lf 8043492064049366286352) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825639449) (lf 7527109346167288709164) (lf 3825639449) (lf 3825639449)) (node (lf 8117540287063797563540) (lf 738667307118739468) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13872528070710125068344)) (node (node (lf 119859250970779) (lf 7895990173451506008088) (lf 119859250970779) (lf 119859250970779)) (node (lf 12685058221) (lf 16510099464) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675162) (lf 6051225691885624573972) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105599)) (node (node (lf 12349415588) (lf 7379481341585722294300) (lf 12349415588) (lf 12349415588)) (node (lf 125358554284229) (lf 137449758998550) (lf 125358554284229) (lf 125358554284229)) (node (lf 2105561) (lf 134150754304026) (lf 2105561) (lf 2105561)) (lf 3326245)) (node (node (lf 16174686383) (lf 8855274911780210950174) (lf 16174686383) (lf 16174686383)) (node (lf 14027448523) (lf 1098986072023400516) (lf 14027448523) (lf 14027448523)) (node (lf 17114685647) (lf 1108015263859441732) (lf 17114685647) (lf 17114685647)) (lf 3408225)))) (node (node (node (node (lf 22541129293829) (lf 3424633) (lf 22541129293829) (lf 22541129293829)) (node (lf 1482805) (lf 9371927861033094037534) (lf 1482805) (lf 1482805)) (node (lf 16174948497) (lf 81365202747400) (lf 16174948497) (lf 16174948497)) (lf 16846315731)) (node (node (lf 117108525703317) (lf 8043483061248158040088) (lf 117108525703317) (lf 117108525703317)) (node (lf 67624193450011) (lf 7822320306140008218676) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901717) (lf 90169349013516) (lf 8120901717) (lf 8120901717)) (lf 140204578857147)) (node (node (lf 8117414157133615890572) (lf 8855337958876459368472) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 17114325179) (lf 88521021014030) (lf 17114325179) (lf 17114325179)) (node (lf 16980353237) (lf 7231889370199221420052) (lf 16980353237) (lf 16980353237)) (lf 3547567)) (node (node (lf 59926403964941) (lf 8043681221830785957916) (lf 59926403964941) (lf 59926403964941)) (node (lf 129206509478091) (lf 882795697723179044) (lf 129206509478091) (lf 129206509478091)) (node (lf 598057) (lf 1107993271479074852) (lf 598057) (lf 598057)) (lf 3391797))) (node (node (node (lf 42334217707533) (lf 3506557) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322573461) (lf 7379517376979811090472) (lf 134702322573461) (lf 134702322573461)) (node (lf 48933972369477) (lf 16508960776) (lf 48933972369477) (lf 48933972369477)) (lf 139104933028069)) (node (node (lf 1253401) (lf 9371657641756916432920) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 8043744288718243676218) (lf 105015911211163) (lf 105015911211163)) (node (lf 51133398278171) (lf 137448349712396) (lf 51133398278171) (lf 51133398278171)) (lf 114852675792889672658419804)) (node (node (lf 122058542678175) (lf 6862900449926877265948) (lf 122058542678175) (lf 122058542678175)) (node (lf 1564861) (lf 738678859507204116) (lf 1564861) (lf 1564861)) (node (lf 14967070927) (lf 1062934181702746134) (lf 14967070927) (lf 14967070927)) (lf 3178773)) (node (node (lf 97318390243469) (lf 6862945487022662680606) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 14094180434) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930605) (lf 134152364916786) (lf 68727060930605) (lf 68727060930605)) (lf 3162443))) (node (node (node (lf 43432789811215) (lf 5829873768000938803216) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802505322675) (lf 8043681228427855724584) (lf 135802505322675) (lf 135802505322675)) (node (lf 121510330785989) (lf 15838576648) (lf 121510330785989) (lf 121510330785989)) (lf 136905775538359)) (node (node (lf 1270046982769180699) (lf 6641602569237720039448) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4094124061) (lf 88520618311688) (lf 4094124061) (lf 4094124061)) (node (lf 122610245066955) (lf 16778215438) (lf 122610245066955) (lf 122610245066955)) (lf 17114816759)) (node (node (lf 125905692598437) (lf 7379454319987958022172) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412161093) (lf 1098966829697499156) (lf 46734412161093) (lf 46734412161093)) (node (lf 1056857) (lf 1062964968028782614) (lf 1056857) (lf 1056857)) (lf 3375389)) (node (node (lf 11879702699) (lf 6862999530218191224862) (lf 11879702699) (lf 11879702699)) (node (lf 121509793800333) (lf 945849391041364010) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057627309) (lf 16510500946) (lf 132507057627309) (lf 132507057627309)) (lf 3293523))) (node (node (node (lf 82209907429036952849055752) (lf 7600833256674315042832) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639157) (lf 9150485875051465343020) (lf 12416639157) (lf 12416639157)) (node (lf 9003002018649834291348) (lf 5682263784414951669772) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1153058410315055288)) (node (node (lf 51129237069845) (lf 6715425574329711493144) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980091053) (lf 725164211797442572) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 6272631656766815633428) (lf 1810525) (lf 1810525)) (lf 3162371)) (node (node (lf 32438747504683) (lf 6862999529118679597084) (lf 32438747504683) (lf 32438747504683)) (node (lf 1761481) (lf 765700457674129434) (lf 1761481) (lf 1761481)) (node (lf 1925349) (lf 9002893898167406329882) (lf 1925349) (lf 1925349)) (lf 3260715)) (node (node (lf 11879653521) (lf 7527172388865490616350) (lf 11879653521) (lf 11879653521)) (node (lf 1695947) (lf 1062960573539254346) (lf 1695947) (lf 1695947)) (lf 139654084772014) (lf 3514795))))) (node (node (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 168228903354419) (lf 9150485867354883948574) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436448785) (lf 135254024396882) (lf 5436448785) (lf 5436448785)) (lf 13577380161132188794928)) (node (node (lf 1220629) (lf 9150566924451595370512) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 7527172397661583638574) (lf 12416622745) (lf 12416622745)) (node (lf 1540282755513507862) (lf 7231790286609372577804) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 68727731871803)) (node (node (lf 85837127663781805736280084) (lf 7600878297068635340824) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228341791) (lf 801729253753634828) (lf 4228341791) (lf 4228341791)) (node (lf 6241820749) (lf 1107975678219026452) (lf 6241820749) (lf 6241820749)) (lf 3252619)) (node (node (lf 102816082665643) (lf 8043600157037493141532) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436416009) (lf 945844442769276954) (lf 5436416009) (lf 5436416009)) (node (lf 15906676933) (lf 97867541135396) (lf 15906676933) (lf 15906676933)) (lf 3440941))) (node (node (node (lf 40134926016521) (lf 3187075) (lf 40134926016521) (lf 40134926016521)) (node (lf 64324987297813) (lf 7379481348182792060968) (lf 64324987297813) (lf 64324987297813)) (node (lf 185823505580115) (lf 16508895240) (lf 185823505580115) (lf 185823505580115)) (lf 68727597867093)) (node (node (lf 116560313385109) (lf 6715326495137909162008) (lf 116560313385109) (lf 116560313385109)) (node (lf 94905178124558541550665770) (lf 7822320307239519846454) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384969) (lf 9002749775282748817420) (lf 14564384969) (lf 14564384969)) (lf 9372081034555501134042)) (node (node (lf 34636696870927) (lf 7822347312344609701912) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325167) (lf 93469293232142) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 7748515297854340235284) (lf 1826911) (lf 1826911)) (lf 3326217)) (node (node (lf 90673421238059478307651596) (lf 8043708243428550230044) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128657491853515) (lf 1125990077601628196) (lf 128657491853515) (lf 128657491853515)) (node (lf 16846266603) (lf 107763548586026) (lf 16846266603) (lf 16846266603)) (lf 3408193))) (node (node (node (lf 9887797112474236461060) (lf 3473791) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 134702322458773) (lf 9150404808059149271080) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135158293) (lf 11006148616) (lf 64327135158293) (lf 64327135158293)) (lf 136905641074869)) (node (node (lf 84628054252200188107194376) (lf 6862945483724127797272) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001260109979) (lf 9150539933640156676168) (lf 138001260109979) (lf 138001260109979)) (node (lf 67626072694859) (lf 180238) (lf 67626072694859) (lf 67626072694859)) (lf 139105067245805)) (node (node (lf 270353) (lf 7895918118056491204636) (lf 270353) (lf 270353)) (node (lf 1548473) (lf 1157518572655034388) (lf 1548473) (lf 1548473)) (node (lf 14967038111) (lf 13153894422) (lf 14967038111) (lf 14967038111)) (lf 3375385)) (node (node (lf 130303739076749) (lf 7895963155152276619294) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 16375881844) (lf 114912724082829) (lf 114912724082829)) (node (lf 1639378441399271468) (lf 129755526299716) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3342667))) (node (node (node (lf 1216014783430656015) (lf 8043483056850111528976) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 135252682408119) (lf 7896161319033439420456) (lf 135252682408119) (lf 135252682408119)) (node (lf 134704738771141) (lf 1098976173398310920) (lf 134704738771141) (lf 134704738771141)) (lf 140204310192311)) (node (node (lf 120407194837147) (lf 7895981166252251250712) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094009373) (lf 93469293232136) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356763) (lf 135256305729550) (lf 138003676356763) (lf 138003676356763)) (lf 17114783935)) (node (node (lf 125356406538405) (lf 6862963500321660567580) (lf 125356406538405) (lf 125356406538405)) (node (lf 1459212463857246212) (lf 1318934) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1827025) (lf 9002749782979330211866) (lf 1827025) (lf 1827025)) (lf 3522845)) (node (node (lf 3288719377) (lf 8043600158137004769310) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898132620) (lf 882803394304573490) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007368016167116) (lf 16510779508) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3359063)))) (node (node (node (node (lf 1409392645) (lf 3539313) (lf 1409392645) (lf 1409392645)) (node (lf 133602945179827) (lf 8043699237328807100446) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027448521) (lf 666609712007053320) (lf 14027448521) (lf 14027448521)) (lf 16577896691)) (node (node (lf 29138736029701) (lf 6420169582758764707864) (lf 29138736029701) (lf 29138736029701)) (node (lf 16711622809) (lf 8043681231726390607918) (lf 16711622809) (lf 16711622809)) (node (lf 14967038163) (lf 9224038646573628030988) (lf 14967038163) (lf 14967038163)) (lf 1702429936633724986)) (node (node (lf 103914386186389) (lf 7822257240352062128152) (lf 103914386186389) (lf 103914386186389)) (node (lf 8523341879) (lf 945844441829752844) (lf 8523341879) (lf 8523341879)) (node (lf 6241755165) (lf 107762072190996) (lf 6241755165) (lf 6241755165)) (lf 3318163)) (node (node (lf 128655344107691) (lf 7822257242551085383708) (lf 128655344107691) (lf 128655344107691)) (node (lf 118761216090308) (lf 135250736005146) (lf 118761216090308) (lf 118761216090308)) (node (lf 15369543845) (lf 129753378816036) (lf 15369543845) (lf 15369543845)) (lf 3457327))) (node (node (node (lf 9740205152083120300036) (lf 3309947) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 101716973740197) (lf 7379508369780556333096) (lf 101716973740197) (lf 101716973740197)) (node (lf 133605361377491) (lf 882786895388639240) (lf 133605361377491) (lf 133605361377491)) (lf 1675407239156768852)) (node (node (lf 47830836387863) (lf 7600770210677578252312) (lf 47830836387863) (lf 47830836387863)) (node (lf 138001394393267) (lf 7822320309438543102010) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711885013) (lf 97865930522636) (lf 16711885013) (lf 16711885013)) (lf 9298289549712696230074)) (node (node (lf 52228882882575) (lf 9298275989428408090648) (lf 52228882882575) (lf 52228882882575)) (node (lf 516145) (lf 115459526115342) (lf 516145) (lf 516145)) (node (lf 6376087583) (lf 9224281845351552991252) (lf 6376087583) (lf 6376087583)) (lf 3211535)) (node (node (lf 130304007577771) (lf 9150566931048665137180) (lf 130304007577771) (lf 130304007577771)) (node (lf 51132458688581) (lf 17248370730) (lf 51132458688581) (lf 51132458688581)) (node (lf 1925323) (lf 134151828045866) (lf 1925323) (lf 1925323)) (lf 3522881))) (node (node (node (lf 112711552966797) (lf 6198790635077291409424) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002839869819446395028) (lf 7822257249148155150376) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762089264516544363790356) (lf 1098968476816801800) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9298276040563618513108)) (node (node (lf 972878685320454292) (lf 7822176175558769311768) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 9224227824150620029082) (lf 10805583886) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357961242) (lf 11945787406) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9445872513899808129212)) (node (node (lf 1319057) (lf 9297870667660967264284) (lf 1319057) (lf 1319057)) (node (lf 1515697) (lf 1157532866306408468) (lf 1515697) (lf 1515697)) (node (lf 9371950412022486253726) (lf 16375513110) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3522841)) (node (node (lf 8707655931444491223180) (lf 7379472335485979164702) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960629963) (lf 2105590) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104127639725) (lf 115462277578826) (lf 139104127639725) (lf 139104127639725)) (lf 3539277))) (node (node (node (lf 26939175854089) (lf 7379409277394614468624) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825655833) (lf 7527055302971760164908) (lf 3825655833) (lf 3825655833)) (node (lf 121510330671253) (lf 1126007667169984520) (lf 121510330671253) (lf 121510330671253)) (lf 1144050661371592886)) (node (node (lf 119857371906203) (lf 6862972505321892069400) (lf 119857371906203) (lf 119857371906203)) (node (lf 12685107373) (lf 115459526115336) (lf 12685107373) (lf 12685107373)) (node (lf 138003407790235) (lf 945837291111366676) (lf 138003407790235) (lf 138003407790235)) (lf 1056893)) (node (node (lf 101166882300068) (lf 8043555121041219354652) (lf 101166882300068) (lf 101166882300068)) (node (lf 125908377247941) (lf 107762944606230) (lf 125908377247941) (lf 125908377247941)) (node (lf 1810641) (lf 111061009776666) (lf 1810641) (lf 1810641)) (lf 3227941)) (node (node (lf 11879702701) (lf 7822257243650597011486) (lf 11879702701) (lf 11879702701)) (node (lf 52232104534031) (lf 909834887673495620) (lf 52232104534031) (lf 52232104534031)) (node (lf 17114734799) (lf 9224281857446180896810) (lf 17114734799) (lf 17114734799)) (lf 3391835)))) (node (node (node (node (lf 4630683653) (lf 3342709) (lf 4630683653) (lf 4630683653)) (node (lf 133053122248883) (lf 8855419026968287068190) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027432081) (lf 882782497342062600) (lf 14027432081) (lf 14027432081)) (lf 16846348531)) (node (node (lf 10182981059645284720644) (lf 7526974227183351070744) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 67624059232283) (lf 7896026217641687826484) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401685) (lf 6051225687487578062860) (lf 5973401685) (lf 5973401685)) (lf 139105067229371)) (node (node (lf 8117288054694580748428) (lf 7822320290746845429784) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819325111) (lf 135250735890444) (lf 12819325111) (lf 12819325111)) (node (lf 16980353243) (lf 134150351650836) (lf 16980353243) (lf 16980353243)) (lf 3449251)) (node (node (lf 24741897609229) (lf 9150422815860589019164) (lf 24741897609229) (lf 24741897609229)) (node (lf 181425459003467) (lf 765702107411333156) (lf 181425459003467) (lf 181425459003467)) (node (lf 925737) (lf 7453250307880231714852) (lf 925737) (lf 925737)) (lf 3277107))) (node (node (node (lf 42332338626565) (lf 3416479) (lf 42332338626565) (lf 42332338626565)) (node (lf 103915996995733) (lf 8043591156435308150824) (lf 103915996995733) (lf 103915996995733)) (node (lf 133055538430163) (lf 84664140349448) (lf 133055538430163) (lf 133055538430163)) (lf 136905641320629)) (node (node (lf 1252047977422454807) (lf 8855148807692109463576) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 105015911276715) (lf 8043699252721969889338) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711884953) (lf 129751768203276) (lf 16711884953) (lf 16711884953)) (lf 68727732084829)) (node (node (lf 104464343359642) (lf 6420178592157042720796) (lf 104464343359642) (lf 104464343359642)) (node (lf 466993) (lf 137449758998542) (lf 466993) (lf 466993)) (node (lf 6375989279) (lf 1108019658684792852) (lf 6375989279) (lf 6375989279)) (lf 3457297)) (node (node (lf 103915460059277) (lf 6420223629252828135454) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928551710733) (lf 13154656324) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 111062620389426) (lf 15772246187) (lf 15772246187)) (lf 3260741))) (node (node (node (lf 112161730035853) (lf 7822104113566684741648) (lf 112161730035853) (lf 112161730035853)) (node (lf 31339772796951) (lf 7600959370658021179432) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311307530437) (lf 13153894408) (lf 119311307530437) (lf 119311307530437)) (lf 9298262528114529304756)) (node (node (lf 50029859676187) (lf 9297915701458217795608) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548349) (lf 137449759055994) (lf 1548349) (lf 1548349)) (node (lf 121510733439131) (lf 15838576654) (lf 121510733439131) (lf 121510733439131)) (lf 14093889002893577273406)) (node (node (lf 1315079681179164676) (lf 6641584557038233780252) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 2105521) (lf 1157540562887917588) (lf 2105521) (lf 2105521)) (node (lf 761945) (lf 1062957271447273494) (lf 761945) (lf 761945)) (lf 3277083)) (node (node (lf 1433647) (lf 7379481342685233922078) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 801734202965245994) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057823917) (lf 137452510462026) (lf 132507057823917) (lf 132507057823917)) (lf 3195219))) (node (node (node (lf 82208726765350394861289480) (lf 6420241635954756255760) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8120639541) (lf 8043618180232095678508) (lf 8120639541) (lf 8120639541)) (node (lf 9003002018649834406036) (lf 9395355660) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 136905775554745)) (node (node (lf 1286173) (lf 8043564126041450856472) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 88520081391628) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029609626) (lf 84672327663636) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105597)) (node (node (lf 12349472937) (lf 7527055294175667142684) (lf 12349472937) (lf 12349472937)) (node (lf 125358554316997) (lf 738678859909857306) (lf 125358554316997) (lf 125358554316997)) (node (lf 1777825) (lf 16510042138) (lf 1777825) (lf 1777825)) (lf 3162411)) (node (node (lf 11879686313) (lf 9150422816960100646942) (lf 11879686313) (lf 11879686313)) (node (lf 14027448523) (lf 135253084872772) (lf 14027448523) (lf 14027448523)) (node (lf 17114685615) (lf 1126035160329830474) (lf 17114685615) (lf 17114685615)) (lf 3440993)))) (node (node (node (node (lf 40133315338245) (lf 3449251) (lf 40133315338245) (lf 40133315338245)) (node (lf 33538661834789) (lf 7379472340983537303592) (lf 33538661834789) (lf 33538661834789)) (node (lf 1728595) (lf 90162369511432) (lf 1728595) (lf 1728595)) (lf 16846315699)) (node (node (lf 117110136316053) (lf 6198817661073102192664) (lf 117110136316053) (lf 117110136316053)) (node (lf 32439015923739) (lf 7896107282434980642868) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973385241) (lf 6272631652368769122316) (lf 5973385241) (lf 5973385241)) (lf 140204578791643)) (node (node (lf 1302559) (lf 9150485864056349065240) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 90170758299662) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 7453250299084138692628) (lf 14832803997) (lf 14832803997)) (lf 3383707)) (node (node (lf 59926672416805) (lf 9150485866255372320796) (lf 59926672416805) (lf 59926672416805)) (node (lf 129207314784459) (lf 1157532867380150308) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121098313) (lf 9224254832549881741348) (lf 8121098313) (lf 8121098313)) (lf 3424565))) (node (node (node (lf 24740957888517) (lf 3539325) (lf 24740957888517) (lf 24740957888517)) (node (lf 101716973625493) (lf 7600878305864728363048) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610195) (lf 10334978056) (lf 64327403610195) (lf 64327403610195)) (lf 139104933028053)) (node (node (lf 13745439023113) (lf 6346436649659320827928) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001528610987) (lf 8855419042361449857082) (lf 138001528610987) (lf 138001528610987)) (node (lf 51133398212635) (lf 7748515293456293724172) (lf 51133398212635) (lf 51133398212635)) (lf 114852675792889672658419772)) (node (node (lf 1318945) (lf 7379409283991684235292) (lf 1318945) (lf 1318945)) (node (lf 1564857) (lf 1157515274120101908) (lf 1564857) (lf 1564857)) (node (lf 17114587355) (lf 11006148630) (lf 17114587355) (lf 17114587355)) (lf 3277077)) (node (node (lf 130304007577765) (lf 7379454321087469649950) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 15838576673) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 16510238770) (lf 62129722466349) (lf 62129722466349)) (lf 3195211))) (node (node (node (lf 43433863553039) (lf 6420169578360718196752) (lf 43433863553039) (lf 43433863553039)) (node (lf 104465954169010) (lf 9150485872852442087464) (lf 104465954169010) (lf 104465954169010)) (node (lf 121510330785941) (lf 16375513096) (lf 121510330785941) (lf 121510330785941)) (lf 140204444672215)) (node (node (lf 1270064574955225115) (lf 6862963498122637312024) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8389107771) (lf 10804707336) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356819) (lf 945863679390810126) (lf 138003676356819) (lf 138003676356819)) (lf 17114816735)) (node (node (lf 125906229469349) (lf 7600815248872875294748) (lf 125906229469349) (lf 125906229469349)) (node (lf 46734412128261) (lf 135250735955988) (lf 46734412128261) (lf 46734412128261)) (node (lf 1056849) (lf 1098993765584617494) (lf 1056849) (lf 1056849)) (lf 3391773)) (node (node (lf 12819226795) (lf 7379508364282998194206) (lf 12819226795) (lf 12819226795)) (node (lf 130305886822541) (lf 1062942981353209898) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 137453047332946) (lf 139104127590605) (lf 139104127590605)) (lf 3342675))) (node (node (node (lf 114910844559501) (lf 7527055287578597376016) (lf 114910844559501) (lf 114910844559501)) (node (lf 12416639145) (lf 7600977387255553949740) (lf 12416639145) (lf 12416639145)) (node (lf 1761367) (lf 6051198665889813790732) (lf 1761367) (lf 1761367)) (lf 1153058410180837560)) (node (node (lf 33537051025421) (lf 7379508360984463310872) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091037) (lf 738678858970333196) (lf 16980091037) (lf 16980091037)) (node (lf 6241869909) (lf 6567779561946705330196) (lf 6241869909) (lf 6241869909)) (lf 3187075)) (node (node (lf 1342104577880981547) (lf 8043591149838238384156) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1761487) (lf 801729254693158938) (lf 1761487) (lf 1761487)) (node (lf 1990885) (lf 1107993270807986202) (lf 1990885) (lf 1990885)) (lf 3309867)) (node (node (lf 16174686377) (lf 7600959365160463040542) (lf 16174686377) (lf 16174686377)) (node (lf 14966972619) (lf 1098989370558283850) (lf 14966972619) (lf 14966972619)) (lf 131957100495022) (lf 3539297))))) (node (node (node (node (node (lf 1409359877) (lf 3457393) (lf 1409359877) (lf 1409359877)) (node (lf 168229171789875) (lf 9298059819944828796958) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436416017) (lf 1126015366369067090) (lf 5436416017) (lf 5436416017)) (lf 16175177905)) (node (node (lf 15944596496389) (lf 9298140877041540218896) (lf 15944596496389) (lf 15944596496389)) (node (lf 16711622837) (lf 7600959373956556062766) (lf 16711622837) (lf 16711622837)) (node (lf 14564384979) (lf 7748299120674179547148) (lf 14564384979) (lf 14564384979)) (lf 69827243499579)) (node (node (lf 85837127663781805736280076) (lf 7379535382582227583000) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341883) (lf 882794047046451212) (lf 8523341883) (lf 8523341883)) (node (lf 8389369941) (lf 9224110708565712601108) (lf 8389369941) (lf 8389369941)) (lf 3260675)) (node (node (lf 129205167038635) (lf 7379535384781250838556) (lf 129205167038635) (lf 129205167038635)) (node (lf 5973286921) (lf 1157540563290570778) (lf 5973286921) (lf 5973286921)) (node (lf 15906676901) (lf 107763145932836) (lf 15906676901) (lf 15906676901)) (lf 3457325))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (node (lf 93089501971846011145191444) (lf 7600842277067709333544) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 185823505596499) (lf 738671705165299720) (lf 185823505596499) (lf 185823505596499)) (lf 68727597867061)) (node (node (lf 116560313417877) (lf 6862900447727854010392) (lf 116560313417877) (lf 116560313417877)) (node (lf 94905178124558541550665754) (lf 7896107283534492270646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885015) (lf 1107975677682155532) (lf 16711885015) (lf 16711885015)) (lf 9372081034555501134010)) (node (node (lf 52228882915343) (lf 7896134288639582126104) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325151) (lf 97867339808782) (lf 17114325151) (lf 17114325151)) (node (lf 6376087639) (lf 9002893894868871446548) (lf 6376087639) (lf 6376087639)) (lf 3178765)) (node (node (lf 90673421238059478307602444) (lf 8043735265026314502172) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128657491869899) (lf 1157562554194542628) (lf 128657491869899) (lf 128657491869899)) (node (lf 15906726091) (lf 111062083518506) (lf 15906726091) (lf 15906726091)) (lf 3440961))) (node (node (node (lf 9887797121270329483268) (lf 3506559) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 6936804533563976614036) (lf 9371765736944066543656) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972254741) (lf 801730896981164040) (lf 48933972254741) (lf 48933972254741)) (lf 139104664461525)) (node (node (lf 119309428007061) (lf 7379454317788934766616) (lf 119309428007061) (lf 119309428007061)) (node (lf 138001260044443) (lf 9150548940839411433544) (lf 138001260044443) (lf 138001260044443)) (node (lf 50033349713947) (lf 10334978062) (lf 50033349713947) (lf 50033349713947)) (lf 139105067180221)) (node (node (lf 1319071) (lf 8043492070646436053020) (lf 1319071) (lf 1319071)) (node (lf 1548465) (lf 801729254290505748) (lf 1548465) (lf 1548465)) (node (lf 17114587343) (lf 13556596758) (lf 17114587343) (lf 17114587343)) (lf 3408153)) (node (node (lf 130304812884109) (lf 8043537107742221467678) (lf 130304812884109) (lf 130304812884109)) (node (lf 121509793849541) (lf 16375619700) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057873101) (lf 134153572876356) (lf 132507057873101) (lf 132507057873101)) (lf 3391821))) (node (node (node (lf 1216014783430770703) (lf 6198817656675055681552) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 135252682399922) (lf 8043744278822639026216) (lf 135252682399922) (lf 135252682399922)) (node (lf 119311307415701) (lf 135251876003848) (lf 119311307415701) (lf 119311307415701)) (lf 1144050661371822294)) (node (node (lf 120409073885339) (lf 8043555118842196099096) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107757) (lf 97867339808776) (lf 8389107757) (lf 8389107757)) (node (lf 138003407855819) (lf 9932292116) (lf 138003407855819) (lf 138003407855819)) (lf 9445881521099733975230)) (node (node (lf 125356406571173) (lf 7379472334386467536924) (lf 125356406571173) (lf 125356406571173)) (node (lf 117111747322053) (lf 1056790) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105567) (lf 93468823470106) (lf 2105567) (lf 2105567)) (lf 3359007)) (node (node (lf 3288702993) (lf 7379535385880762466334) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898083468) (lf 909824992068845618) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368016167084) (lf 137455329034356) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3424599)))) (node (node (node (node (lf 2483134469) (lf 3178869) (lf 2483134469) (lf 2483134469)) (node (lf 133603213615283) (lf 8043708244528061857822) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027448465) (lf 738667307118723080) (lf 14027448465) (lf 14027448465)) (lf 16846332147)) (node (node (lf 46732801155093) (lf 6715317487938654404632) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 9150485876150976970798) (lf 1531963) (lf 1531963)) (node (lf 16577650899) (lf 9395421196) (lf 16577650899) (lf 16577650899)) (lf 140204713140467)) (node (node (lf 121506572230797) (lf 7896044216647034552344) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228243487) (lf 1157540562351046668) (lf 4228243487) (lf 4228243487)) (node (lf 8389369885) (lf 111060607123476) (lf 8389369885) (lf 8389369885)) (lf 3326211)) (node (node (lf 128655344124075) (lf 7896044218846057807900) (lf 128655344124075) (lf 128655344124075)) (node (lf 1663051) (lf 1125988427864424474) (lf 1663051) (lf 1663051)) (node (lf 1099008066820014244) (lf 134151425392676) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3506479))) (node (node (node (lf 9740205152083657170948) (lf 3342715) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 101716973740181) (lf 7600869298665473605672) (lf 101716973740181) (lf 101716973740181)) (node (lf 1089990970954121427) (lf 945837291111350280) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 1675407239156768820)) (node (node (lf 47832447000599) (lf 7822131139562495524888) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916399583387) (lf 7896107285733515526202) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564368537) (lf 107761535320076) (lf 14564368537) (lf 14564368537)) (lf 9372076526007534436538)) (node (node (lf 86441664369572614550798350) (lf 9372062965723380514840) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1056831) (lf 129753177489422) (lf 1056831) (lf 1056831)) (node (lf 6376054863) (lf 1108000966986842132) (lf 6376054863) (lf 6376054863)) (lf 3244303)) (node (node (lf 103915460059301) (lf 9298140883638609985564) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928551710789) (lf 11946696754) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925291) (lf 16510173226) (lf 1925291) (lf 1925291)) (lf 3547567))) (node (node (node (lf 94568470151309) (lf 6346364587667236257808) (lf 94568470151309) (lf 94568470151309)) (node (lf 9002857884217955877012) (lf 7896044225443127574568) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632852) (lf 135250936365064) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9298276040563618513076)) (node (node (lf 118759605141657) (lf 7895963151853741735960) (lf 118759605141657) (lf 118759605141657)) (node (lf 9224227824150619963546) (lf 88520619204628) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608357357895706) (lf 13153894414) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9445872510601273245884)) (node (node (lf 1351717) (lf 9371657643955939688476) (lf 1351717) (lf 1351717)) (node (lf 1515681) (lf 909815645347594260) (lf 1515681) (lf 1515681)) (node (lf 778333) (lf 2015254) (lf 778333) (lf 778333)) (lf 3162395)) (node (node (lf 8707709976289488486540) (lf 7527046288075924013086) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793849485) (lf 16778215457) (lf 121509793849485) (lf 121509793849485)) (node (lf 130307900154029) (lf 129755928952906) (lf 130307900154029) (lf 130307900154029)) (lf 3359055))) (node (node (node (lf 44531361898505) (lf 7526983229984559317008) (lf 44531361898505) (lf 44531361898505)) (node (lf 8120639543) (lf 7822230229749414133804) (lf 8120639543) (lf 8120639543)) (node (lf 134704470204565) (lf 1062964968028782600) (lf 134704470204565) (lf 134704470204565)) (lf 1144050111280234678)) (node (node (lf 981886983952629915) (lf 7379481339386699038744) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107357) (lf 129753177489416) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029675210) (lf 1062930883167830036) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1056889)) (node (node (lf 101166882300068) (lf 9297933718055750565916) (lf 101166882300068) (lf 101166882300068)) (node (lf 116561924391109) (lf 129753177489430) (lf 116561924391109) (lf 116561924391109)) (node (lf 1810593) (lf 115459056353306) (lf 1810593) (lf 1810593)) (lf 3260709)) (node (node (lf 11879702697) (lf 7896044219945569435678) (lf 11879702697) (lf 11879702697)) (node (lf 12322848423588720623630) (lf 945863684692525124) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 17114734767) (lf 9224317886243199926314) (lf 17114734767) (lf 17114734767)) (lf 3318163)))) (node (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 133053390684339) (lf 9150566932148176764958) (lf 133053390684339) (lf 133053390684339)) (node (lf 16174948553) (lf 945832893064773640) (lf 16174948553) (lf 16174948553)) (lf 16577880275)) (node (node (lf 10182981059645553156100) (lf 7600761203478323494936) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 67624193450035) (lf 7822257255745224917044) (lf 67624193450035) (lf 67624193450035)) (node (lf 8120901719) (lf 84671790792716) (lf 8120901719) (lf 8120901719)) (lf 139105067032763)) (node (node (lf 8117414157133615939732) (lf 7896107267041817853976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819325103) (lf 1125988426924900364) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 16509992980) (lf 14832853149) (lf 14832853149)) (lf 3482023)) (node (node (lf 59926403964965) (lf 9297996768450533867548) (lf 59926403964965) (lf 59926403964965)) (node (lf 181425459019851) (lf 1157518573728776228) (lf 181425459019851) (lf 181425459019851)) (node (lf 991305) (lf 7748398213060121411620) (lf 991305) (lf 991305)) (lf 3309875))) (node (node (node (lf 24740957921293) (lf 3441021) (lf 24740957921293) (lf 24740957921293)) (node (lf 99517816152213) (lf 9150395800859894513704) (lf 99517816152213) (lf 99517816152213)) (node (lf 133055538446547) (lf 180232) (lf 133055538446547) (lf 133055538446547)) (lf 139104664576213)) (node (node (lf 1252047979033067543) (lf 9150296712871999160344) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 105015911276699) (lf 8043708259921224646714) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 134149814779916) (lf 1794139) (lf 1794139)) (lf 68727732084797)) (node (node (lf 122056529404058) (lf 6641539521041959993372) (lf 122056529404058) (lf 122056529404058)) (node (lf 1056825) (lf 725164212334313492) (lf 1056825) (lf 1056825)) (node (lf 8523603999) (lf 1126035156705951764) (lf 8523603999) (lf 8523603999)) (lf 3490065)) (node (node (lf 130304812884139) (lf 6641584558137745408030) (lf 130304812884139) (lf 130304812884139)) (node (lf 44535388872717) (lf 13154394180) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 115460666966066) (lf 1941613) (lf 1941613)) (lf 3293509))) (node (node (node (lf 918828892453732493) (lf 7895891089861657165840) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 34638307680279) (lf 7822320299542938452008) (lf 34638307680279) (lf 34638307680279)) (node (lf 134704738771155) (lf 13556596744) (lf 134704738771155) (lf 134704738771155)) (lf 9298276040562678857908)) (node (node (lf 50031738724379) (lf 9371702677753190219800) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124085) (lf 88520081375240) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139083) (lf 16375513102) (lf 138003542139083) (lf 138003542139083)) (lf 14093889002893577273406)) (node (node (lf 1315079681447600132) (lf 6715371533333206204444) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 9445588753034933305504) (lf 1062938032678469652) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761937) (lf 1098986069003108374) (lf 761937) (lf 761937)) (lf 3293467)) (node (node (lf 34637770743823) (lf 8043564129339985739806) (lf 34637770743823) (lf 34637770743823)) (node (lf 130306155323533) (lf 882798996258062378) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091597) (lf 129756465823826) (lf 139104396091597) (lf 139104396091597)) (lf 3227987))) (node (node (node (lf 82209907429036952849072140) (lf 6862963493724590800912) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825541145) (lf 7822320301741961707564) (lf 3825541145) (lf 3825541145)) (node (lf 9002984002601856041108) (lf 882782497342078988) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1153058410315284696)) (node (node (lf 15944730714125) (lf 9150368770466037219352) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091061) (lf 725160913262510092) (lf 16980091061) (lf 16980091061)) (node (lf 9224362949183415074970) (lf 7231817312605183361044) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2105593)) (node (node (lf 101166882300068) (lf 7600842270470639566876) (lf 101166882300068) (lf 101166882300068)) (node (lf 14430101705) (lf 1157515274522755098) (lf 14430101705) (lf 14430101705)) (node (lf 1712289) (lf 137449289236506) (lf 1712289) (lf 1712289)) (lf 3195179)) (node (node (lf 11879686289) (lf 9297996769550045495326) (lf 11879686289) (lf 11879686289)) (node (lf 1712335) (lf 1126007669787672644) (lf 1712335) (lf 1712335)) (node (lf 17114456239) (lf 1108015264798965842) (lf 17114456239) (lf 17114456239)) (lf 3473761)))) (node (node (node (node (lf 40133852209157) (lf 3506553) (lf 40133852209157) (lf 40133852209157)) (node (lf 29140480991253) (lf 7600833269868454576168) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033618231379) (lf 114696) (lf 50033618231379) (lf 50033618231379)) (lf 16309182643)) (node (node (lf 117110136348821) (lf 6346391613663047041048) (lf 117110136348821) (lf 117110136348821)) (node (lf 67623924949035) (lf 8043681235024925491252) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973286937) (lf 6567779557548658819084) (lf 5973286937) (lf 5973286937)) (lf 140204578660539)) (node (node (lf 17044242358287) (lf 9298059816646293913624) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819292319) (lf 270350) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 7231925398996240449556) (lf 16980353229) (lf 16980353229)) (lf 3178761)) (node (node (lf 59926403915789) (lf 9371846795140289593372) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053962173398221003) (lf 909817295487451172) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 8121098281) (lf 9224317882944665042980) (lf 8121098281) (lf 8121098281)) (lf 3359035))) (node (node (node (lf 42333143932933) (lf 3359103) (lf 42333143932933) (lf 42333143932933)) (node (lf 134702591025317) (lf 7822239234749645635624) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327672045651) (lf 882790193923571720) (lf 64327672045651) (lf 64327672045651)) (lf 139104933028021)) (node (node (lf 31337759301653) (lf 6420223625954293252120) (lf 31337759301653) (lf 31337759301653)) (node (lf 138001528610971) (lf 9150566947541339553850) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626206978075) (lf 1107993269868462092) (lf 67626206978075) (lf 67626206978075)) (lf 114852675792889672658288700)) (node (node (lf 270367) (lf 7526983236581629083676) (lf 270367) (lf 270367)) (node (lf 1564849) (lf 10805739540) (lf 1564849) (lf 1564849)) (node (lf 14967070879) (lf 1062939679260966934) (lf 14967070879) (lf 14967070879)) (lf 3326229)) (node (node (lf 130304007577741) (lf 7527028273677414498334) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114897932) (lf 15839010924) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 137450899849266) (lf 68726792233005) (lf 68726792233005)) (lf 3244363))) (node (node (node (lf 43433863667727) (lf 6862891436130552741904) (lf 43433863667727) (lf 43433863667727)) (node (lf 1107989974287311026) (lf 9298059825442386935848) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 134704470319301) (lf 2015240) (lf 134704470319301) (lf 134704470319301)) (lf 140204444672183)) (node (node (lf 1270064576834273307) (lf 7379472332187444281368) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4094074925) (lf 88521021014024) (lf 4094074925) (lf 4094074925)) (node (lf 122610245066907) (lf 1098986069003108366) (lf 122610245066907) (lf 122610245066907)) (lf 17114816703)) (node (node (lf 125906229502117) (lf 8043537106642709839900) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953868503918762827780) (lf 1125988427461771284) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 106390194915959185433296928) (lf 135254023749654) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3440925)) (node (node (lf 104465417232554) (lf 7896017198347805163550) (lf 104465417232554) (lf 104465417232554)) (node (lf 130306960629901) (lf 1098971778372239402) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127590573) (lf 134156257230956) (lf 139104127590573) (lf 139104127590573)) (lf 3391829))) (node (node (node (lf 114359947894924) (lf 7896026197850478526480) (lf 114359947894924) (lf 114359947894924)) (node (lf 12416639129) (lf 9298077842039919706156) (lf 12416639129) (lf 12416639129)) (node (lf 48934106587159) (lf 81373255860236) (lf 48934106587159) (lf 48934106587159)) (lf 2056315)) (node (node (lf 51129237069837) (lf 7600869289869380583448) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564735) (lf 1157515273583230988) (lf 1564735) (lf 1564735)) (node (lf 6241869901) (lf 7231862348601457147924) (lf 6241869901) (lf 6241869901)) (lf 3195139)) (node (node (lf 163830319906859) (lf 6863008536317934354460) (lf 163830319906859) (lf 163830319906859)) (node (lf 14362984648) (lf 882794047985975322) (lf 14362984648) (lf 14362984648)) (node (lf 1990891) (lf 1108000967389495322) (lf 1990891) (lf 1990891)) (lf 3326251)) (node (node (lf 16174686353) (lf 7822320294045380313118) (lf 16174686353) (lf 16174686353)) (node (lf 1827023) (lf 135253487525962) (lf 1827023) (lf 1827023)) (lf 139654084542638) (lf 3178861))))) (node (node (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (node (lf 168229171806259) (lf 7600977379558972555294) (lf 168229171806259) (lf 168229171806259)) (node (lf 7583965201) (lf 1099008062255956076) (lf 7583965201) (lf 7583965201)) (lf 16174948529)) (node (node (lf 29139004497941) (lf 5829873772398985314328) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416524441) (lf 7822320302841473335342) (lf 12416524441) (lf 12416524441)) (node (lf 135804250415315) (lf 9002677717688710758412) (lf 135804250415315) (lf 135804250415315)) (lf 1702429936701104218)) (node (node (lf 85837127663781805736230924) (lf 7527109335172172431384) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228309039) (lf 1157532865769537548) (lf 4228309039) (lf 4228309039)) (node (lf 6241820701) (lf 93468420816916) (lf 6241820701) (lf 6241820701)) (lf 3285391)) (node (node (lf 102266259734699) (lf 7527109337371195686940) (lf 102266259734699) (lf 102266259734699)) (node (lf 14027399365) (lf 1062938033081122842) (lf 14027399365) (lf 14027399365)) (node (lf 16443547845) (lf 111061680865316) (lf 16443547845) (lf 16443547845)) (lf 3506477))) (node (node (node (lf 9740061028098951421956) (lf 3244411) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 93091568025198314593337364) (lf 7895990182247599030312) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 120410953392339) (lf 9932275720) (lf 120410953392339) (lf 120410953392339)) (lf 66528305913909)) (node (node (lf 954862087519273109) (lf 7379409281792660979736) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 103916399648939) (lf 8043681236124437119030) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564384921) (lf 9224110704167666089996) (lf 14564384921) (lf 14564384921)) (lf 9372081034555501002938)) (node (node (lf 52231030431771) (lf 8043708241229526974488) (lf 52231030431771) (lf 52231030431771)) (node (lf 516157) (lf 107762944606222) (lf 516157) (lf 516157)) (node (lf 6376087631) (lf 1107993270405333012) (lf 6376087631) (lf 6376087631)) (lf 3244301)) (node (node (lf 97318390292645) (lf 8043744272225569259548) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 11409825834) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 115460130095146) (lf 15906726059) (lf 15906726059)) (lf 3473729))) (node (node (node (lf 9887797121271134789636) (lf 3539327) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 9002857885867424759972) (lf 7379535391378320605224) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51132995510293) (lf 882795691481792520) (lf 51132995510293) (lf 51132995510293)) (lf 139104664461493)) (node (node (lf 101165808427156) (lf 7527028270378879615000) (lf 101165808427156) (lf 101165808427156)) (node (lf 7010609527555859234970) (lf 9372062992111659581512) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 67626072694811) (lf 11006148622) (lf 67626072694811) (lf 67626072694811)) (lf 9445872513900345131196)) (node (node (lf 1319069) (lf 8855148809891132719132) (lf 1319069) (lf 1319069)) (node (lf 1548449) (lf 1157522970701611028) (lf 1548449) (lf 1548449)) (node (lf 14966972575) (lf 14093533206) (lf 14966972575) (lf 14966972575)) (lf 3424537)) (node (node (lf 6936768500368374268044) (lf 9150341752166807830558) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871749) (lf 2015265) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873069) (lf 16510386244) (lf 132507057873069) (lf 132507057873069)) (lf 3457357))) (node (node (node (lf 1187857) (lf 6346391609265000529936) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 9150548923247225389096) (lf 1515577) (lf 1515577)) (node (lf 134704738771093) (lf 1062957271447273480) (lf 134704738771093) (lf 134704738771093)) (lf 1144050661371822262)) (node (node (lf 120409073901723) (lf 6641611576436974796824) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389107741) (lf 107762944606216) (lf 8389107741) (lf 8389107741)) (node (lf 120410684874907) (lf 765693303332192276) (lf 120410684874907) (lf 120410684874907)) (lf 2105473)) (node (node (lf 1384489) (lf 7527046286976412385308) (lf 1384489) (lf 1384489)) (node (lf 125907840344261) (lf 93469293232150) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826977) (lf 97866870046746) (lf 1826977) (lf 1826977)) (lf 3490079)) (node (node (lf 3288670225) (lf 7527109338470707314718) (lf 3288670225) (lf 3288670225)) (node (lf 1695823) (lf 945853789087875122) (lf 1695823) (lf 1695823)) (node (lf 8855504637150434525356) (lf 16779231354) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3539287)))) (node (node (node (node (lf 4630618117) (lf 3277173) (lf 4630618117) (lf 4630618117)) (node (lf 102266796671155) (lf 8043735266125826129950) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027432137) (lf 9395339272) (lf 14027432137) (lf 14027432137)) (lf 16443662547)) (node (node (lf 10182836931263069331460) (lf 6862891440528599253016) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 33539064487963) (lf 9298059828740921819182) (lf 33539064487963) (lf 33539064487963)) (node (lf 1108007568621101266) (lf 882782497342144524) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 140204713140459)) (node (node (lf 103914386137229) (lf 8043618169236979400728) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341871) (lf 1062938032141598732) (lf 8523341871) (lf 8523341871)) (node (lf 14832853205) (lf 115458653700116) (lf 14832853205) (lf 14832853205)) (lf 3350935)) (node (node (lf 1417261) (lf 8043618171436002656284) (lf 1417261) (lf 1417261)) (node (lf 50033081294923) (lf 11006148641) (lf 50033081294923) (lf 50033081294923)) (node (lf 991345) (lf 16510124068) (lf 991345) (lf 991345)) (lf 3195187))) (node (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 134702591025331) (lf 7822230227550390878248) (lf 134702591025331) (lf 134702591025331)) (node (lf 119861130461395) (lf 1098959680723648520) (lf 119861130461395) (lf 119861130461395)) (lf 1675405039931916340)) (node (node (lf 47832447049751) (lf 7895918115857467949080) (lf 47832447049751) (lf 47832447049751)) (node (lf 138001394393259) (lf 8043681238323460374586) (lf 138001394393259) (lf 138001394393259)) (node (lf 16711885001) (lf 111060070252556) (lf 16711885001) (lf 16711885001)) (lf 2072701)) (node (node (lf 86441664369572614550765582) (lf 6198817663272125448220) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 499769) (lf 134151224066062) (lf 499769) (lf 499769)) (node (lf 8523604055) (lf 9224317874148572020756) (lf 8523604055) (lf 8523604055)) (lf 3375377)) (node (node (lf 95119232770189) (lf 9371927859933582409756) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 11946434610) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 137450362978346) (lf 16846250187) (lf 16846250187)) (lf 3178821))) (node (node (node (lf 112160656195725) (lf 6715299469142098378768) (lf 112160656195725) (lf 112160656195725)) (node (lf 9002857885867424645268) (lf 8043618178033072422952) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726246480931749908) (lf 11408850952) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 9298276040563618382004)) (node (node (lf 1269787) (lf 8043537104443686584344) (lf 1269787) (lf 1269787)) (node (lf 9224218816401005428890) (lf 93469293944874) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 121510733439179) (lf 13556596750) (lf 121510733439179) (lf 121510733439179)) (lf 2089087)) (node (node (lf 29140078338053) (lf 6346436651858344083484) (lf 29140078338053) (lf 29140078338053)) (node (lf 2105529) (lf 1157536164841340948) (lf 2105529) (lf 2105529)) (node (lf 778329) (lf 16778215446) (lf 778329) (lf 778329)) (lf 3195163)) (node (node (lf 8707709974640019669132) (lf 8043555122140730982430) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871693) (lf 16778535034) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091621) (lf 134153975529546) (lf 139104396091621) (lf 139104396091621)) (lf 3457359))) (node (node (node (lf 44531361882121) (lf 7895918111459421437968) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825639465) (lf 7379535393577343860780) (lf 3825639465) (lf 3825639465)) (node (lf 9003002018649834406084) (lf 135254023749640) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2039929)) (node (node (lf 119859250954395) (lf 7600842268271616311320) (lf 119859250954395) (lf 119859250954395)) (node (lf 16980091067) (lf 134151224066056) (lf 16980091067) (lf 16980091067)) (node (lf 8191345281055680184474) (lf 1098959680723664916) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1056881)) (node (node (lf 11812544676) (lf 6862972507520915324956) (lf 11812544676) (lf 11812544676)) (node (lf 125358017413317) (lf 134151224066070) (lf 125358017413317) (lf 125358017413317)) (node (lf 1777873) (lf 129752707727386) (lf 1777873) (lf 1777873)) (lf 3309861)) (node (node (lf 11879702673) (lf 8043618172535514284062) (lf 11879702673) (lf 11879702673)) (node (lf 1504253957957607438) (lf 1062957275004371012) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 16174932143) (lf 1108000970208067652) (lf 16174932143) (lf 16174932143)) (lf 3375457)))) (node (node (node (node (lf 13745036271621) (lf 3408249) (lf 13745036271621) (lf 13745036271621)) (node (lf 133053390700723) (lf 9298140884738121613342) (lf 133053390700723) (lf 133053390700723)) (node (lf 14027399313) (lf 135249325555720) (lf 14027399313) (lf 14027399313)) (lf 16577880243)) (node (node (lf 99516339658901) (lf 7895909108658213191704) (lf 99516339658901) (lf 99516339658901)) (node (lf 34638576050203) (lf 8043618184630142189620) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973401625) (lf 7231817308207136849932) (lf 5973401625) (lf 5973401625)) (lf 140204578857179)) (node (node (lf 8117414157133615939724) (lf 8043681219631762702360) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325087) (lf 88520618311694) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 137448886583316) (lf 14832804045) (lf 14832804045)) (lf 3514795)) (node (node (lf 33538124898317) (lf 9371783744745506291740) (lf 33538124898317) (lf 33538124898317)) (node (lf 120410416455883) (lf 801730904430362660) (lf 120410416455883) (lf 120410416455883)) (node (lf 991273) (lf 9224137738959569895460) (lf 991273) (lf 991273)) (lf 3326259))) (node (node (node (lf 42333143965709) (lf 3473789) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702322573477) (lf 9371756729744811786280) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 107756703105032) (lf 1744981) (lf 1744981)) (lf 134706483601589)) (node (node (lf 1252047979033116695) (lf 9297870665461944008728) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 138001528610995) (lf 8043735281518988918842) (lf 138001528610995) (lf 138001528610995)) (node (lf 51133398278219) (lf 16509927436) (lf 51133398278219) (lf 51133398278219)) (lf 68727732019261)) (node (node (lf 999903581619609754) (lf 6715326497336932417564) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 96718788214909369626001440) (lf 1157509776561881108) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070935) (lf 10334978070) (lf 14967070935) (lf 14967070935)) (lf 3522833)) (node (node (lf 130303739125901) (lf 6715371534432717832222) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132458639373) (lf 13557309514) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727060930637) (lf 129754318340146) (lf 68727060930637) (lf 68727060930637)) (lf 3342661))) (node (node (node (lf 25840603766799) (lf 8043465042451602014224) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802102669491) (lf 7896107275837910876200) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311307530389) (lf 14093533192) (lf 119311307530389) (lf 119311307530389)) (lf 140204444672243)) (node (node (lf 50031738740763) (lf 6420241640352802766872) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124077) (lf 10804641800) (lf 4094124077) (lf 4094124077)) (node (lf 121510733373595) (lf 2015246) (lf 121510733373595) (lf 121510733373595)) (lf 1720445434923302974)) (node (node (lf 99517413531813) (lf 6862945485923151052828) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 1157554856539291668) (lf 1613893) (lf 1613893)) (node (lf 1056861) (lf 135253084110870) (lf 1056861) (lf 1056861)) (lf 3326235)) (node (node (lf 1360121175547961358) (lf 6715425577628246376478) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 130306960629957) (lf 909820594022334506) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091565) (lf 134154512400466) (lf 139104396091565) (lf 139104396091565)) (lf 3277139))) (node (node (node (lf 82209907429036952849072136) (lf 7527046280379342618640) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639513) (lf 7896107278036934131756) (lf 8120639513) (lf 8120639513)) (node (lf 9003002017000365523092) (lf 666609712141336588) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9445854497302812229816)) (node (node (lf 33537051025429) (lf 9371729699350954491928) (lf 33537051025429) (lf 33537051025429)) (node (lf 12684992669) (lf 1157506477490077708) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956382669815962) (lf 90169885884436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105585)) (node (node (lf 1400875) (lf 8043564128240474112028) (lf 1400875) (lf 1400875)) (node (lf 1695945) (lf 10805788698) (lf 1695945) (lf 1695945)) (node (lf 9445732885817342951584) (lf 7748515301152875118618) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3244331)) (node (node (lf 16174686381) (lf 9371783745845017919518) (lf 16174686381) (lf 16174686381)) (node (lf 14966972619) (lf 945866983227408458) (lf 14966972619) (lf 14966972619)) (lf 139654084772046) (lf 3490145)))) (node (node (node (node (lf 22541666230281) (lf 3539321) (lf 22541666230281) (lf 22541666230281)) (node (lf 64324987412517) (lf 6641611585233067819048) (lf 64324987412517) (lf 64324987412517)) (node (lf 1522266157846528083) (lf 107756703039496) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 9224480056519836713138)) (node (node (lf 98966516727957) (lf 6420178589958019465240) (lf 98966516727957) (lf 98966516727957)) (node (lf 67623924949019) (lf 7379535399074901999670) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901657) (lf 7231862344203410636812) (lf 8120901657) (lf 8120901657)) (lf 138005018534075)) (node (node (lf 34636696870935) (lf 9371846792941266337816) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325175) (lf 1318926) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 7453286327881157722132) (lf 14832738461) (lf 14832738461)) (lf 3211529)) (node (node (lf 59927477723149) (lf 7600977378459460927516) (lf 59927477723149) (lf 59927477723149)) (node (lf 119860593524939) (lf 945846092506480676) (lf 119860593524939) (lf 119860593524939)) (node (lf 8120770601) (lf 1126035157779693604) (lf 8120770601) (lf 8120770601)) (lf 3350935))) (node (node (node (lf 42334217805837) (lf 3383707) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025301) (lf 7896026211044618059816) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135158341) (lf 945840589646282760) (lf 64327135158341) (lf 64327135158341)) (lf 136905641205973)) (node (node (lf 84628054252200188107210772) (lf 6641584554839210524696) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 102816351084699) (lf 9298140900131284402234) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909840411) (lf 738671705165299726) (lf 52232909840411) (lf 52232909840411)) (lf 114852675792889672121417788)) (node (node (lf 270365) (lf 7600770212876601507868) (lf 270365) (lf 270365)) (node (lf 1564833) (lf 17248190484) (lf 1564833) (lf 1564833)) (node (lf 14967038159) (lf 11408850966) (lf 14967038159) (lf 14967038159)) (lf 3211543)) (node (node (lf 103915460010125) (lf 7600815249972386922526) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082885) (lf 15838748780) (lf 114912724082885) (lf 114912724082885)) (node (lf 1639378441600868428) (lf 111063828348996) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3260747))) (node (node (node (lf 1215997190170869775) (lf 7600761199080276983824) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1107989974287311026) (lf 7822347321140702724136) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 117112149942421) (lf 16778215432) (lf 117112149942421) (lf 117112149942421)) (lf 136905775308983)) (node (node (lf 1270064576834289691) (lf 7527046284777389129752) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4094074909) (lf 90170758299656) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356811) (lf 135253084110862) (lf 138003676356811) (lf 138003676356811)) (lf 140204578693311)) (node (node (lf 98967590600869) (lf 9371702679952213475356) (lf 98967590600869) (lf 98967590600869)) (node (lf 1459208065542299652) (lf 90170758299670) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1827037) (lf 1099008059235991574) (lf 1827037) (lf 1827037)) (lf 3473693)) (node (node (lf 3288719405) (lf 8043591150937750011934) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898132676) (lf 135251340042282) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307497500845) (lf 16510713964) (lf 130307497500845) (lf 130307497500845)) (lf 3424597))) (node (node (node (lf 936845490254913676) (lf 8043618164838932889616) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16711622839) (lf 7379508373079091216430) (lf 16711622839) (lf 16711622839)) (node (lf 52232641470487) (lf 6272559594774731063308) (lf 52232641470487) (lf 52232641470487)) (lf 69827377979483)) (node (node (lf 85835946946058649289785356) (lf 7896017195049270280216) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4228341815) (lf 10805673996) (lf 4228341815) (lf 4228341815)) (node (lf 8389369947) (lf 7748371182666264117268) (lf 8389369947) (lf 8389369947)) (lf 3219847)) (node (node (lf 163831125213227) (lf 7379517370382741323804) (lf 163831125213227) (lf 163831125213227)) (node (lf 1646665) (lf 1157532866709061658) (lf 1646665) (lf 1646665)) (node (lf 16242262244) (lf 1108019659087446042) (lf 16242262244) (lf 16242262244)) (lf 3375405)) (node (node (lf 1466419) (lf 7896107270340352737310) (lf 1466419) (lf 1466419)) (node (lf 5436465229) (lf 1126010968322555978) (lf 5436465229) (lf 5436465229)) (lf 139653681889454) (lf 3244397))))))
set_option maxRecDepth 524288 in
private def p32803 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cc0df8b531b4a0a6c6d94b53972a2d4c19d834d047604cc04f828713712e561638de906762d3c0ab89bb1b26226a1ccc0cd01e6019c0278b9507311dd618982c6873312d40e181bf023a033c00d801700320014004877507322e941e483cd0b5e2d2c3558e370d992e9600480051bd634821ccc1bf058e37a419d833f062a031c3dd889b00b637ac0ac88ab1a420e642bf4b9580ce03cc02780091d06019c079804f01aa12d40e181bf019a033c00d801700322e541e683c30b5e0e945d28b530d561ab41a6834f04761b342a280a508ce15da5d2c2c706760d0418c8b4f0d46090c3664b95801239446df4b53969e055c4618d93148d2d3e04f8b5301491eee4e98d93113d0336079811d002e019c066804d009e06a40db81b3035e001c3dd861b1b211eee1d380050012001c5a7825101621cfc37f87bb172a361c1c984b5098a2e946828cff19fa2cec2d882c10d5610cc22e84590d992e965d28d9b1c8236725d2c5b105821aac10a86f30a3a08e43664b95879236125a7c21704260acc1608d0517462e9473047759a520f24695472b9a360f2468c40cd81e6001400380cd0af6185c30d8d351b3e08d404f80a502c60a1c5a947078ea605ee4018778819b1cac079811d002e03346f68ca5002e019c003817b04a202c439f86ff0eea1eec723818f02fa36020bdc0cf0032019c10b8213051a37a406f87530e0e1de43df8e4705d20a340028007031e2d3c0bd8d9719f22e4c5ca82b71cc308b41aa4ded819a1cac079811d002e37b4652c05b194937b600b8067000a37b412880b10e7e1bfc3a787750f76037c1468215046a391c0c7817d1a0d37b6067801900ce001410b8213051a37a411a822b01be1d4c38387790f7e37b4723ce4700a937b6174828d031e06e40ab817b13660c545a14b4f83d607cc4d940cd819a03cc0338009000e013c6c280071cd1033639580f3023a033c00d80170032019c0028009009a013c0668b4f04a202c439f86ff0e9e037c1468215046a342a6f5c3c90b16393c695472b9bda13146f5872a96a712b4697472b9bda1314395805b01aa12d4079811d019e2d4a6cac235013d2d0e5a08b4306a92d4e03380050012001c026804f031e0e9c5a98e611b2a368a730c3911c1338240bf4b5380ce013c1d3804d002e00640028b5304a202c4730873e96a7085c1098de916a537b60798067001237b4027861b1d07374c1e48dc89cdb160c2bf4ded81e6019c0048007009e37b46c28e698792361a6f6c0f300ce01340c7804f01aa0474067801b002e00640028009019a0944058873f0dfe1dd45a7817f1b452d3e1e48b4f046a34325a7c58b0792058c6f6827b013e02945db8e6c819b085c1098b4f1bd208d40ab822b079226ec44d8b49019937ce30d857e9bdb0f246864d938292033625880cc96a708ac5a98157086610d444d84a11a5f0524066472b81aa03cc08e801700ce00140048007009a013c0c78d9302f61dd437f872b0e7e019405980b104a211ec1f384b51be637b42628d2f1bd7186c30e8dda9a5f10d410b82131b122d4e17581b9046a08ac6978b5116a637aa6f9c3c9074a15f42d782131a5208d46cd4ded9b0e2d3c30b861b1be52d3e10b821305d606e411a822b1a562d3c5a68deb856e0d526c9c0091b460f246c94de9828a0c5c0994d93896a001400480071b2615f46d284c51a0e39046d34d93896a364c2628de90c3618746f64de98afe162c6ca4d939bd6364c6f4861b1cd13a063588e789cff108c73ec3931cf71ef43ea4e7981be1a243aa87ed10551e3e058873f0dfe1e3c1034e778b6215fa73ac5b30afd32961ca8e3d0f760a3437f82170e7e09440584c898af6185c5898c89194a08d4052809f02c612b414380cc9ce70b9c7224e718b1639be2d6857e9cdb12b40664e6b902a1cb2734c58b0afd399e2d983a49ccb16bc1d24e6388fe11f42ae4d959b2a390467c4e618dfe1eec1c84e5f8c2a123421a4e5d8c36393a72ac5ab1ca9396e41f879c9cb316ac1d24e578b6639561fc83a49ca716b4160818c9ca3162c727c5a90afd393636c866c9c971b64724c5a90bed391e1d383928daf1ba436b4e458dd6143419b81070f46390e419875a9c83117c2194e3f8c2a10d271ec0df0ea61c1c3df83949c771f54413c815104d38e60d7804c990f321c63d82391945321e11b8235190d38de2c4857e9c6b185c2bf4e338c2e084a3f1c83f0fc51f3641f87cc8fb3108c3ec86310e162042718c8230ff938be12181648aaf1e643cd87110e261e8c3ae83370aae041a3a0c8030e81383e70783949c5b38ac0c047018e0200023bece0d0ea11c3e387877c9c571dec384c0010e161c22714c11d01be01943a78e27904a1caa712c6190afd1ef640a87bc8eef00540aa47038eee0544381876a8ee31c3c3b84e2387920dca710c7690ee51f463d787d09bfb00046fe81548e9b03d400580dd012a1d3439cc8230e71387e07a80dc9c33081470c84229c3b1fb43ec4e1b90061f5a70cc7d90fda1e5270bc0f5001602523b4c8230ed1385610f82048e4b208c3924e1390061e4a708c3931c1f00043de8e0d902a1c02705c01502a1380e701835e9c131dec703c7ed0f8138161d683929c071ee43d7c8230f5d38060a98dff800237f63b488230df137ee008819d076603d40234df9802205526fbc8150eed) (ReplayFast.packedGroup 6 0x3cc5cd81f300992e6e0798b9b1a0a02825cdcb9b17320d52682c0f306ca013a680c89b19f303cc2dd48f3802e006444d867d00ce001400480071a0a027c67e8ca7009a06cc17588f319f1329e59c8b3b06aa07cc0fd8055113a22cc1ec83db1a021b2c6534d059c7201340f981bf013e34126cbc5690715341633e80cf16860b34479c2a111491f060798149018e34bc25684b111e602944dd833d0f822eae0ba85bb82ae0132066c11d019e005c00c80050012000c00380cd0b760cec5d880f31a0a226c1408baa9a0b0a0c1438c9902c6162c6564ca78b7222da2dbc46b06ca11b4454850b020e1d7c38a87c7077a16d436688b70b6e22cc20ac4150c1116ee0038003001200140a1806d00d6006400b801b019a0e642dd833d023a1f040b9889a9943168c2f44c9b85c611ac1b288a90a16041c3af87150f0a06942da85bd0d9a22da5d5c09f18f90aee15d818c8f830cfc07980c71a5e124425684b10966129c05289bb13fe27f450185070dda1f044e582e31a091f0619e833902ae327c0e883710bbe0db22ddc11d0b751c2e17188a70f8205dc0d087850e2a1d7c08385070a1622b44548365195916ee07988f31136229c385889d1a3616ec63e82e3114e03cc05084a9193605dc0d087850e2a1d7c083850b175622a264dc7c105d2090464d88a48f83033c65087c09937326c14d8c9c994332a414d8caa8b77346c63e889d014208d41198afd15f6327c653835506ca0da40fd88a9116616ec6508d218b46179a68dc09f190631ec645c58b02c91c2e0f9870b1902027c57b8c7b15ea06b41aa4c8183e60bc40ab8c7f95fa2bec1aa470b83e6033c68d809f191631fc640829b0e15346e0f982f102ae071a645c09f19162bdc57a861b06aa0bac10a48f381e634bc4798491095a12c425984a7139627fc4fe8a0305c6141c3768d05820e1d6c3ae87110e261fc43ef8e6308951cae16f8d20889f0b7c0e18bad115a141c083875d0e261f7c22786210c521cac45b4cff829234bc2b88354972b0f6c0e44b5390361e6a066c0f3023a033c00d8017003201ac03380050012000c00380cd009a013c0d78b5306762ec45ca889b114e0a0404f8d0519fa16c41b38d0319f7184c2bf4b9582860a1c69589b91376060c4d9805b06ee26fa5a9c0f300ce01340d781a907322d4c0ba889a96a703cc02681af035234bc258817513752d1e3068e7691e7052467f80c68733033c0a288f302650336066811d019e005c00c806b0286001400180070732099c19d834317620b1c3fe82d91a56226c140827b11423484451439987320334079811d019e006c00b801900d6050c03380050012000c0038b47067e346c479889b114e365c5ca8b5300992e5619c80cf19f633e4122829b11422e544524b53819e055c4508b9516a622925cac2df06720bf416783130d26228c45b82691c8923ce0678b9501aa23ca68dc57b01e6031c6978561095a12c409a80a513760dc402681571a6a18346cd4b4781e6033c5d88d1b1136229c6cb804d019e1c2c0f98b47037e33ec14d8cf89b2f028404f8637095234d45d580549a6b055c17882469a3703cc0a480c719fe01321ccc0cd01e604740678017003201ac0a180050006001c1cc8d1b06760d0c5d882c70ffa34ac44d828104f6027c45088a3040233ea695c2d904ce0a0c143827d136a26dc690c20105fe347e2ab82249a370e6406680f3023a033c00d801700ce001400480071a3633ec67c8d0519fa0a6c026870b06720cf40e48d1d8b4639b268dc399019a03cc08e801b002e00640338009000e01340678d1d06720cf40e48d1f0142027c12385811a35347e69784ad0966029412385810c96172c2bf4d1d976233fc44d81f302e9346e236857f0b46366a67fc1491a5e15c425684b1014a26ec652c2f103e60d52385cbb10f820bac385439981e6019c1cc804c924f052406348f3867e04d419085610a7a151c69788f300b6249a5d8c14502652eb62548bab881e2e961b2838a972b0cfc09a8317064215842a38d2f11d7242402d88ea8f830b1c3e081330e1722946c989e48733033408e80cf002e006400281bf07321c2c19d834d058e04cc5a987fd93720a1c452470b873206e40df811d019e005c00c87fd02ae1bec38580c7113604d418b853d1186035446747fd873206e40df80cd023a033c00b8019000a00243fe81630df61c2c2c580c71a3a346444d829b062e230a3fec3990ff92d4e684829b1a0d2d1e5a1829b168a2d1c1aa4b3f8ec20cdc38b87a88ffb05640028e4f1a2d1f060a281491149180659e8b3f06a90e661cc838d038603cc08e80cf00360064033804f0c020cec1a6823b0266027c05282870a2e058c4dd858b081e0f7a300c0f30032005c00d80cf023a03340df8b53073206e40e1818f169e0574300472b8a3a1b32385c6fb02660d5444d85711a5d1bee0a281491135180603380f3009e0e9c06a80cd0e562e5414d83931b7a36dc3dc87c10df61c2c3fe877b0b8205f430081d30b521b742fc4b959c9e36ba395c70705362ec45d683548e0f2e9c5d583548733063c06680f3023a019c002800907322e545d2804f0e560f243838d1c974b346c68f87078536037c383817e972b03345ca806701e6013c00c80170036033c08e80cd037e2d4c00483c91b620a6c6d14b958032005c00d80cf023a)) (q (ReplayFast.packedGroup 6 0x89412a8a45061e288239fc95b00b62542169ca1f00b628b2099c145018e34bc24885610ad215c425684b10966129c09a813905fa0c5c18e8321064a0b4c07180970e7e1e0409986e90dda2b1a099c7dd09f604cc54d855715491f7654e8557154d1e065618a9915461bb42ab473f95621bb45558aad155e1bfe27d813285a70bf41698a4714b628e44ac82d90dda09b4349cb3f01fd0b4e052833d05fa0b4c4b8897f133a266c4c286e904da05d40ab896505ae05e419b81a10f46112e419878085a70cf419c82d301fe1d6c3ae875f0e221c4c38a87f10fbe1e140ba815704861a4c283844b08a21cfc37f81a5034216d40bc86cd151a188c54746ff94ee1bfc53c473f955a2ac437fc6ed1cc51a4e53a8aab150e05e40d042d3867a0b6417184f914dd04ce29287dc819b050c0358019002e006c08e80cd0266033c19d8bb105a6226c14488b5000e001414088a104f6228c3768b9b01b21d3c37f873f0166125423d87fd114e221c1a7834d0686099c03389bd03aa18843138625115a22dc28d84a90d9a1b2408b86930d2a084c21a82c708de06dc1b2805097370bfc2ab49bd8032005c00d811d019a04cc067833b17620b4c44d82811142229c16e82d5113a1ff4459c34b06761e64459889e8f33060c0ee42d3869a0d0c13380cf000a00240038283050e0a2c49789bb136a271c25880c901322704313849903aa0b744d887f7137a140c1cc41d58dda08a40ea87988267047400b800700060024002814300d6006400d80cf019a1c2c099889b13960b4a3fbc1470a3e012c08b47dd892610742ae844b0f071fc438bc8330fb9148638b87f70ab90b4e08e8017000e000c0048005028601b403580190036033c066870b0266221c0a3889b05a60bcc3c181150a3e148445c88a9116e22743e4c2e50f911e0e08e8017000e000c0048005028601ac00c801b019e03343858133110e0b4c1798147114e226c04e88ad117222743c1835503da1eec459c05b06ee22aa3c1c6f30dea1bdc45b88b5116614141728623093216e422881a50fbe206c3c148b983e613e60ab817485a7001c0018009000a050c036806b0032005c00d80cf023a03343858133114e226c44388a1173613e464d82d3068a0bdc17d889d116e1f2445c88a90a3e3414456862902ea05942c585891a4934161b28cfd08f216240b24c9b828e04541aa851f0a4207cc45488b7113a0b843e444f9823a005c0038003001200140a1806d00d6006400d80cf019a1c2c09988a1114e226c44384f905a60d1417b82fb113a22dc3e488a9081e22e41c5836702ca05d245cc491095e12a445a88ad04e6189c28283988f9314242de81a5077a1e1c3bfc7f90f9113e60a1806b002e047406680070006002400280190036033c385813311422e6c4438147114e226c1aa81f303f607b444e88b30f760b74377805b11561dfc45c811709f2146c28f8521115a22a445b86290b7a06943608785100e20da45cc1470222326a3bfc6ef05ba000c00385230a72151445888b9061e3404058873f0dfe1d3c06c81790d0a068436a8c9d0efd34061348cf9866e1b5c653c7a1193b20fc41e4c9b881615dc25480a29737001400386e70de21bcc37a88b9116e22d4170862504e608a43cc87110f460cdc182830b01b202c457ec74f140b209439f49f985c209cc31285b68267001c0018009000a050c0358019002e006c067811d019a1c2c0a28133026a0c842a389cb117a016c46449cb867a05ca2abc2d504d2080419b8557044924a6419879891ef23dc02d8928937323a402d89029277239c02d88fc8f83222c02d88948e1705240638d2f092215842b48571095a12c42598135137627f4501893b0dda025c4ed862704e605641cc85030a0a27e450282fb06aa045c17e804b13960b742dbc229066e155e3cc88330f450e6637684510fba075638888170ce105660f981ed13961eec16e82290f321e6c38887130f461e0c19b81d50341033608e80cf002e00640358143000a000c00380cd0cfa0564133833b06862ec41cc889b050209ec45088a305be1cac3fe82cb059a07fc0bb82250f36155c38983070f06227c0d0818311390e661a1833b04ce0a0c143827d1a5626e44db89b505960b3416f81ff02ee08943cd85570e260c1c3c189b30342060c4d84159819a047400d8017003201ac036814300ce00140048003000e0e643e0889b02b231f445380050012000c385867d01e602842db8cac8e1700140048003000e2e6c385823305d20904452829f19391c2e640889d114e03cc3858239046a028457e8c9b193d23ce21180df0ea31f54227c8150ea1056600b8399023a006c003800300120014033814300da006406687c1113623cc19e815902ea019c0a1811d07321f04680415980ce005c00c889b194e0cf40ba801711420b7c1a0833905fa19f407980cf00d6050c03380050012000c0038e39009a056468c82a1114a0c4c16788a303fe09a468f4159802e006444d81590036229c33e80cf02860014004800319f20dcc711844f07b2106c26384f5116133e603380f3002e006c4538bad009d329e19e8b9b19f205aa2dbc341067a0ce4235846d0b6e1b2417388b6973703cc04f48f3802e0e6400d88a70032226c33e80f300ce0014004800711e634045cd8cfd1a0a329a5cdc0f317363416178804c9737) (ReplayFast.packedGroup 6 0x18ce44a88fd121218cc48148ab910e228c45286331141182637b86088f77016c02c87ba907b07b40b947e98a1e14441b947c196762ce41aa479d83e605ca395c323062a0c6c395478f9156015c47745bb8f460cda169c323062a0c6c136872a8267272c08080e1019a006c00b806b028600140048003000e04cc453889100ae23b40f685bb034223740ab8b7505a506860f682e301fe1d7c38a8785034205dc0ee45bb813e2cd46788b3719ea31e42c583550a4706fc0b241338202033403380050012000c00381330a4616ea3acc40b071215da291c0670142148c64a471b9146015c47445238e36148c5ba471b85a62eb402a45bb966a2cdc63c8ca50099148e5bf815706ca0152169c15716e63292099c09f166a33c459b8c79009a07cc0df835482030384066801b00ce00140048003000e05240638d2f095a12c425984a705a604cc19e8101014a03a41898bab0a460dc42c581748a4719ac65e415b885e10c430c84f282030cf40ba8067020104ce69784b1095a15c42b785690292031c07080cd0036019c0048003000e04cc0528ca5009a148c0f684cb01d60024001800702b6327c1b8836d0b0615961cb83e282b70024001815b06e232b2291c149018e34bc25680a50a4633fa099cd2f096212b42b88149018e019c09942d380ce1594169833d063203a40ba8d2f096212b40a480c702032d3c2dd810085a734bc25685710292031c16980a5194a01342fa8149018e34bc25680a5094e12cc2b8856101d603a434e82e90dca17c43ac866904121c6a3accc890e37062416445659a5e12c42568149018e019c26581ed064633fc16980a50a470ba407444cb8996016c02c89d2899727ec02b8a8485a734bc25884ad0ae205240638133814a329402681019926325c0ad837081c3033400d8017003201ac0368143000a00240018007028a04cc2b2826706762ec409c85230a7a150c2a385490202038416988c511aa233c46186e9060a1a142658279117e0b54369c6d3194e0cda265c8d50dd2233437f88cb0d0a0c144608b9b0da622fc41e8285013a1c6c468866b1a4e1fbc24a83650aba13f446342d38ac60d3c1a5833b050209ec144892d05a607742d6818b0bee18240d8816e85a7050c49d89b9173623aa080c145067604e42a485430a7a157c291834f0686050c169888911aa233c46686e90a021bfc08088cb0eb21d6c38d87110fd21fc42ae8e63092a132c468867d0cfe254c46942d3828a0cec09c85490a8e14f45d8826700ce0a0413d8289125a1e3c140834b067603bc3cc82d28f1f050c47b87c1127626e416f830b11ae347a2b2c1330036005c00c856506421e3c46288bd00b60a961bb88c884db224448f890512021ba416c80ff0eb21d6c38d87110f3a1e8c19b826d04a6246c152867d0d0a1a0448b891d0c7a144c364478f93961592395c94f123d18ce134872a8acb04cc0a2801b002e0064035806d0286019c0028009000e2ec409c855f0ac2159429e85430a8e152431980e10f1e0bcc1aa8955118a235446788cd1192230c37486850dfe016c46588bd013a07ac0f8811900a20d947248d2892ab0bcc1aa81fb03da17f23c7c1430f1e22fc46a88c30dd22e6c47088c092a3185c10a478f92a21e3c4964951828605cc0f6893b11d62e6c4dc88e184b6085430b82628f1f19ec33c860b0cda085412d4633828a04e42a485430a7a15942af85230266033400b801900da050c002800900061e3c319888911aa233c46686e90a021bfc08088cb0eb21d6c38d87110fd21fc42ae8e63092a132c468867d0d0a19fc32188c311a60ba43644633800e000c002806b002e0334099878f0c662ec40a289550271235e0a188f70f8226e407f830b04a62cfa319c145027215242a385430aca1584291814300ce0ba41aa81f303da013447b87c10c66235c17180ff0eb21d7c38d8715107a1e140d0817711c226e4104825f0592184c33248e186161b5a46bc8d700b62382319c67b0cf218843198c8704b619b23c7c145027215242a1853d0a4604cc0668017003201b40a180050012000c0038951125a1e3c45f888911a2233c46682df12c924b637486ed125925c614e820692cb140407f84950e7d257e38c87fa8f1f001c0018009000a019c0998bb1028a04e42b2878f12ab14f40774951828a04e42a485430a7a15942af85230286254445f888911aa233c46682df01fe1ba428087590eb61bfc38d871111961fa43f88e63099619f4342867f1186234c17789538c761b224a8c145027214f42b28bb100ce1e3c077494f8dd21f7e48088fb173624123c7c14505a607cc175835485a7013468d4133828a046c066801b003201ac0368143000a002400180070266099c19d834b05060a1c13e828b176204e429185610a7a150c2a3854901921e3c16980e101321f7c4a78b9b148228fc37f8a3c929f293452786ff14951f7e5198a2f0dfe28c2169c0190f1e0b4c077478f8dd21bb453442d3851a033400b801900d601b40a180050006001c16987df0f1e03fc4af895312aa0c2c680478f800a001c3ad875d0e221c4c3d1879b066e253c11282550f1d253e51b830b14511f7e3ef895305ba1e644a748198e2620623efc2df146628d45188501092a1f76080873f8aba1d6c41987f085a7050c169873f05be03fc3ad875d0e221c4c3d1879b066e))) (q (q (ReplayFast.packedGroup 6 0x1c463a3881b0fe51c2e38a87328dff20fc3b246e78b060dca349c0c30ae2041a32ac58902c512ce23684b28c9f0d7c183c30702a5189e38c87368b6f0d7c18381508ae31d6c41987448aaf1c5440244cb8caa15ec32744b38b0e0dca24cc00906bd125617086c0892320cc4184399802a0d8c3db877102a90c1e3b782fd8fda1ed217dc61d0afd0b9638c874a85a7187410b426d8c360b0c10b4269884a099e00087d710061c12112c2c301d1075605d81a1800200b437c815b90461c72095c35306820772094c2231bf10406261842281ff0a7410240e18b320d82066c6f70de216b42fb40c7860e09a419b409981320b6c16b896c8133258c1728994812f1cfc08340198036005c00c806b00da0014004800701c2033404b8099018e026413d80ff0202016409489010aae2442094c12906ee0de4492412984f602bc1bb890282030a2413d82810696099c0a188a71142228c45a86ed17361ff408088ad0932189c0ea82dd11ae2272080c289116a040424a8379115d040628d8289116a0a04450834f06960d0c19d826700ce0404459889d03ba0b7416281d50c42189436488b68203146c13d82810686051c08b8711175a060c02840ff84f60264169871b0f1e03fc02b80af11da0dd447840ff8132229c16988c681330d3c1a5833b04ce051c0a18283050e09f414580ff020204ac02c8129145628e452d80af0dda295c5cd84a7148e032404c8a550932189c0ea82dd0f32286a094c28b04fa0a1c141834f04ce051c25880c9013204a420581a102b60dd45188a6714c6299437684990c4e13ec17e415b815e29045148a3d148613ec24c8627073104a61a5833b04ce29845168a3b14be1bb424c86271736075452482dd0f322872080c28b04fa0a1c141834b0676099c0a389bb136a26dc4e384b10dda03245cd80990ffa270424c862703aa0b743cc89b081ff03fc4dd8057144503fe07f8147028612c406480990202015c51080af06ea289a080c40b0342271c4e089c506ea1bb437f89c281ff03fc02b8059144903fe4d9805b137d025e06680e10036005c00c806d000a0024001800701fe025c063c89b04da231204bc1470286031c6978d93012e026424885610ad215c425984a7137628ac52a8a5b14ae015c02c86270dda09cc05786ff1446294c1cc8a3914b21414281831b14ba294417d839706aa04040f585f50212057c131825b1946184433240ff819a051c070801b002e0064035806d0286019c00280090006001c07f815b114e015c094812b00b223b448881ed044a0bcc2658355063624042abc0af06f62452265c6e70de61bd448e891b0aae027426589128aaf1bdc48c86f3123a0d0457b8b4b0f82237402885b907b62d5a112c1ed028e23ec395822506aa1b9c37986f5123a27e448d422585da0bec48e86eb044a1f7a265c4990c46141417ec55d0f061142152c55d0dae32743f741a1828e1454469415b800e000c004800500da01ac00c80170036038406680ff0f75056623680a281ff051c0a180c71a5e364c04b8099092215842b4856f0966129c07f8057025205640f682a5044a056c0d0826904e62aa2112c31b11c106860ad81a1044a1bb456280af15510a96176831519fd08962ab878105aa2aa431385b683432a7c0578aac82b72a440578a9a82b3050c2658a87151229fc546862704e61bb41cc86ff0a062a2c5418397020204241f183e10b060dc2080c15b09dd03fe69784a70966051c0638099012e364c07989ff13fa1c2c4ed8a030c4e042c13986ed02b21bfc67f8a0105fa03944f282d50b6d033607080cd0036005c00c806b02860014001810104ce03fc0d088c513762564141828b025228ac3ee8a5a8343099c1408287051223ec45388911196246a07fc10104ce03840668017003201ac0a180050006001c15280ff1136222402b812900b222f446482250d260b7c45f82790341089637485f511a903fe1338143050609f414580ff025201641bb82248e27162c0b1471186860cec16382cd0c67186c1094225945a29843ee895a81ff24bc4da89c7136e0b7c37680ff0eb61d7438887130f461e6c19b825504490a96080834f069a0d2c19d826701c2033400b806b028600140048003000e0a0413d828705120a94679888b113e320c63d858b02ca07740c180ed0c6622aa44fc28704f60a041a7834d0286019c026804f113e38e40c18cfd01da22ac1b3863380b21d64319489f86960cec0ee488b82861c6c4458057060e221c45087dd1169222e44f888b11ce23d4465c1290fbb0b7c376869285a7016c02c889e854b04041438281013d040607080cd0036005c00c806d028600140018101054a23144dd89591a5e04ac24884ad0966295452d85070dda1f72152c10101c2005c00c8d93113609b602c82a4834323040578375119904ce0f581cc82030384066801b002e01ac0a18067000a000c00381010266232c453889100ae04a4476826d11d22bdc63d8af503420ce416941a183da06841aa88dd035a0772136c891013e23a4475833906820c8c18a831b04d923ae0d08c8111b923a60f6804d01d2235e18a879891a714e42bb48d1895211ca3e0c1f30f811d6629c87e90eb11f060ab82f10f81232e08080e10036005c3ddc83d0f75105637b84148f771eec463c3770f1d230e5828b0706a922561b2851707c1) (ReplayFast.packedGroup 6 0x2a360f981cc95171c143a980da95130bc40f58354950f1ab4352851314712a165868b0b06a92a0e5c28b8306a929fe30686490d5529e621f863094ef162c53081fb06de29d6208860894df10fc6894a6987660eb4656495b8c3608c44ad4a6780021ebc521449987021262532c7bd072525360c7894c94c70a040b94a618b1610540fd81f702c1297e00989b51139297611d816294b703cc0234a59886e295e25a842294ab266c529c77b0f2a23c2528c0130892290a526c009143d292e0cc804494930e9c1b949c7938e1f0a523c00918852916004870094870eb41b14a41840e28f67098704947718642198431090a136a51cc2f50d9928de13f8676946b12d4219426582fe05ec102426184ca0cec1304a33896a10cc518c437145b26d41b14a2b88b610ca514c61908be10c4219836d090a0e1c26dc4d109b615da513c0111a15289622e84309447186421a48fb8212205407580a1014a0ac415e814511f5288673e8424943f26d41af4a1d800a1c1250dc729008d280e161881493ff086426549fd872a27ee73d842293f316a43c749db9af2110c67a49d381d6051c08685769227131448949cb86e610dc21149c78e1e05f2354c2770f551a9e354857d0d4d27060038708937f1d9c19b49bd874e10dc1b949bb832a24424dcc015000e314a4dac7af000126be25a8392933b06540aa499b9c3a381c4cbc4c50726108c4bfc3a712db10dc3a440b58176001405a87410e09080e38487950405259637e87c30721257e00286fc92b70aac10a4959882602024aac24102c9254e346857e929f1b6c2fb494d851a05fa49dc3d906e524b618e8138923f00143844499875a126248ec0690089246e0ca8914923308641024917847220ca44ec3ad0882227248ac169000e0542489c3951cf6200a488c701000237dc3b4890982fe0554482c28d0ff5240e70e876e92030be436648fd80d2000c3808727008923ee141835491ef00340a8478f8c1a1e3a47ac21d1bf923c614d88ef840a05fc10c818f02c923b62d4881a91d710fc21048c58a422112455c23710651e2e0eb878b0df1227600983629067186c1618214904b1f441b148238c52081240dc60d1c6d205608480ee901f0ecc1c8480d831e1e92403c5ff096a0f9c1ca4803898a10923ffc27904c51fee10c82148ff3042405247118c06155c3f74097827e025a322c4050c8905060a087108e3304fc38c47ed827e39123eec49b0fb91eb609f8e728f3f126c46246d58dd6227224ac6ed0929041609f8104820704fc0814107827e041a368c6e90da9050e37486d080e7050c03946718dda19c235dc6eb0d7501e60a1807880eb050c03a40c38282030a05fc141017d03060a080c08d7b1bac35e46c18dd61b0235cc6eb0d711afe37586be8c071bbc30147898f5a1e223b1c7ad0ec51d9e3fc87668dfb1e7c37e47978f3e1e5a3abc79f0ead1cf63cf873c8e471e7c39147558fda1d52394c7ed0e511c863f687208f9f201c3e747c7900e1f1a3c5c8070f151e1640387848fcb206c3f247eb90661faa3e2c8330f891fd6401880e8ea7200c3a9473b90061cea3f9c8150ffd1c9e40a87268e3f209438f47f1904620322aec7fb0ab91fbe3fa855c8f531fcc2ae47a78fe21572386c7ef0ab90cde3d483368df31e9c19b40018df2000237ec70d000104f637e8000825b04f40964077828601da097c13d025d1bce37988aa916f052c45b489f85d6227a3ddc1430f7522e614088b8912b103c44a48e9850234d203ec14b00f902060a58080822b051c08a407f829601fa089c1470225045e0a381168273051409c40c982920322065c14901951b3637986cc8cf71bd433d46798dea19e233bc6f50ced19d637a8674826b051409a4137828a04da372c6f10dc91b2e37986ca8d931bcc36446c78de61b1a45ac14b11691fde17b87f691cf081c0bd817e91c31abc35548dd87ce17ea3d5c3370aba257c3d547a18f420cda3c9c3370f5a1eaa0bdc17b0f25235e2d381b703151c16382800091ab12d41d148d389ce0e92414c8031051232e2648394919329c443ac963006e21d243dc87b1102017443648c780b2016c4ea472d846a0292032c11d00ca0004706872c918b04fc04482750185191601081e5006a1caa31ac6350c8a15fa45bc1f500fd22d620c81fd010122ce20785110aed22ae32485190d91228e37982850c7a19da08cc1470231227e0c18132913b0b9c35f48918b060dba402c55f0ac60f8a3ccc5a10bfd1bfe2ae86ff025d031e17086eb03be16f406387991009222e2f086e6907f050c01b850b020d20c609f82e3006a041a402c6eb0a0a18a4360477d80021df406c47fd8c1e1184219471184ee127c2ae8711017d1f7e1e4804e8fbb022428386928faf096c3e0c6170cc91cd63fc87348f7707a420380748f6b11b41b847a58b1238ba38cc50d0e321b043d1c8390ec31fe43b0479b8c1615fa3ccc4910f451e3e2c3857e8eb71d6c4d7899701ae25323adc75b13ee034c56047838b1216040e8478186ca0f923b2c5810bc91d6e06a80d114311d2e150817e8e93162c1b947478b160dc23a2c1410a1a021c38c469382821a4a39fc33701821e9439bc81b0e8d1cce23884ca8e631e9419b472b8282030c03c871d8e8e206c398471b8ff21d2238cc2e7020d125631284948dff1bfc3f747158aba)) (q (ReplayFast.packedGroup 6 0x3cfe30985a30d593cf62d1860d0d861aaa79dc51107c53ce60cc83b319e939b60e185851dde0f6c2f38e6d0bd13cde3078b3e9e6b1c1439d8e13012a03541024e8d857e08d410782150afa15ec583818b02c607ac18d81ad1d193cce3c887d5040a108c10c8f31886e0292797c7b31c363c7a796c2bf1d213cae11b86110ca53ca610a8279042d3c9e1e4839e9e4b08740aa8f23840a063c146818a9e43169c2c28eb49d2f0c4c0b28e970ca9398e20486191bda18645118e6308653c7e22084229e3b0adc12c82169e371cec3b64e3b884638ec3444f198c1a160473b4f178aea15b41ef8f009e2b0b140744961833a23da46cc1470292236404489609e2708dc32a4f1187022b52787c6b10fb13c3621f8b589e17051c0a28347067e3a0a784c28d01d13c1e3588449044618c2782c34d068e0d4419f8a8509ce2be2781c14b028e0132780c14b028e013a77fc21d04093bf61a6834706a20cfc542844116093bee39b87308ae30c9c1948571020d3be617386bc9def184410943078112021c1834ef5886e08640534ef380ae2bca778c61b05561a92777c1c302c93bb6263842490df03a428a8118839f21bc05488548397072c1a281ce9dd70d2c1a1827902c6057c2c281cc8e3b09dc24f80c10e3a01da41ec27b10793ba613b86709dcf152409c4ee5898e108a771c1c103760b3a0dcc1b9037e0b3a770c7d106c11bce17a86f29dbf1b0c3524cfb8b5e33ea76ec43701413b6e20b80809db30f3c0e180509daf06bc0c54137864a152409b4d97881e365c1f24df9835e37e213fc27f059d38362c4879a9bf306240c58df91d65147628e8e0c9dab10fc7424ed38c1217e2768c1af03620f92767c53b0d3a1b92766c4af09561d1a765c5b306360c4c0c64ec98d4e1ab430686cc9c1b383436582ef85de062a763c31f0dc93afe75f83a09d8b17dc761c5ff1d8307c43044ebf8b161d241d1836f095214e4287840b05a1128e29b84a29d7b06c42c285e89d6706bc6518ea91d66059275dcb3b0d793ad60c5818902c2059475682e91d693ace1748eb29d7316b40c44eb7858a03ba75ac3151d6707b41674eb18a3e0462757c51b02313ab60b2828102c13aae1c0835e9d5306bc651828102c91d5e3ab87c29d4f01a40154ea58a2e0b42751c16105e2058a750c6670cda3a7e252867a8e471c8c3db4e9d817600b274dc5ad0315128e25185769587169c2bf465984fe2b0c33d865916e50abe157818a9d330f141c482d09d2f09ec7474e95863a150c09c4e938a8e15242ff4e918b66062a747c1f305d60b3a746c27b059d3a2e07a8ad89d1305140a382bf01d136560a381491b293a1674283629d0f11041b14e858fa2108a741c2c901d124960a38149014122be0a581450292249442a8059115d39ce30e84309cdb0bd42ea86f30e9117962f285e705ea14743644e698a8604d2731c4a10a7e0b42730c6d90cc9394630d82149c9f0bdc08a4e4984fe19ea51bc65f146d391e25286789c8b1284213848e9c6f0a2433d444b8a1a1244721844b0d7e041415081a284e709cc31286709c5f150418f86630dc92b161e38ac49c1b0be42f086ca8ae315c405f4e0989ca0e8a701c3db06dd37e60c48315031537b62888517086537ae029804f03ea0202544c5690222116c51dc0a501420a0c6974a298b560f341d040cd819a2a224e9c0cd145123ee06688fa916703344e94759819a28ea26dc0cd09b515de06688b286ab03343ac42d1819a15da167c0cd06a90936167833905a1092e1268343049506ae0d581889bd326d41b048d5874e23526cfcd1b142d3676069899485fb0d8c17e88109207240c2114d9b802a0c1e18383609af3187421a4d35833205f2695c3110da134a650e8741016134964a180a9112d223649b80ab1119347e30c8e769a33184c73b4bcb993a1b424d0c9a1141603445594b3789d203aa4e7ca7112ce03444e649c79a32259a37bc931139e03544e4466b800a02ec09e871f0b2e00b21a9c05900ae271a1a7c5b1058a062a1a4c0bd0f550d0630e821483ab00140ea412b85420602066c12b06a60d3c1a483410e0e2f2c335837b01991bc64db8a3f01562302095c6f70de205dc09585fd06f619ac5e547d78c26393a37ac5b1166d19ae37a86f1069e0d043eb866a9a372afc06889ac9a33034c4e64c8980223222682c4c50845340600a8cff86fe0d8267ec43f06c133d6704839299e304240294afd95fa02da653c9ed13c202b445249f78cfe27da652c3c90741328e0d78160993711ec2124c93802a0d8a644c22302a516de00a85b6990f06dc1f04c8193821dba63ccb3f02d92eb62d08bab8c162dca5cdc0151c052e162d0857e938f271c1c84b7f8b4e2cfa421c8430c052dd6414877896e716042bf4b57887e107a5a5c5a7036e062259fc5850afd2cee24887a69673130c2124b37858a0632586c39709d92c1e15f818c9443130c51048438aae210a3e2c7c507792bde2d1881a958f16941e783a0958b16941d04ac384fe19e2089c113022e0bcc0514ac18a1e13ca558c61b15392ab617b81cc955712a4250837c95530e241b84aa78c3213a42194aa582c2058c0c7821904c92a8e24885ba946b0eb41b18393086e28d254fce2b02fd2a7611a8214953710dc2184a998b16063c0b28219074e16f43a48a91886e18c2547c4e91445) (ReplayFast.packedGroup 6 0x23a638d8735093a1b5a114c6210c76346c28686bc82eb052c43f81e91ece2aea0a1c0710296051409d81471162050c06882d910e205d42a785590936125c24f8a0f1422285424084c10eb6196c42382290f25211e2b9814504ea09c44e289df0c8638da32dc8470da113062b9834d0cb619e2240c145028e0bfc18289e305461d6a0bac145028603440a5887105b222c4038813b028e05d44e2801f03ce09d4240875b11d2284c3778407065a0bfc4f182a30b3a2852196c27503ce007c19b832d0e6a1302474c14b028a21c409d85eb0bda28344ea8401118e0c045658f64890322c413a814b028a034443881e7003e0b6409d86e9060a0cb43c9833701ea211c39a80790aa21b420bac145028603440a58871116201c409d8147068e15b42408175065209ac13b827113c628544ef8f671426101c151875b0cba197c508852f0da221142908cf9103f18f4366465d8ae60d3433c42a38ae60d3432e867882eb050c0688145028e05d418082ff060a27544f1875b0bda284c0b685f305461f9e2b3834d067e1b9412e861b0d550a8e0a2865d0b1e28520b6c34d068e15b41a886cb0d9a1a3c0b64175828603440a5814510e205d4114c1e9045105d60a180d10902051416c80710ae604ec3c9883b02ea277c1518a151c6e188431e8cf90d7a285a151c14301a205140ba89df1162052c438813b09020b643988737066e1cd436b8f6714261d843d08e5b0f261f8441d83470ada0a8c36686210c92283c28387e482eb04ec0a180d109020b6439887371162021c0ba80c28fcb0224061883f08a2005c50f42a382860b640688071028a051c1a3835119f2285c36a86bd0c4a16e431089df0dee23a40ab81ff039205dc15146d78042101435bc0c3098303d403c4481828a1bbc114cf67142505d60a2814301a215d41a881750dde182450941758286051406888b1029621c40108a01010e086416c85730276051c2ba83370ec220fc4d0817504232e945074175907e051c0a484370a0e029c418810711fa2c5a0a1c8b1069a052c0a2813b028e0d1c2b68351029225144318303028626b43668621042218f431d897b014e269416a8271011a126c566832d12ba3d9c4d481e90e622d4c114814d02e90cb600f81e71df6030a108c147042105b640d816c8287051c0a182119356051c1a885750c12163c4d4414385b61bac0a28147128a0c0c0a58863116201c42b9834d027615d41a882110eb6182433d89a90c4207a40a18841108e12443c986bd04e214144bd86431349084635785730ace0d3419f82110dca19dc2d4860d0d5508460a28147128a22c4038865d130602a436c8b7080e3159c0a383470ada0cfc33e86cb0dae1b9419686570cba196c0388481053e0a8445884c101a2346c4d38983015e0842260c1450ada0d1c33e86cb142e278c50880ad04232db45b48b670d6208442d68f5916dd12060a281490ada0d1c33e86cb029604ec0a3857506a227bc43f8abf131e243c55c8aa10dd6143417384970a6209ac1848609157607a420387aa80e319f42b683470d96051409d8149097a131c2608671114a3674375807101a63dac65389ed092e1ea43f2848080e31bac0a2814b0276051c49c885d12fa2634054826b0612125c2408b6d0fce1f8c35b82e50f421c3403880c08ce305140a38670865b1b5c2b683470cfa1b2c0a28147103e0cb4338c0d701aa1a0c4a5432d8296051c4c9832d0ce23dac069885d080e10044c885eb131119c6452849f04ee15b41a3867d0d96367437584c1097a052c09d81470aea0d44290881d0c1219c435a87ab1ee2034c42e81e913213dc60a5814510d207a44f8432d8ada0d1c33e86cb1b3a22947b8832c932705140a389f301a6264a6cec145028e36727b8c14b028e3dac069830d10ba25bc20385ed13213dae0a5814510d2101c20089f10bd627a2452c145028e052444780d311490cb61958329065a130425e81450276051c2ba8351093e148440e88090c1219c4358860313e2034c4c8481f8cfa15b41a386cb0296051409d857506a205243048f6d1ed627bc43f8abf121e2af455d86eb05ce09dc24f81e9080e207c31382e50f26048c08f8f6f8f7603d405f4f6b8296051409d8293053222c40688a15142e21c47b58a129edb052c09d81470292263c4d689ab10c622644d4829305323dae3758277093e07a42038793103f207c40586710d62180a7b4c9ab01a2285267cc0d10a1a285a458c145028e052445880d111311b5e2b683470cfa1b2c0a58145028e15d41a8875b1ec23d7c43f86d703d2231236bc147131e15b41a3867d0d962afc28682e7028a27bc29a83110dd204ec36b8cf8918b182455d46d7828a27bc29a83110292243c0a5887f0dd215cc1a6813b04d609dc1388aa1157a2a5c7b38abb080e19e47a2865f156e1b5c55c849311893d9e2ba83510c113d9603b870b0df13d8e054826b137e04ba7b0c145028e1a143408d9e9ebf05140a3867f1b3b36744fa4f5d8296051c1a38351009e07427adcb8115f20ecc5c34f598c8215fa74fc6d90cce3a7c7264f5783d607427aac5151c9d3d4e15482149ea30a9c10a4f4f83260542065c283013612b40654f4d801a00541de4f4b8a2a045a7a4c5b307413d1e0258eb09e8b0a14321867a9e8712b4237446388c611a41684f41832a05fa710ce2102a9)))) (q (q (q (ReplayFast.packedGroup 6 0x92216fc14b10fe101c0f480710b6a155c30140fb8d1e01c4197833105c603ec16f80f705ce29cc54b8abf0bae2aec35c814b10fe101c0a4890f0ae61cac24d849f156e3d1437f46b994e62a5c0a5887f0292243c1a68351003e13e4527459b8d82100c59d444d8ace0cfc3f286e485cb17547af406f8d1e1aec45280711e7a18842da814b028a04ec0a3814910ba24e43d4852b0eb61ba435c863b0c7a029c4c5897909f6126c138808d16ba13242638b4d089a16942cd87e10e2e2bd417287a700de030a35cc145028e24e4188852b1b3a3d7c27f88450d711aee0388f3d0c421a3c2da8145028e035406b87a90eb61a1429483051082252c16d86bb108b2f2c4174841828a05240a388870c7618f40538941126a207e0468b5c844f05140a3868f00e23cf43d4875b128a0c0c458862102760a4c7b0829f0c7618f44d2897b04e202342dd8929044d1fb60a281471352034450947e78cba1f963058b848f53159c19f8bad0dc91bfe34786ff15791e363478145028e367a3c0c573069a0d1c2b680830112021c124847315291c4670b873900011bfe0a281471ed11b5e3478145028e2a844f080d312f91ade36c86ac8bb7168c2ed89528d53169c0c6468f828a051c0768b768d0707a430145f383d2101c38845b9893e1aa22cec5811709166e1e783a28a4b16942bf4071828a051c076807116ed12762d8818a892316c43c74273831e062a0ebc14b028e0e9c7ad80551c723d720b6c145068e15d42b6835107c607344e6414382861a0c3408a18828727dc4f740718ae60d340a581450276051c1a3856d029201c40a1816d01ae035444388591ece251c377840703ae09cc3ad868f060a1b2c368894b1082327427f82db09221c3435e849f0c4219ec4a44273828605b406b80d5093a075c0a3814b028a21647b38947080e1bbc0388573069a04ec1a3856d06a2149436c86cb1812252c27f82db0b721e9c3d486f70922206435e86210cf625242ce8273125e13e449a4525828e05142b9834d0cf2163c4a4449d828e05140a48887092e127c4a184c11291075e0b6814301ae03540a281470a521d6c2928943098225247b3858f128d05b62ba83510c1205140b6814303ae264c2c789f086170b9431386b685c3149429389ed13d217ac4f8814506ea166c4f241d7861605140b68143028e1b5c17081d70a4a14a44f684c10eb50c2e0a2816d0aea0d4437785f285c305140b681471272050c4528573069a126c24b849d13d627b44f284c10eb63d9c7b886ff0cf219ec7a2865f0c7627644f08d9d05c2021c138830b0fd91bfe0a2814b10d2051c49c85750ada00bc01b878113cd1b5e0a2814b10d215d41a884070be5075e0a18145028e05b449c8501027615d41a885210f4e157441c8e430e2e189c17281d70be718244f841d7828605140a3816d127214040a58869114a01c42b9834d03d2075c310867a83af05140a58869028e24e41a3856d1df227d4366863b0c7a27ac4ec827105be1b5c3f2416d8296051c0a180d310ba3d9c4c88407028a075c3ad86e902da14ac45280710ae60d3409d83470ada1b44422868f0d96367427f8521093e264c2f9867a8d1f0d1c2b685a91d9117ce31088410922211409d814709fe1af429082e1093625e4321898a83af051c0a180d30aea0d440eb86091321075e0b681470286034c45280710ae60d342f981d713260a8c4be80a916e21b6433c41d78296051c069885d12de015c20381e90dde14ac452813b093e1a3c290878d03ad1a3e0a383470ada13fc4ca868f0d9517ce0b685f302851a3e347881e8be7052c0a380d310ba101c377852b114a04ec2f985f51312016440f87e713260a8c260897d131a02a424b86fe8fcf127c3f3481f828e0d1c2b684ff09f626544c586350d991f9e0a5814710ba101c377813b0e1a1f341f7416d8296051c0a180d310ba2294038814506560c44091811f061a0c243ad896f12fa17b415189911326101c38e801f12ae05b45e785f30db21f9a0bac311061a1d6c2f68a808287050c2ba835102ea23123ddcab50bde2a02114c5351a5505d60a48143121e05d455e849f04ee08a40a3898f029621fc0a289ef02760d1c2b6835103d2101c13a8d1b0d961b3430687bb0e360b7c17180f701f62a5c539872b0c8e007c52781571cee07223ddc149121e052c43f814513de048c08f830d06121c745408aa10f3f007c41e8a4e8e371e7c20381e90f560cdc07c80fd0e6a1c6c3dd811d017d1e7e0f4879e84eb07a424f827705ce09d43cfc127024a048419b87350e363dba13ac2e70a1a101c0f4849f04ee1eac2ae8123023e189c3dd80f5028105d611481430292243c0a3814b10fe05144f780710ae6207c0ba827504d609c45278aa1152e3d9c1518abb0eb6101c29a8e370292243c0a3898f028a27bc09d86210c8618f455b8d1b0a0e126c75d4229828615d41a886ef118905d60a189ad103e05d40a4890f028e263c0a5887f028a27bc0388573069a04ec19b85bb0e3612444d58a4f003e1e7c55b82290cf526ae0a189ad103e05d40a5887f00e23d9c4d58407157526b60a289ef028e0c44184875b05462a8240fc1470286263c0a289ef068e15b416f82e7152e207c68d49ab8292243c0a3898f028a27bc2b9813b066e16ec38d84911c6e08a455b8507093602243d58121017d) (ReplayFast.packedGroup 6 0x5144a283030292226434780710b6a04ec35f882f107632743c9826b04ee260c37f82a30eb614d436840c3828e01cc4c78145128a0c0c0a488990296218c34780710b6a15cc09d855b0aaa100c203840113421fb44d185d90b8a17543c68099017e1afc41d879304d609dc4c186590dfd02fe3478145028e1a04042c5eb0eb501ce34780710b6a052c0a280bf116203444388107024603ec19482990602120437f849f02ea1e3467c86d5106a20dc41d87370e16050c061830b018203d4042840100ca01ca0a1c68f017e03440a2814b10e222c4083812301f60c044ea82ff0286278a0bac68f017e22c40688107024603ec24086ff093e05140a383050eb60c044ea82ff13c60a5c0a5887105b201c42da813b0bda1fb420381750dee178450580370a16069440487350efe148403a83bb07d617d450641a58296051443884070d0505d6203803503461e1c39a80790287007c41e89c48247052c0a2868f017e03444388071028e1bbc37587ed142e17542eb8a0b00aa00dc56441078296051434780bf01a221c40f181e913aa1fb42f6814b028a1a3c05f80d110e207a43f68071028e079437b85d9141600dc2eb8cf90f1a174c2e382d9116216d41a683470d4e050c36a8b151072235c0e1876117c220fc3a2829b0afe020c4ef8be90c22093a07dc1450d1e02fc06882d9116204ec0a383470ada03ec2a784970936127c5088a0f0dfe1304423875b0f26196c33e8f610c761b2207dc1450d1e02fc06888b100e216d40a380fb04d609dc13889e30dfe277c151875b01fa1e3467c8f610daa20bc64e86d10a5e284432f865c81fb01c42b983470ada228c31e8f3f0d9103ee0a581450d1e02fc068887105b222c42b9813b028e15d437c87930b760cdc3c287c70aae20ec72188e9140203ec19680fd020e1eac285850704222682083c68f017e03440a2814b10e20b6403885b50a9a180c3f681070f1a1afc0a185eb0bda231c50641078296051434780bf01a221c416c88b100e216d40a385d70baa1bdc5058035034a20c41de8f4d060d03f609d80bf05b216ec07d86f90aae1c2c0a581450d1e034443880710b6a051c03a8035006e1bdc4d085d90d061fb207dc14b028a1a3c05f80d110e20b6403885b5028e100c20389a10fda17542ec878d0dee00d422540bf8d1e01c41a6814b028a04ec0a3833f029227bc487887f01f6041c17d86ff0dda127c09185811e7a11343ad83110a6a1c6c55d85a1017e2ad42f78a81175615fc0f180570c223d8c12e86d6817f04ec347814513de052c43f8149121e0bec37f86ed093e041c07d814700e2048c2c08f3d089a1d6c188871b157614d405f85b50802016407e81e514e6175c3c6850d0a4220e436040fd8df21eac38580fd00e9048e0a4890f05f61bfc24f86ed020e03ec0a5887f028a27bc347813b02ea2aec0f484070e36048c08f830d06121c74540879f0dad05d60a289ef0d1e051c0ba82fb0dfe1bb408380bf01f6052c43f80710b6a04ec0a382df0f2609d441d8a73006a2c4402a85d50f1a143436042df8292243c17d86ff093e1bb405f80fb029621fc0a289ef0d1e01c42da813b028e07940f18a7315020b7c2ec85ed0f1a2acc3ad850d0d82100c29a8b3a85f715cc1a6867b024f01c42c087e6820f02fc07d814b10fe0524487814513de1a3c03885b50276051c19a826b04ee09c436b86ff152e0a8c3ad8535020e18f4321878d156e143424d80890d821c6441c8035006e148453989a1080e176455d41078292243c13b86ff04d61b5c2b98e48817f052448785730c4202fc13582770dae392437f40bf80e20d1c2b68621024e2afc36485a30292243c2b980bf0106022455b847908e6160c71240bf829621fc0838a7303ca03ec0a4890f0d1e04ec05f85590aa6127c41886ff0ec226b419b40bf829621fc0838a730292243c3478573028a051c2ba8645155e02fc285850713422e9455b40bf829621fc0a4890f020e29cc01a81e50c4203ec0a289ef0d1e15cc09d88310d261d743b0801f0e6e293c05f8e37023e1bfc3768336824f052c43f810714e600d40f28149121e05144f7868f0a1a0bec37f849f04ee049c04187ad023e15c2093c2fb0dfe188c55b8625152e05244878277024e052c43f810714e600d40f2862101f61a3c03885b50ae60d341a3856d049e11e40a68365034a2abc474878685f718842b9834d0cf5049e3108573069a2acc35c814b10fe100c0838a73006a079431080fb0292243c0a289ef0d1e15cc1a683470ada1894311849f04ee2a5c55b81270106093c23c814d06ae1f22093c50d0dd61eb40938096820f188407d814b10fe0524487814513de1a3c0388573069a0d1c16f878d0dd6143413a833303ce07a45278abb0cf6176437f8ab30c4a127c2018037152e055c1278083020e025c3ae81210e6e02fa13ac2df0f1a052c43f814513de01c413a8abb0bb22acc201803705f61c2c03a805700b21eea17dc14b10fe01c416f878d04ea2aec2ec8ab3006e171c2e980fb0292243c2b9834d068e15b43af883f0e8a020c0448a9704922adc17d847284eb1bac0a5887f0292243c0a289ef0d1e15cc1a6813b04ea1ae633d86fe85bf03ec0a5887f0292243c03883470ada175c2e585e10d92177455d8ab3006e142c16f875f020e020c35c8087152d1ae61a683471be6)) (q (ReplayFast.packedGroup 6 0x51c039868f00ea034c42e852b00de229413b849f0dda01c42da8145027604940428957018215743f785210c4e1f1c41c810712c6079403c89870baa03446ce80990cfe1eac3ad830d0bda25ba083c125028e16d41a683510bae367424a84f912f101e60a5814710ba15cc2ba81e5007201e41de802106ae0e2c4c240d1824a16d40a385d90baa026435f8d9c818301cc347807501a6051c0a5885d00de229413b86ed00e205142018401130e26242ec89630bd607943ad8311020e048a042c0710d1e01cc06981250296051c42e852b00de229413b849f0dda051409d80d1080610044c389890baa3674060867f0109030606981470296217409d88a50a5604940688403130e17546ce85d90132007c0f385b502461afc08f88350e6e0302092c14709fe13f46ce85d5130d034600f81e700ef03442ae862700ed048e0a5814710ba16d409d85550806261c2ec85d5013236743c9883b0d7d01d60a2814b10d21a3c038814700ea3dc40f281e30dee27442ec89e7080617b4091407580e605140a389390a02052c434806f0d1e229413b86ed00e216d409d80750eb6041c0918403080e10044f389f113d217642ea85ef0dee36744e882e30d7e0c3c55141238d1e01cc0a281470eb6041c29489390a0201bc452849f0dda01c42da85730ace0d3409d83470ada0cfc0a4852110721b546ce86c90b463cfc356861b0c321e040a0825f091e329a083c3470ada19f43648f5e81fb008420280fb8616157203ac073028a051c49c850100de1a3c452849f0dda01c403a8145029621a409d80fb13e217ac7b585ed13d21c344e887cd00b60fba07dc5b5027617ca03ac14500e60b84037c0730d1e15cc1a6814500de034c06a89f30cf601bc347807301aa034c0a2812713e501be039868f0ae60d3403a806f0cf5030e0078a2c80eb05140a3899301ae2522039c073018601d2068c11d024a1c5406040c3828e052c43181e712ba02fe1a6835102e501d60a2814700e625140a488990296218c4c7868f069a0d4403a80c3023a015c02c8977134617d405f832f05ae0b544b5897b01fa1bfc24f80d10182007c27c895c81a3051c03980c3028a25140a5886300ae25dc02c89a30bea263c347875b020e04941818bcb0e8502fe0a281470d1e01cc03a80c3128a052c431805712ee01644d185f50eb61ba40838125023a263c1818149113204ec06880fb0dfe02fc36940fb893e09dc39f40d1820e051c0398145128a052c43180c30d1e049403a898f0606052444c8071069a04ec1a8801f12ba034437f86ed04ee1e843988c9d103203ec2d186d102461d6a083c14700e605144a2868f00ea263c1818149113201c409d83470ada041a061c075028e01cc4c7868f028a25141818149113201c409d83470ada030c083c67d05261b243108581089a1d6c37482270dfe127c13b873110323ba2061c14700e6263c0a488990296218c061801f12ba041c16b82d512d622e44bd41078292051c039889900ea052c43180c3003e257406886ff04ee1bb44c78145128a0c0c038834d02760d44398881901f6168c08381238d1a31e2083c0710b46051c039898f028a2514181814911321a3c1a6813b067e1d6c79f86ad0a6a186c7b1825f130503ee0a4814700e622644ae80d10dfe127c1a3856d0d92188477440d18292051c039889900e215cc71b8f3d0c7a18ec4bd89a5014e207a061c0750186051c039898f028a2514181814b10c601c42b9834d027601dc39a80d101f61bfc33b80bf11463cf44bd8ad305aa0cda07dc147029601cc43180c300ee1cd403a898f028a25141818149113201c41a6813b067e1bb413b871d066e02a416b82d5130625ac4bd825f0b961774105857e81a3051c0a5807310c6030c03b872f193a1cd44c78145128a0c0c0a488990d1e034437f871d015202ac0908983134e1b44331875a81a301d40a38073131e05144a2830300e204ec05f80d1066e0b5c16a896b12f6172c2ee80fd0cae15fa068c14700e6263c3478071028a1bbc3748ad30fda1d6c2d1868d0b9e15fa05fc149028e01cc44c826b04e2260c4bd82a301f901d6061814700e6263c3478145128a0c0c0a588630f1a03442a685090a0a26844d280bf00ea1d6c35380fb020e01dc5e5872e820f05240a388990296218c01080171332287c1b28bf481f701cc0a38145128a052c43180591346015c4bb868f00ea1d6c06880bf0186263c03885b50bde08a442187ec80eb051c0a28073128a052c4318075134603ec02b85f512ed03ee039814700ea268c3c680d1028a15344c782db0dd6030c4a28303029222640a5886302763d8c4c182a30dfe09dc37c83370e161d9c03b812f004202ac4cc8375134d01d60a380730f1a034428289a5028a1a3c28489a10a9a263c16d86eb0186251418181491132052c431813b00b23d8c4c182a30dfe09dc37c870b0f9e01dc03a8021005e266444a838d07d902fe3c68145028e01cc4a2814b10c6263c34780710ace0cfc33e86810d6602fc3ad89a30dca01642d08bab165d03460a38073131e1e3416d86eb018605144a28303029222640a588630d1e04ec06886810eb602fc4d180590a663d8c2dc898305461bfa05fc67d0ace0cfc0a281470d1e1e34039898f0d021d6c37280710ae60d3405f85f1175619ec7b640d1828e01cc4c782db0dd6) (ReplayFast.packedGroup 6 0x275c05588f8826b14f409a44bd8af615e42fb85cf0d4912ee2bd85790ac21b8433686590cc9127e24f89dd015223fa24fc0af015a2282240c431090210d224dc3210271125e0a48147013d12560f780808903143c23c447781d213ca0e2c1c5037a0b3a23ac18f051a3a42228c28d11ad11363b487af0fe2054c1b0859f0c5d112e262829b1c31101e36c8666880b13141c940e1800200543b487af01c23222201c0f300a50fce16088d687df12b404f43ed8a1e145c1d143cd8dfa1f6c401432f865e335a1dec4c507290eee29d85f6866f0fcc1e183a08667028c05c802c86630b041a0412789ca049c73183a4865f15ec6638333066210dc19743358b2e18ba199c333066300544da8330866710fc66a4331810a307213fc12500ee09fc091432f86163342196c4c51c210cae3e183928653099c7724327857e0852188c4770ad211d2185c48d08610c263fa876c860f130c181ca43075a0bfe53287b085f70a7417142e5853628f470a42e3832a38847a042e187f20e8203bc1b300ed0b7e0e985fe85af0f3416842d589e2007a157c21f05470a7c2638e1885332aac23742979a5e364c149c4a706f909de0f881dc84eb0dfc50f426b835207640c4425d896a08a61338422844f162474b4211862a3aca0f4c3871d31079e3078a2480df0bac03741e3801a3d3a0d2c27b1dd5068e001891c82eb143477c41718b123caa0b7c5870f69050e0b8834b02dd05060d88f20825f14dc72241278b5e3822092c6131c99048e3098e60820f0afc07840fd8c3a2a7207dc5b3074501c62c2807081af0bdc7a340d58b0a3bba069c3251dcd03462578e368183129451b40bf8b06380a04cc3191d9d022e2d9818c8113162c1b7408580120e041b0407985f2146436540778b620aba03ac4f70abe13d2039c1eb03b901c60e1816080df1a840c282c8803f05140a380710b6a1a3c039801f01aa035c03b875b011201d42a685510a4e24fc037894b05b61afc41b8557028e052c0a288590bd61a0c4a3406f828a051c34780770eb601cc00f80d701aa01c40448075097e15442a6806f0292221c13b814b10b21bb42da813b00f2168c34685db0afe24f42ee86f700aa00e458483bb1d221f2c5808297010901e61a3856d00f102261a3856d0cfa19c403cc7a90d9101d60a281470d1e01dc3ad806f00e6007c06a814901ae221c24f814b10b21bb403885b5027601e419383011266022c03a894b0d7e20e429084070bda251a03ac07100de1bb43478073003e035406b81450292051c443849f00f20c9c03b875b011602643c482970656052c42c85b5027601d43f78557017e24f406080890ded030601c81a2817f01d42da8145028e02fa045c145028e0d1c2b684ff09fa13ec4a5893d128217242ed86350d9101e60a281470d1e01bc039801f01aa052406b8887093e052c42c86ed00e216d403c880b01161bdc16b81e50132155427f84fd129624f405fc5d50c06251a04cc83b0b6a051409d81470aba1afc03a894a8117051c0a5814510b204ec045855d0806101c49e85d9128d022e0a28147011501e6037868f00e6007c06a81450292051c06b888704ee052c42c86ed00e204ec04286f700f2022e27f84fd1296178449e40798d1e051c0a28073003e035c09d806f0dda03540a588590292221c13b80850dee127c03885b500f2252c044c5d70be6251a042c2d703ca1e4a03cc06f0d1e01cc00f80d5028a05240a380d7110e09dc24f814b10b21bb403885b502760b6c35f8793107207a40f28521128e1bdc20185d9127901de037868f00e6007c06a81450292051c06b888704ee127c0a588590dda01c42da813b0d0a14a41828077129613fc16d86bf107220ec29087930806101c0f2893d128e176437b4077803e0c1403985290d0a01bc34780d5028a05240a380d7110e09dc0a588590dda01c409d807709fa24f42ea85e1128e1bdc0f482d70da501de038868f00e6007c06a80d700ea0c14294868500de05140a48147110e127c376813b17961c3203ac1470296051442c8403080e24f42ea8946803f01bc37680730d1e01c42da814b028a04ec0a388a5093e09dc03a86210b023cf400f80d30a0221a4226875b0a5201dc010840501fa01e4290833103ca20e436086f70bae367203bc073028a051c347807100ea160479e801f01a611343ad8529029621a4280862100de229424f86ed027601dc2018521103a3ba203bc0730d1e007c0698145028e01c403a85811e7a11343ad8529029621a4280862100de229413b849f0dda279c03b80790bb2171437b82e3006a1a4c04389d90fba15fc31b89ea80f305140a58869027627c47b8840701f501de0a289e713ca052c434849f0ae615d400b8a1f00ee0e2c40b83650e2e27ac044845080ef127c774401f828e052c42e868f00e6229403b801f017e255a03bc145028e1a3c03880750b023cf4226875b00e624e4295814b10ba188403788a504ee127c37685b5027601e4042899100ee0cc40f289630bb2175c4c3859b1b3901de0a3813b114a052c42e8145127214ac0428991062201dc201812305ca261a042c1e9080e01da03cc1470d1e01c403a8f3d00e6229427f84fd09f612ec25e84b91b3a261c4c58bff180a19241e387fd12f22fd45ae808b145901d60a380730d1e01d406980791322163c03740798296))) (q (q (ReplayFast.packedGroup 6 0xabc067841b0776260a3aeccfb0b561e6c370c97712f90eee2c283ba855f0abc370871b0b8f15e42bd85c68e431c147098741086e04743ae45c787f21b6472585ff03e2077419d831b062a3a842e384068e3715e41fc86d91e92392c2ff84110ba23b0231cc6d90e0a384c2bd85790e6e081c25a82510c721a8a370c2af0dc2228c6d782e50e0237946fb85810e363782370c41b019e1c844be8581077715e41fc8e671e9214441dd84f108221b842e0494381e625aa157ccfb055d228e263829f1076228c60e42af928626144be82e5055e36ba4c2c72112f9260e663883b1b2125f66f2883b19a925ee14d82050f2237dc31e4273851a09cc6fe4721887e1c823aec7370efa1d741024977887e1bf43ed89628e4316cc390480983a620224b7cd2f0ad2045a38ec7db0f6e1c724b5c2190149210e35787d88e43005410f88430fb61edc390427584ea0df24b1c3f9084612d472c495d80121bf24acc7dd19911cbe14f84c70e5d255e3618ca092ab16c436181b70bd1254e10c8dfc92971abc0c785e88ebf16bc3af46638b5e198a4a2c195128925262d68da4928f130c4a2c3ad19e9250e2d5879a9283003c37e49398c1639ba3e5ce13105208143e5868887770e5c1dd84f0926b16842f449338882004c40bc6fd145a1f6c1d38817084524a60e187a4923b08dc0b2490f83f2020247fc4c31e3d23e620b838a91eb2364536478780261e1a474c44100260e841d283a7096a23a2478c00f00123042474c8251e3d23861d78cb291ab13bc00f48c78b4e2eaa070c44901c1231600487089163047406f4405898a27ec20248a58746007c1e582d09147291438282690e7f113c709873e91430ebc0c98cf4912b0a7452047e38d5e17a2241c7e309050abe21f82ae90d310fc77086d085ab0cfc2b6834705960b52431c4c51ba5217611082a28a13130c1f389fc82a314240a8484784463c3a422c5a91c49210e3b8879702aa11d410240b7823a02dc38248419c561c6a41fc6af0d1120ee263829f0e6f047439b870490732edc6578df91b4920de0078708816f1d0405b4835853e38a2418c1ad12a90e7e2b58563081e13c41cf482f8012173a40fc2cb003d20762d48dd29033363c3058d8c902f12d407d410d821a37aa3e7cee50faa1f3c3ed480d835e1e923f2c0bb00d2214a3eec7dd0fc91a8600786a0901706bc0b248098b6206323f7c4c907251fb63bd879511dd1936328807980f219323f3c5b110351f962d68df88fc337e43eec1af1e05194e1d687a0850b194c32582851c8d1d0e2d787428f9f37dc3cb88f08f9b374c2d88da48f971abc10c86528f8f203467a4303898a0c0a3ddc18f069d1ed6220808512be1eda3d6c28d040d1ea608e877c8f4300243cfc381143d0f761bf843706c10f561ea83dc8f2706540be478d9bae16046ea4789870202ec0b481a08f0f0e0474e478599a6160466a478182d2197a216c437091a10b23bfc1d300bd1d9e1c9875701bd0b6616c809685ff0bfc1b147619cf63c7a04ac0f301291d7e27583a28ebb0864079841d014e02e4059475b8ba217ea323c6470d491d1617c86a48e870fdc26f84d50b351cfe06f80af040d1cde3a980de87ef0e941fb83a28e6b07742fd473186360772397c11d11e51c7638e83628e57024c05684208e43324c38ec8d508451c6e0ca863c8e3311ec134471787721c560ce88fc8e231314702470b8886108a37fc3ad0df3004c2248a2c8da70eb436946398c72101a20ace4b0bb6181c20a46f79b8616046e246ef99aa161c66646ed8ac204e236bc19502f70a6c31e817b1c291b5614e81808da7131473e86d1887e3412360c0f301b51afe0cc817e8d7700340c98dfc8d73064c09446b384461c42350c3b914591a4e17b818a8d1f1a3c007800b19d11a3e647801318ed1a361dc8a1e8d0b07dc3044683945a1bf41d387db14ae0e8a340cd110b02344a33fcda9033a32a233bc17302bd19c600a801319ed199e23780a68cc713ac1d2465f802208740a945ed800e17b232ec19511e9196e470863085f7004410e82fa8caf004410e899c8c930044792464584f219a2321c4b51c3118f614d817e8c770a740bf45c18af23b122dbc38102d216da284c5090b8118de11080928c6b3cd43ed84228c5f004405d8223088605a40498f1b1911189e160818a8c4710fc301c4c5045117d622182288be7131470745f185422a7a2f7c16918ad17b66ff891a8bd7110400a816901760e0404287230059176e2bc86d91d86392a2ebc6090bf5173e4da80848b970e941d084b5074e3a122e4c267083d171e31c86a48b8b15ec7a845bb809a014428f811487bb0f7416845b98a722b022cfc1090141166e16b82d107e20e822b8c46f1249156e2bd85790566085c18d818c85e30a9c178818a8ab30e941d085370a2213c21fbc3f705ad155e026895900a5155617881c88aa70a1433d45518506129c697444d889a00022a7c38102d2366a2a6c0f301b914d63ca8e1489f30bcc17884f9068a0bcc1788081009914ae390876e889b0054226452989863c3a290c6b10d11142e0aa85c30a131fcc3b54403836e100a203c57b080d141e15f818a8a0b0c6c066450185362a7a27fc3ad065913f61ef8dea89f7039427a44f980a6104c02642d787860b5a27bce4f00a113d6176811489831b6435144bf9526) (ReplayFast.packedGroup 6 0x287c380818d1cd6074c02f802100461bea012c009029605140a48a1f00021da47058b1f16c6008c012811d1091199e06784b50ace2b7c56b8adb002a199c39b8ae5051a37f410c899c8ccf37f410c821d0ccd1cce0ab83570aea15b464383de8e0f395c0ab4667892e2b62260c613098117860b48b908bbf15cc0a3856d02921844106861d0ccd173659588fd150910ae121849682af0d1c1a88429039a177c0e3834d02e6058c1ab85730aea0e2c2b683e10b9a17840ab8733074a0d341a38b3f06fa10ac509870704911cce0a28147068e0cfc1cb801f01d62cfc10682c68e0f15cc2b3837d1c6a123a0abc351068e071c0e6835702ae3c4c57b8f370ae6159c0a28147068e15d42b6833f0592229433cc0e909e1055e2b9834d0ada055c3cd84971e6e19e439944e58026003c57a442994020d5c0e18f1713fa0e9c0a28147068e0cfc51b842909ca0e9400f863b166e0b1c1bd8d788c77007c2b98567028a0d1c2ba833f13f513961ab81c31e2e063c1a3833f09ce1394166863b0c3a0d040ae857e8c770d5c78b84e509ce0d341a38351067e1c1c5088a0b1c5618f431d8b8c94172dec2f88be888530e9c50081c306ae3c5c4fe8a37028e05246ca84970142282c0ae84290afd28de1ab8a13142228965dc86fd0f6e3a1c50cc34d068e0d4419f8600942b11045164a138ae6051c2b68149092e0284121846e942300240098ad893fb15cc2b38145068e15d419f839b0b5e27f2500ca01068e0d440e483cf176d28061ab85750ada0e341ef83e1036e17342ef8a00941f0e4c0bf8a0d896a0a3400f4a018afe0e345008567028a051c1a3856d067e282c5068619059211da506c567028a051c2b684ef09da1a7c0744a0b8ae6159c0a283470aea0cfc00f88b3058d28062b98567028a0d1c2ba856d067e186c30e84ed13fb007c4fdc8b3059927de4fa893b15520b424fac46508d60b424f9c2890f3927c676680d10aa61c4a18cc319059927be25680c893db0ebc17f49958c3a0c5c4ca45198d8e1b342688519135927ae255843080ff07e403f464b8492091430785890c951fae1558e50899b1e9c3f584cc93d316140b049e78b1605824f2c1af030d278e0f98aac93c3146c23949df841226b404e80ee8bcb0bcc08c45058b4218142f244b184f212c42828e5290bb1b0c2d18f3d0d4a14ec28784ee8b8b110c42e42f18af20bc42e249dd84ae08b410949d98172275e21b80a293ab027c051851b022d12fe3088214816b187405a8a1d04a21cec10982190125127e24f84be83b7143c29d82d083b3076c0ec49d19b9a36fc1dc8cae90c7218c6ed8d6d0992372a431c863138b131c2618d6a90c7218c6ba49ad8c3a10ca4d5c5a71d7926a62d98188934f08ac12b8990934b04746a447ff85a61ffc1a046938d2603a24d1c9a11b8237142218d0a934326845378d0e934311242208dd6933b0d04728899d09e214447a4499d8682394403a499981d2265618e8216932706b4118818b0af205924c8c61d04251aa635481d0931f0c845d8498d8c2e39ba4c4c2b305821b924c3c611046e084c1138214930b183c21885870945260e3078432929f0ff44a7440d809e10346f5409381760014049497d8246392409244c18b521302250c50f094214dc16844a389460dc24bbc3af072525ae261868692c70b2418b80ea89470dcc251843292ab0274029493386e20dbc2508ea4902f17fc18d825a8f9b0f241b7475d898e1cda39fc11d00bd1c7621f871c8cab086432a472f84861952341c43f0d05102e0848556873f102c1cf47218b022552313c0051d39049e2d78126896316c431343378b560cda1fbcaab052602821f7c10907de1fe2157c2af09c20fda149c4b105251c6e1fc85ab0e330e941d084b5074e09a423d82748cdf1c641be4639821203a22cdc283048d0abe1fb84d70b35081e10386390cde002462a82af183919be31c829b0cde081c0048c1d023a0fe42d58e59096a23cc62e843f1c1a316a31cc639040e1b860048c4e855f04741574639840e002400986390cde1b840d78f03028231546138c59101a1b4c62d46e1840e1a8e004800f181d19be2e382068c73081c004800f0b66171c60787e10b12307462d843f0e5e317438d8c5e8b8f002400a8c42855f0a6c262876706b623ca0ecc1d9059d081e1578206897718342d18b72840f081c2e3829b097636b42e3829b053e0a346d786130c0610fc6d586fd0f861c442d486d91dbe36a225dc2070b8e0a7c25d86fd0c061f0c6f3843f0e22378c78c8dde8977081c2e3829f051a1bf430187db0f8610fc38884bb1bca2eb46f044bb8c2616c425d8e76840f3744667883b0c72374c6d2829b103a081c3eb4639999e1bf43ed883b02ee374c3e686131cee081c14684bb8c26033c20d86d90d5a1a9425a8513084a13bc23d856307fa12ec2ed42078e0a384c10382510e6e12d441d8dd30c261bf440986d90c72101c3518dcf0cde1abc21f862a8d1b1b0c35145c7898a0f34380873f0e0911d61c081691d4d0eee39d8090855f0abc1dd8cd71b5a1bf414d87db12c611043908d1487770eec6c78817126610fc68a8c5d1bc61e944068381036232dc3468dde8777335c40b800112661da468a8c5d122a11d439042af855e1d741dd85c71306162437043bb8eba1c6c1dd48a39b1616046c643bb8eba)) (q (ReplayFast.packedGroup 6 0x15b41a385250d920cfc164801f096a1ad45f88bd516fa2fd4559803b0a422fbc2d2817b1732161424b85e90432063c4bd417b832605ea35acb63068e0cfc164801f096a003c35a8b8917ba0a6c39b8b2e8d6b003c5b18353068e0cfc164801f096a1ad45f087e316f11ad60078b63003e12d45598b770e6e2ccc187c00f16c6007c25a8ab706b600ec39b86eb0d6a0644345883716c604ec3bd8795030225c418782530f15230e1a3833f0592007c25a8b6317c62fa45e98a6f16f6230c150800f13931cdc592490d886e0bfa485c29d120f11241108a948a4b0d4c1a3833f059205140a380e90a49236e007800d00162e643d28b488a4b0d1c19f82c90296051c29288c311b6013c58048db9566236c57c8a7316f9236e0a5814711b6239e0278b0491b7052c0a388db009e2c5246dc14b028e0d6c0c7805515fd23264628ad486b72d8c00f84b502921d2c473877b0eaa037c05480af0e12241c486835b084e242a461cbe314e62c0a292c347067e0b2400f84b50a4a2f8c5f48bd316f6003c150870911861dec5a2874b0856064c5cb4525803e12d45b1852517aa2f845bc800f0fc70a7c39b8b228a4b27ec00f84b515661f8c5be8b8d001e149435786890e1220aa292c02f0c1e0d1c1a888c9038e07342c48524919327245c385810b4a17a23f1cab313f6007c25a8a7111922fd455a803b11b61a242d287e2807720ac41687550e1e03740bf803b0e112ad6017834706a2063c0e3874b08561dec5a487551c3d23264fd8ab314e200bc1a38351156a16944648f37038d2326559801f096a052c0a385e90d5e2adc55c819311912ae679b8ba2956f1a2441b882a956b007c25a800f005e0d1c1a881cd139214040c98ba111861e945aa4a71805e0d1c1a885810b12073446d89c91742064c007850093930ee40cc8a7091b72d8c0a2814917de066447389c90152236a559c29b053a2e32557c4f1003e03ec1664aad832605f2539ca731e012a861f38964923b162448e4a9d8c222b0a4d5c14b028e15d42b68e3907c226aa54bc14702923b72549c3af145929060a28147148203aa540c00d1bf925a601c896894fb12d44394a7380463c0a214c14b028e38e4214450b8d62142a537c145028e03a2273c4e710e529b61bf874684bb0974075486b8296051c1a383510b061f7c0e8484996fa2c9c39b8b6a803b052c0a2814910d600744244a6b836227a2503c61b0582085a07cc2c105a503de07c80f70f5525ce452802a90f72e7c6ca8b508b9b052c0a281470b9a21ec5038a6b006a25ca503c05700b6281a532c4b507260e541f385cc949f00540a94a4189ce13ac1a94a3d8016230e70f844f0e0110a678184291e0121e62848f0290ef142402a4873828a051c07547ad828e052422f80a08dff0f1c44846cb869a0d1c24b83e30b16091a16ace15000e28f20b5c2d51a3233ec0b5464384d21c2425a87950f5a007a2b8c5a3175511de07480eb051a190a1f1c5730ada15c21a9cf0b05ab159c16a432b8a1205845008a1108ee1f5c0a285670ada051c4fd80eb09da03a414685750a12052c0268f3b096a0d1c3658a011b2a15cc0b2823704120d4c213837310e60cac2848bd717f62ffc5848beb03321ac41dc8a7c86570d341a38351067e0cac57a8b110dfe230a195c3b307c60caa439cbf916aa301c5878bef10bf0ebc37c43e39e72217a1a9c4810cd203441b7416d8ada15d41f1850902960ecc1c887c310be066443b835302d9217e5a0800b0df9216e5fd8b4d0df22faa2e6c14b028a173442f885b007e219c02e887290b7052c0a2814710b6017442c485f828a051c01c8059006e24c22e6c85f006e173242fc14b028e21e401f885e9403185c5004a378ace05140a3856d12e911de3eb84769427184c46a4a018c2a184c5004a0b97ca2d341108bfa92eb13b4075493f95d202ec5a648a58e3e04f22e6c145028e25d402b893e8a131734452834706a2282c0e6850913f63c5c2c58e5c914b14244fd816b0c3216a44524a0b8a1227ec2e68a0b02d6283e30c88d494171734284899d13f7159c1a3856d067e27ea284ca0b0b9a063c2b98567029605140a383470aea0d4419f8073176e2e9c28481cd009e283c4594509867e36541a38351069a18042b385850b42284472e8e350c3a18443728bcf17722f0c3cc84430a1128462d08b3e941f03a41d384b5051a33d2505c9fd067e01cc2e6857506a228042d48bc90fae1b642c28ed29403159c1a3856d067e0b24276801e82d7159c1a3856d067e05aa4fec145028e0d1c19f8b371d0527ee16684f3003d267630d88d58b462cfa452c5cd068e0d4459f857f039a162c78b44778ace05140a383470ada0cfc1648477003d1cce2b38145028e0d1c2b6833f0c3a186c276801f01d60b3238ccdff12291c1e5978449162d17362e68351068e3c040e345cd80460d441a381c9038e0f6c573802306a20d1c0e481c707b62e6400385cc8ccf159c0a281470ada03ac07482c509d91736011818f074e0d1c1a881c9038e0f6c5f58bd50dfa1c243e1877b141d05ae16388d482af0d341a38351067e1732012c0f50ef9008e3998707072e055c2d983570aea15b4768818f074e008c0128adf15ba0054469871b15d5009600485b316ee234c38c8bb880470d441a6816b096a199c004802516362d7c39b811d051a) (q (ReplayFast.packedGroup 6 0x2fe40d88b9d1bfa086410f80a717ca0cc4237403f952e28b201cc14b028a051c01c893d006a21b201cc14b028a051c01f803910b100865b180211652047404680bd0f4a0c345fc819d17390236017842b031e18345b180cf028e0d1c1a8814903a22e746fe8219014e11845fb885d040e0b045f24021805e0ebc010818f011a347c5b180cf0ace15b4277801f051a0b040908207098a2722090c15715d500861d7860d12821edc3e18147029202f43d28a2d143e10dc053821900422e843888a35173d00865b1814b028a05246fe819d165a047457688a9004221b208fc0b712821f0c01d8145028e14240c880bd023e1e940908bd717b62e4c1d7819d138e0e4a090c7a512821f0c0a2814702420ebc4bb84b5098a271c3fe8193173d04860a3814917f22e743508ef50d75047e2848147023e04845a68bf901ea0ee40cc8966824325043e180cf028a051c1a3833f075e25dc25a89c7003e064c0cc82c7123a2e8208fc50916c6000439289410f86051409d814702922b3c5eb8b4117b60ebc07a86a112ce24f40218893088a111c1c881e5033e048408f84010691064628480b70ae615b40c88479032e15cc2b684790296051c5a68bfb10b603d4224896910c1065e4a087c3019e0d1c19f83af12ee12d4262801f058e26b45a886f91801064649280b712821edc01d85730ada10dc23786a10c32064464983af17ae2fec0c982e512222f920c8ca2d075e2e7446a8bf8817b16044ab40b79e022bfa01dc03b0cf2064405b8837017a29cc0cb442996521324599419796c62c5458484c9032e1f8a05ec0b7032200ec21480bd032f004c00a878a817b10a401d80bd032202dc41b80cf16c6065c07d84b50cf21f8e39b8af2885329cc0c84197832e052c0a38347067e2c0416687e300aa10a41a0818f12a62e4a41bc0b7017a00ec41b8e891e022c0241bc0b706b6064241ac14b028e21dc580435b94e62be205bc17b06b600ec33c81910ace15b4279800f16c620d41d78b8116520474433877d0c3a10d407a803f08f62d3405b8d9504a22e741098219150120d6007834d068e0d4419f8835106e2e045c68a831103130c7084837906e219e5b1886717ee1ccc602486796c61cdc3ae84c517fd20de594832d165520d62b3856d09e626b421b80c28f071324708473389921cda1adc03b017a05ec51b8e8917ae06441d7800f06b612d405e817b00763a245eb81910a670ebc1c989410f850d6e51889ac832f159c1a3856d067e2aba0c8c0bd0cf200ec5ea8e891e022c14096819101f612d4744812d109106465be8bf517d6132442440bd817a0d6c05e819102ee065c5008bf2832f00ec05e812d0cf2065a186c14b028a051c4e68931006e219a0cbca9f032606645cc8a1117dd017602e8e2c832302f401d8679164e04b471681d307f21e0a096c00b001a2d246ca8b98817b19e401d873302f620d4594817713f6142400783af153e02f45508836817b0ebc067800f1c5a2b2c5b1814b028a04ec0a481930322065c58d8d95162e04b401a8851017a21b2096cb63028a04ec0a38149127a224c05ec30d0a6604b405e89be906f052c0a3888114f600d44cf483582f605dc2848733001e19e441a81d30b9a0f9c5db83af12c91e0e3c185cc906b003c716473380761ccc3f1c14b028e004c00a804f0f172bd46ca8afa8e671bf40bd87328f07063c54f47338f6e1f0c0bb803b0296051c0a4850913f601545848a7d07260eb458785a10e6615fc788858106c22c4421b84490dd7028457a46b5823a2a2a33cc28d003e05140a380e90ace15b4279817b8b560b82031c01f0ace05140a3856d0cf100ee0a2814700c63c24031817b0076139c5db403b8076018c33383f91e9114d60a381490dfa1c243ed879508463bd410245258026125e1338f1e861f2f9c2d98f05001e1c243ca820518060864187849716a10c3e110821d180238345cf417b97660c3c0bd800914e62b520bdc063061e0e345d9817b075a00ec780834d068e15b41a8833f16062c3c58988c70d922c444d587090a6a31fa187c0631766003c1d7817b94fa3842031c03b16c6159c1a3856d067e0b2c00f84b509e63d2404583e703a6018c5f18b7d17ea0a7c7148b2680c70cfc1a382cb0076159c2b6801f09e6022c0e98f4907ce2d8c0318b7b02f6003c0328b2482f7052c0a3804f160502361a383510f05018e19f8347059600ec2b3856d003e13cc7a48063011a3c0458a408d8116074c7a483e7003e12d47808b6315f220d45794063801e0cfc1a382cb0ace15b400f84f30116074c1f3808d16321c04735806300d22b72046c00f16c6074c1f38065163d00ee2b9834d028e0d1c2b68351067e0b242928353118600ec12484791e1605ec35a808d17c22de45a18bdd053e1baa046c14702922acc1878b8916b203d44c5888f011a25e2187cab3061e241c59a430f828e0c3c5ae86eb81ea11244c546b5828e2fc45ea8b7d1692088455980f512f105ee0bd835b9e022c120bdcf0b0a4a15cc2b6803b08f20d1c1a6824911860d4c19f82c906b63c040bd8b1086b7052c0a38b3515ea2d745a08055053a063c1ad417b962a242c580403b868e0cfc1648145028e03a44618525068e0cfc164803b1e022c445828b1516022be414e801f096a23243ca882b1c2a148457d8b0f0b0a294a01dc9fb1186) (ReplayFast.packedGroup 6 0x1f7c71c8878802f008c00b8aff003a002c0018ad8803b00845b185730ace0d340a58145028e0cfc0a487ad1b2a007412f848f004900766ca80210f5a162c00e816a804b009401b80ab111a00c4427401d8292051c04f80a1086e08646ca80210f5a000c0a2887301d212d4146801c806f052c0a38981006221f2012cb63029605140a38149015e349401881ce803b2bac70c8ae4802f008c0128017003a002c56a401d802e00843a384370b1605140a3814915b21eb46ca8aeb15ca2bc40b5809f043211da00dc5ab1c69005e0a28149003a005c00d88a6804b0084011858b029a009401b836500762bd43c587ad162605ac3eb835306ee3d24333403d8f8a1e9a01bc0370077001456a4037828e052437540258042002c001802506ca051c0a480a115b100960a58145028e009442c8033127900960a58145007a00c44364023804600340038ad480470d341a38351067e31fc0018ade804300845d980231e0615b42ba802107ca00940a28147007600dc273822500c602342b9814900be177c2bf858108de028202fcbb309ca0094010803b09ce0e9c5124037806e0084012808d016e0e5c25a8bb3074e051c0a480fb00be2c0c00788e91d0a3b745a2405f804a00ec046856d0aea00841f284e71766008c08f83e300be236c5d58b12823f023405b84b50ada15d401083e517660e9c272852516b62eac7868e8481f705140a38025007603a41468a4109ce033c1878bb2816f21cc01d408d804a00842ba856d0b5e16942d9839b0c760f9202fc145028e00ec074828d01d612d429a403b80be0094010803b079e2ecc1d387a115aa2b5c007811f1d162ecc01083a70f42009401d83cf028e052456a800f0119023e2c08a9c80bf2b745d98021007f0e9c3d0403b80422ecc01185750ada3c0c1f240398176287439d808e806f29cc5d9402580422ecc2b6857514e60f82010c14b028e00844738b63004200ec01b875f16fa2c9c08e8039068e0d4419f802f007e12d400f80fb051a071c1638d95025a00945a4403f8042017c5f1803f00062b9a01fc021164e00ec01b875f16fa2d8c424829b17aa3d241f3803e80bf0084593803b006e1d7c5be8039031e04b408f884901ea0a345a48d951ca2254c5cc4039804200ec01b875f16fa2d8c01c811d164d00de0108b270042017c5be803700762d8c08e80390a120b0400f8b630042017c5be811d007214240c780370076159c2b684ef066208647808b05025a000408f876901ea2d246ca8155173100e6010814b028e015401c8b0480bf00ec01b8145028e089201bc03b016e14240ab8021016e2c9c0c78f01160a00dc47e8ae6806f2d8c010803b016e14245938b7d023a16c45f58f01160a159c0a581450ada0ecc5f781b11732003409e8e27023e00dc02f806103a60f9c1c7887109de17ec30c85d31ced047e5b187050ea6048205bc0211e022c145f1814b028a051c1a3833f0072047c5ea813b016e2df4163829b10ea273a05bc02117d63c04582813b0072047c5ea8be300762d8c0b68bf111b602f45f783b3016e02a4055864313fa2fb20b6c02117c600ec2b981470ada0524310816d013e2d2423c822111e905b6310834d068e086412483e309d2007c14682648277008401c811f17aa00ec1a68347032606645cc8bef0b0a02f40b28249141e0f8a08fc02100762d8c1a78b27023a2df2032c3b311f90086010800f00123c0456a4021804200ec2d782e0807f1cdc032828d10110086010803f06b600ec0ab811f007e0d340a58145028e0d1c1a8833f0a12015457a813b150a3bf412e413b828e00ec0a28b36823f00fc01d81570a1220d40a5814700aa00ec1a68145068e0d4419f8b3701d20f8c14687a5017a31fc58780a7832a2a7a01fc03b028a051c09d811f00422e041d7803f014d04ee053803f0a12029c010803b028a051c1d783b917022fe405e8b3707c5029e010803b0cfa2d8c2b9813b0ada029c1d783b9076a0edc5688b81169a2fe40ab8509007202f437e847917f61f6c553844917ee108478f853108fa13320abc145028e047e59b8666807300e418640b7828e052405b8892814f008401d80a702ae2cd408f8b4d0a122d0437e87c30321055e01d8021014e1be437e87c302ae14240b680bd17ba064442d416d8a121c046fb80010e4a05b45eb8bf9033205f45258057061905b628486fd0f8605b45ed819187220e4c1f384b50b9a007c0e9828d1c5905b6284802f06a20cfc0b683e703ba17320abcb630076008437e87c30fb61be42b9834d028a0d1c2b68351067e052408f8b890c1a055c5c58191150611c42208421124202ac5044191885a28b20abc9af1701047e0a281471e29029e0a2814716322c5c78a8b290a12029c59140b78296052446f803510a1029e37e86f90f862cbc1c980bd096a2cb400f8199051a2a7a010c03b016e1c04227811f0042055c1d780a703222c5c37c87e7165d06461d78b6312821edc3e18145028e047401c893d061a03d40d88b550e222d4430c8a3482af2d8c5a68b2901ea048608e80d9141a1ad2053c0010e4a25043db80a716362c5c5948dfb192603d45968707008e063c05e40a796c605140a3811d007224f447e8e8a804302dc01083af007d023651880a0804300ec05b811f00422d8c2b981470ada05245fd8b29023a00e4186803f0772)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x103c043401f8826007a054c3d50152233405788c0815302a40558a3e87ab270c44d80ad136d0ede2048564876b0ba418a8062874b185c5c243a39c26386c4148205084618a4344439782a60d8410c89d68723114c04340b5874202d41d1412d8b560f2409641e988ba07a21c7c009001e30320c0c68b03021b3c0e9879886b7314462d821f18850d560b48d8286a70fd40434351898a0a6c3b341038f46040a1a6c19319650d261a2834b04910d1e1418926867f117c12e432b89d209b44ef8832861f002c07a86b4861b064c0aa42e58a7a150c6bc42e1857e085a16bc2ad0d250b461678c451896088461242cf859e318c1118c28859f087c10e8c2e858f184c2d486b6855f10c42dc843484ff1c0c0bf425f86860a044ea425d84ba10c200bc017130d097600b84a283b3005c0ec425b802e24ca113c01713e9084600b89f683d3005c4c241e5802e12c20edc01703b5075e00b84a083a3005c15741cf802e0f520e3c0170e85049e00b8126838b005c16b41b9802e09fa0cfc0170389065e00b84628323005c746416d802e06e20abc0171dc5050600b81408297005c1134149802e3a3a0a3c0171d69051600b82108277005c0f4412d802e3afa066c0170199048600b89d2823f005c3ac40fb802e136a05bc0170aed02d600b8354810f005c1684063802e0b3a02fc43f05fd015621f8e7e806f005c01a83a1074a0d94250837c806b0efc1d04021878e160c562837706dd007e02488b6803b06ec0fd89e68037161c3cd4017802e12d407d4017803e11ec5b18037015602b403180210296005c1a68145028e0d4419f801b0a1207740b989e7009a017c43289b3125e26c437e80350f862bcc02d80548037006c1a68145028e0cfc744825b126e006c00e8e8900422d8c1a68145068e052433381e7167a0924043849e806f00dc031850906a20cfc0ee81490042052c1a6814706a205cc02689e700be222442588bb117a1bec01a8ef280c700dc010857506a20cfc1fc85ab158a07742eb4037816a16cc00d8021028e052c3ef8e8908f60d340a2857506a20cfc07580e904b605cc01b805f0b1629ac0b08609113e0d3419f825b00420d440b9803700be162c03183770bf502d600d8e89004211ec1a68347067e0074333825b03ce0924010834d06a205cc01b871300bd01561ca8b08803f006c00f84e7002e09a45dc401f8036007c0ab8054803f015400f80b5002e047c284814b028e052404f80a1009a086421b80b717b22c2c09086bb10f504860108149028e0284236809f069a0d1c36582470656300a08fc26916a102d600d80210f5a2a3c2468b5a803f015400d8017003e09a45958b31004b1234547401f8036005c00f826917b22f7c2748024803f142405a828d1e06007a05ac0170dfa1f0c041801b0296051408f84e9016a01741ca8e2d00b621c205acb63127e02d208fc01716c604f4502811f017602cc02e826917ed017637e87c300ba0e5200fc0170dfa1f0c284801b06a20cfc00f84e902422fdc0968b0a8243005c134411f802e09a457540558042047c3d6805500362cf4537828d1d12005c384879502422f941028bfd141612340f3412182421ef41ca83e715c22d8c05d8bc9163e12344574055823e015401087ad143101562848021023e1eb45b18055165224fc5eb80b502763c0c584413b829200840a58ae916c61eb449f801700d22154426813d091a04bc0c9871f173a29b401440b5803615cc2b3814b028a051c2ba81491166226442b88e5006a2c2202acb630042006c08f80170ae6159c0a283470aea0cfc37e87090f861dbc02a801f11660b244d6861d086e117405a8aef15c62b5435c839307662b7c5088aec80ab2d8c00b86fd0f86142409d80bb023e142400b814b0dfa1f0c0a38351067e0e4c1ca83a707ce01540ee816d0296051c0a4889710aa238c457803515e505b62b3857506a20cfc24686e50f3205ae30485fc8277052c0a38351067e2b5c1c983a700aa2b54096c1dd14c9048600b8700823f159c2b684ed01f721cc00d40b7802e1722046cd25130100ee10c8c8a8037006c5e44037806e00ea031c36f072e0df201bc03716c5017e2f08ae080772d8c0a281490de100de01b80af015a1bea01bcb63028a052446680a91385006e00d80370ae6008424681e712f900de00d80210aea00dc3eb86d90b060fe42e040378036159c2b684ef004b00841a3856d0fae13042c385830d99008e19689bd0c05006e0128023068e0cfc00d801f131a0b3200dc023004a159c2b6801b09e500960118021069a052c0a383470b0e162c01287df10d600ec3d68037049e12d41a0828d0042162c1a68587068e093c2c18351067e2bfc5bb8bbd17222f0c300819d044623643a6403b804a159c1a3856d067e018c2788e57059900962b3856d09e6009401bc023091a35e2012c5670ada13cc00f828d13f600842c180170e121bf441587c3004a2e045c68b8303ae00c62618392804b00842c18587002e219c5998b2d165e10a42904023869a0cfc12d8021004615cc2c3867b068e101c40f8023004215cc1a685870cf615ec19f825b0cd2159c2b68407091a13c2011c567068e15b419f816b0c2a009473a8d19004500960b586150afe16ac3eb89fa804713cc40f4017802e2e440038ae0803b00843d68666802f005c01081470296) (ReplayFast.packedGroup 6 0x315a426c269002a00243748c4d188208d41038c64909321246284825887e20945ab484787f2198c28f8e65024e0f2419b83a70b560df41bf8ec50a121b7434e869704c6085c423484b802a002462448479b8e211c50f8009109330d462b82071875211e5268c648a3f0fe41ce82970cc600dc73284d5088d0a5e1418296873b0fe41ce8343006e0a5c051403787f22aac2d58036873b0fe42d5839d155600de0938e65006e0e841f684df08de17e424784bb0a110e761fc86630b56028c0528293038e045c7a5851f0739210e1fc853b1cb11aa618d8313067a0ce43548186906f08e425f426582c2058c0c7821904c90b4e2bc861b056e0b4c1a0831f085a2a1a41acdc909863702254c3ed0952021a404c57b1d8e262410b42e785ce057a3f5ccb30af615e459f8c9919661fac4044823886e02123f5c7eb1966160c65647eb996e1fac6558823002a32c42468e73181e10dc2e74823887e20bc607481f8af61ff610a82170ffe09e419c824e813b027475741ab8356018a3f5ccb30b061ff43f5801519591ff63fe8cb31013160465a47fd8fd61ff40b48c0e8ffb1fac3fdc21f1c011fae659857b0af22cfc64c47e38c3616a435545198a320bd43f5428b84720a2a3ecc2331ea5054e2bd87091c5a1dbc14687fb02a51f162bc821d1e4637f2214c57b0af2156c21447758e021bf43de87b71469082617482090ee9129e25380ae850306cc74d427b84f60a044c8407d882601f23d6c57b04fa0a0c109446188be11842c645db8b0e176c2b7897c8f4f0ecc0cc88fc8f47001462140b3823a02ec0598a1c8c6b001437e86348f33088c359478b898a110c34686430b7a10123b2c3d906d91d6664081ee8e570a6c45846b399021aca379c6fd0e0a080c3ed873b0e550d1e50e873b0125032e2c580cb068e08ec6c98370888b111405246f1899e021a0f7c21f0d65076e25481da83d707ac0f785ba8d7b08540a48e328d6705a4003815286430cf419045f987f217e2173c27b04c506e613581b883c30784645410385ce040a346c4430de10a2e236828a8acb0ad44cc42db8d1a0b6a1c7c015071d0ede28883b68297090c0a54361802a0d822a0c5a9129d12de153899285b714442b240ab895202aa135c5ad04d509be00586b283c3162c37386f3126905f600a83ad032a0bfc52184b70f621edc6fb87f30ee205fc0be85c31c16055418081e105b61af41378aa28a7f386c50e450d876622020bac53f0a8217fa08ac3450229040e0ba850d020503ee07d8a228e1b0274074448389061c323a6c4e3010d1d0e613816919ed02be2888537010d02b66628ccb1986081c666408d811a223405780ad110d11de6188d2708ee340a3a0c48d06f91cc622f861d04b91c1e21984dd010d03e607c81e5066110a615f8b070852062a222c44508611c0e2748aa710660b0c2d48a7e8df7190c4a586f1920604a20a2c58511ae05145a546eb875a0152374c00918691b2e1d7805e8ce319c45138d848117185c15f808a87f7158c2d583fa80ff007c03f841706dd00e600280388d77138479346b9821201321cbc00902b61da43d7802d01720e5a35bc6c30ec91a8639287af008e0d8c0798f308d2706741d981a28d1b15842b48b0c8a5f14bc152467b8a7a03a2152c6e905490fee1fd8ec48cf30c7403146699b1a05a462d4407880e1f5a333cab1046a052431940c182462eb45c280c10249196630685a30d190fc622e8982806b0fc401a465184861e9439789f30ca103062bd8579018227ac32c465b84661faa21ac109013d10ce21a84330c9f122c22c80868c8f0da41be46438886088c3ec4641875a2e6c1c9463b8b1608d40a482128c53110c4234601809e3d5402845f98b560df405583a089831abc70d8e130b52184c36c84c10d4a12d414688230845179e2bd857910660b0c10c865a81671d0405945e18af610c22efc40d07410d4e1fe83528bbb11ac05145d784723bda0f8c5a91c9617fc0f887308ba708d44a845cd8a6e13ca1dac313063a03a2190c3b5064203a22e4c7910409099614e82648b8306bc2d885c1031116e62d085b88b830d3c03b85bb03de155c040856b022916e62c283cf03863b6445a85e68aef004c0048c268aeb0eb426180548ae715b4009800f0012302a2b6c56d1856000c641456d8016001460945678c2a123424041ab8b4e06aa2b2c5390812021a0a4c31302ca058c13d81488a8712ac09145358b0a05942f48219108514c619c834503b9022e10a808b042d14962c5816502c208640b380930c4e10dc53644878c2a10cc21884cf090e021a145c6110b0e19440b780a30516364a066c1ed03ba0cec0b9408b84f2022c7488ecb0199142636c85a91c963b143038a7489df0a1c0b944e79d5a076475c44e5878e354226dc0eb07aa03ba266c109102a0f5407544b18bf60c8c2fb44a3886212d448644a18bba1a9223cc3450696091a23bc38102d2193a238c4eb1d6d0c2e22f830a88c7117c553444782260282222c55101411036084840c885b15ec2bc82090c8d101e3198641080d10ae00187048853085479480cc864f186c13681e5064d10060f78eda83f707ec13d806285f31b642d485f885df1b1c17c82ee86470c8c37243e3843a08846b141cb9eae1bd40e542cb849a0b2c18a8b4a87c3183c230843087ab0c5c09c40ab8a2e)) (q (ReplayFast.packedGroup 6 0xa4c697808706760d2c2088734826b029414b80a082271a8c38d802081eb008420d803707f216ac1be839f1cb20e8428880af09e102de1278212811b085c1748212807f00dc1fc85ab0156104413740218042023462b80210b560fe401f83a0815f158429b838b06f902ae01b83f90b5617ec2fb8843064502361ab803707f216ac46983cb016e395425a84d9099e04d41d080ab0ade121414980af090e39cc21884af04c215ec1378ac7088e044c2b9808d0c1e0b442588ac71ce616ac30285d90baa0c3c1aa83390676192c0b9849f02ca02a43a182cf01ea32621aac6e503ba17fa187c1411d22050c125828d0152127c39b8743059e28f463842d19ce609841aa85ff0bee18142ec85d5061e07740a08143049602a4168849e861f39cc19c833b061d0d5673983230dca17ec19c833b067a17642ea830f8c9605cc24f816501520b46168874307c60d5205bc3cb07f216ac4698357006e39641d084d9099e0e9c055856f052602bc243837f061e02dc762430f874e0d5c2d583230dca17ec19e8609016f2b1c223868f06be1ebc1ab868f000102ae1fc8e5909b216ac1d0803706ce02dc2088741096100861fc85ab004202ac1878d4287970fe45558e5909b2109c2fc436789b21bc2057c3f90b560df42428e59015e0e82055cd47004302ac010817b078e3702093c3cb024d00861b380210b560fe44698ac7006e39641d084d9099e04d41e08487010e1214149837d1ce610c422384af04c215ec307841f0bfe17dc30285d90baa0fec0ee81410286092c1f643fb9ce60ce419d83fa883f39cc13083230dca17ec19c833b067a17642ea83fb8c9605cc0b283ed893e02a41678d8486cf0fe42d58aab1cb20e841f684d9024f0f0404340ab8156049a187c0351cb20e8426c84cf0276021c242837c81570fe42d583a1006e0fe42d5830f06fa103c72c84d90156121c137c26f1d890c3e01b83f90b56123424584851cb202bc20884b0824f0fe472c817b006e0fe42d58511024e13846e080350276021c762837d091209be19186e50bf60cf453a412782f6144406dc03709e2026629d83fa80fb05a413f403787f216ac33180db024e39941d084b5013200dc137836700fa2b1c1e38cbb1a4635dc1878cda86cf13946ac426f806e02641fc85ab07420e9c09380db04de356467584bb0df2356a137c03701320fe473284b5024e036c331826f184230fc6368c2d061e2b1c60a426f81b615dc1fc85ab07420e9c3cf407d8a1237d201bc477006e036c1fc85ab07420e9c29f4059915a248c02c8852806f11dc13783f90cc6036c09380991cca135426f85ab0742123c0438293096a00dc1b38ac709760f1c03e841f183e337463a842b094b386c385441f883e30f44ed87e5192d107e18787eb0fae32f21b3c09907f216ac1d085091be20fe42d583a11cca135426f8127091e021c284847704de12d401b80db15520d9c1be847b083d11de1fc8e6509aa137c09385ab0742123c0438037094a147c0108aa906ce11dc1be451f894a036c68544a581b615dc04c83f90b560e8437e84a50a1234c2252c0db0aee0fe42d583a1074e12ec50f871d070230ba137c3f901b602642d583a104de33b456384bb078e15cc677868319d109be1fc86630132399425a85ab074209bc69c8c33078e1ed4252426f87f2036c09380991cca135426f85ab0742123c04383a7096a00dc29f84a5004227e46528aa90b1632446af8d3d088609ba252cd530a3e12ec3ed870b1aa902661fc8e6509be16ac1d083a701b616d404c8509094a11ec1be837f027614c4634858d8aee287a298c005143e371a252c3f90b560e8473281270b6a142404c84b50cc6036c298841f094a30e220fc3a70cc6107c6208c23061e305c1e48c690a7f15dc50a441f8a7e107c220844319be27e4671453f8166163420fc53f083d163622084431af627e46bf453198de35f467080b31ab9147e4af8c36894b14fc21240998b6a0fe473284df0b560e8406d809908ee0df409d8d0a88ef0fe473284df024e16ac1d0848f01b611ec2d584b51d8a1a5c2bf84771a1632942c58cf7001a31f223bc2691a1d02662da83f91cca135426f81270b560e842478087074e12d401b80db0aee026428f837d08f6122425285310c1a11dc2bf45319a5a20946994477829a15dc1ab8ec50b1a1a44265821908ed147e0a6857706ae0e9c1bf84af06be3b143a187b70d2e1a443b8857f149e27fc2c6409986ae0fe473284d50b560e842da812709be123c1f2808701b6198c04c8379095e048c28f8401116a17ea28fcec50dba147c2fd8d030b8201cc29885ba81330d5c1fc8e6509aa16ac1d085b5024e137c24783e501b6198c1be8099116a147e53a8685068a16ea04cc3f91cca135426f81270b560e8424780870912036c33185fb0bee1b7404c8d031dae14c40f581dc891f15bc208840f1c96123c1be42cf82d20b3a06dc3f90b56036c1d0439d84d2071e0e3800d0006311a0e3cc9f000e304a06dc3f90a3e2b1c1fc8663073a0a5c28f803701421fdc2d580db06760d2c0e381dd108f29d42fd41c787f2399419b85ab1d221a7476240db908e147c0e3848908f60fe4331839d052e00dc05080f31cca12d409383c9109a37bc6ab8d69084a1f5422780db023a337a426c127096a21344278ce11afa1ad46ae484f8012) (ReplayFast.packedGroup 6 0x2ec111824b117d12963098d1d094735bc2f68c3a807f35846b9803f1ad112560918430807f184c6b5803f1ade1234060448f87b61b9a244c1e9091a11cc243c1e9091a185472f843108a62b0423bc53b061d11ce30b839f1ce51176006850c88671104183442b887e099e133810085e309ac178855b00c502be24686151cbe0abc21880af1581048e31f812283cb184c0f28a06807f005401f43fb87f6281a213c61d04c2117c7208ded1ce6122c27943f18b062b0a0f3c5831709049e22e81e707e2049c2e6441f8c2216721fdc61b03cb0b040f2821487f30ebc06143ed8b4239b207fc21901fd0f9614e82d480b3016453581b107150f8e30b863b0ba50f2e1a18b4e878f14ec34d8ac0878b08d41a0c99102920d021e0c5890fc10e862c185da807f0eb401f439f8db2048c255830e873b186421843918f961c121bac21d1a290d9e17482c886bf064c0068a9e86bb20d46df403f8c2a00fa191ce7b020107860d881e0861f1994724866c859f185433281db1c7d00d61c3825b00690a5e18d85fc850b0a7c1024261850a098422f848b06da0dcc1c383750af610cc043851502690a1622f85e106e502be2b180ae84eb157c2b0847281f7116432780fb0e0e0abc1be426188a60e241b6425b8af20dba122c58b1945082e0eb842f086213742bd80991552021a04ac09501dd075e2888517085d05ee6bc8e7309ba0e4209dc4130929049e2c3860f050a144c1f8411387a6022207ac4590ec9036e22c893a816b15ac2b78473013102ae16987ff01430fd42d4869d058217dc2ff860703b901f60ca807c81330e1c1b8408b8a9a029202cc1b1191500fe24684a31cbd00de30a833e804300dc04583f9004201640a08ac7071e1c6a01bc02107f2022c7338f490a2201642d58099007e028401b80b5015613ec06b8e90816b106c4d085ca81573d241d385ab1c1a23a46608d11184e33dc38a85b718fa063c1358556806f02ac1fc8037026902ae01080a107f201642d584370b9500de050803707f2022c7338f490a22008420d809909e212d402c83570212365c33740a180b20fe40458e67013200dc7a485110042106c278803f06ae16ac00780090aee171c7068299026a0424607408b80b20284010841b006e0fe42d5808b1cb20e8425a83a7015602d44748ce71d0a10dc09a81090ab209d205ac02101560fe42d5808b07420e9c72c84b500b202846648e8511d210dc683813501e6042435a8d648157016405086e08117016405088f1011600841fc8e59096a0dfc337408b87f216ac1d083a7143e0166010841b006e0fe42d5805906be395202cc02107f216ac72c83a1096a138426b832300b2022c1f2840f06fa11ec2128e1b195a1c140018c52811716ac05083f91cb2138426b83a10646368c1fc85ab0742396427084d7064605040458c531b0a36c46e38bad0d66087c6e240a981ea314a045c3f90b560e840458f2d0bb202aa02cc5ab07f2396427084d707420c8c6a183f90b56074455582930b3e0cdc56380370042028472c84e109ae0e8419180a91d8a00fc069848906fa0dfc2578ac7066e16ac76286e31cb212d41d0841b00b2108c6d189a30a3a09ac16b860b0996191403140598fa61c7c6298da31a1609ac05d86270102016407a8e0d134502a61fc8e5909ae16ac1d084e106463332050c02107f216ac0508ac7194a39641d080a903a2138455582930b3e02d406d803f09120df41bf80e30002056c1678e0d18a603d43138d0a81eb05a46c240e39a16001462940db87f216ac0e88aab0526167c72c84e107422b1c1d383f9007e12241be837f0b1902d605480a107f216ac0e88aab0526167c1d083a71cb212d46528021016a12241be837f1a8615dc67284411e5e0d7205ac0a901420fe42d58e5909c20e84563803e81530fe40508e5914522b1c010841b01b502861fc8e5907f216ac09380a1006a161c054853704b604ec1d040a98fd20fe42d5837d061e02d427083228143049c0898177006e0fe42d5817b074e14440eb837d01ea103c27084a907ca021c14b859d0b022eb425786110156098430285d90baa0d5426583390676298c0b08245014203cc0718d43015232b20ebc47b096a0084105802102260fe40bd85ab02ee144429b8297024e11ec28884b50b560d9c1e081d70146090c1ce436786ce0f92093c021083600dc1fc85ab024e0d7e2ac830f87f216ac07a8ac5074202641e2832284cb002c00680031849082e2b98268824f12d40bb802108360fe42d584e109ae0e8414b832305320c3c05080e307f2008420d8323053216ac0bb8297014203cc0518113006e049c1bc8d9706be15fc105826511720e2e2828a62841709e41c5820b102d0d7e2da83a70ba21fac1af85fa84cb0e9c656835f0eb6350c1d3835f015217642fd40a984ca02a21c5c6611d8d09960b3826502c200046c287250326011a1afc177019a09940008725008e063c0c989e91b0909960e38003046a1614635826518c1049e1fc802108360c8c14c85ab02ee0a5c051811306fa11ec1af8127010e0d9e20885fb03a609a421287d51bee32b40018d3518cd0d7e23d81130042106c01b85ab0ade12241f280ab0ba215fc30f823507390c8e1fc85ab006a04ec043837d09120f1c01f430f8ae60b3a168c4a514390b3e25a841b0dfa1f6c4d18422852f))) (q (q (ReplayFast.packedGroup 6 0x76e1508abe80570e7c01581db089a33340f482ce889b18545088606873f335c015c02b089a076c476848d0c2a0e7a226c02b0c2a1134382873b0dfa1f0c384848d03b614740f483e11b62350c6858e5f086212d421b845518a6383c1c980bb07ce0e9c048865f0e8203cc53488f9009d1476015844d0dfa1f0c38481db059e36c46e286151b9220ac72f84b50cbe0e4c290851d14d20a342d68ed6859f123430f86fd0f861234707839307ce0e9c3a0874913e20e1c167451d9b9237146d186b1053a1474344465f9422370c2c5865e889b00ac22681da8cbf1e543bd8a111cde37843328da8889b18543ba86fd0f6e284430a848d1536021462c402b8056076c226860f9b8e164e2c58844889b00ac0ed86190eea186446a8dde805736ec0ed844d005607a46e3402b8002056c38488011bce378c6e3858b0b2e31746d685ad0fc232dc034802b0b2201646ef45918d620ecc2df402b8b22164c01545978f2a1dec14e817f040a063c01d444d86ea11346ef860f0b122e12226c3751bbe113437e87b705e63172226c585075e0cfc65b43758dfa1edc24c8c5c867f035403881c30715076e2cb833f091a18640ed83751b0a07a41cf4375891a18643ba80c11b15076e19f83750d2236c40f481da86eb165c19f87090ede123430c837503d212ec1f0844d0eea197a226cd11043a1acc62c4375889a076a19fcd8f0b2e1a14341833f03d236c219fc6191b8e161c62e833f06ea1aca341c6831b751a166c786850b2e18643ba84bb1bbd1a166dd87090ede1a3a2cbc6850b2e185438488110d2e360c6c88d8503d236340f38d8b0d6218542468431061610dc67b82210c611a5e2cb848d0d0a1c243b781db07c207a46d8865f9a1602a432f41db8c2a123472f8431096a383c38483e70ede1d04555830f03b60e1c6d88dc503de314a342c5970c2a1a1434b8775175a362a34bc5970d2318542468e5f086212d421b8e0f0dfa0f9c3db8d010e811a162cb8615091a1a1437e87b70862208c62146858b2e1854246844d086210dc4178c50889b1a1410f8615091a10c421b844c8d0b185424686fd0f6e10c44118c5a8b2f1a143488de71b1e371c6dd8709102207a46f186b1043e18b42cb8e008d231a141d687a118b91a3e6f181ef18b91a166ef868f0b021a12347cb850c1e1a166dd8d8f0d07378c10f86b318b9146645584e9058614643f1466f87ce232a332c29d11dd198614e86518e121fb2327c3af0fdd192e1a985f68bc3157c2f044d5801e1352050c2b7014107ae1a281ea8c93185c35e432186760c8212fc28704bd11d600784748c8b114c327430b8c2a0c2a0e3c38f038d0efe2d186b685e700247554035877e00d204ec2f30139190e30b89dc8c83003c350413f88861bea07bc13f01ed18fe2c4865081831854060461f896a38fa304c61d0c09181e3ba8cd28c0b16b42fcc4290afd178626985e1135910be04384d3085e178628d84da8bb70a8439944fd8ac613f22eac583004513ce30d84f28163046c058423f847e364a2e8c0bb004d173600684a88b97001c011454f843a11042a745c7858a00fa2e0c4b50e52296c07745af8dfa1f0c1d78a3312ed16ae26284968acf0b142b386f48b1b1fe452c88148acf20542b386388ae31b64131456789c6126a2acc6390a8b138c49645438b521b6440382c68a7f16a430986d90e8a144a298c793032a388228fc4e90e0620cc13682c306561f8c13c824f0d8a14621cfc39f0861048622f812107a6047a239c48d08e512561a98740824710c4091839e8913397430c8489091a125430c848d0ace150c218451d896a397a0a8c61902a10aee0ec82bb00c5144e36c86130b520b1c35285130d99120e1f584828a2b0e9c4e54509832a141630d891089f70e9c19644f3950e0852278c6131a3913961d9832c89ab11d43918eaa88e3135400040c3875e1104061404b8ebe11c4025834e89bf13ac33185af0c360b0c26f85450d59137e13682c3125a03c220ec265181a001463d408b886e107404541159bd6045404044d98c363c72139c7090f2a087c1398e1489ab37f410c86a0884b113c3ea842483e31b640f844d18ede1e5432444cf8d86093a265c21f087e153a254c1931221128e0ca800712210fc6111834684ff130c70741e5888202120a8c4d1145500fe6b58d731ac200fc6ba815103ca09fc6b88d7507e235bc2518d65095235c426186b10c8633cc30b89dd131a0bc422e8c9487e335c461d84cb07e2185c3ac8d668997160c6b283a507ca359a13fc5871ac22eb46b7827f1272359213fcc3b02d2001c0ca891b04fe1dbc14e8d670516247c67944b182fe2dd429044af80221c220f2cd7302a200fc2438d6c82a335ac01f8d751ac235cc6b48015096207943058d6902a212bc6b24151898600542ce8d6f075a065432085990b220542258c0af1ad91296135806283cb10ac6b8403f9ac235cc01f84a51aca16c43c78d7103ca12a66b3821f0d6630ea252cd731ac2129401fc03f1ac235cc25484b11ae235a421f8d6103ca359c10f854f187507960f28d64896312a46b28d691ad612be4638d6f075a1e8461d44a99ad635a42548d6f0ae235c421f84ab905e30ea254c3ad032a16dc61d403f9ac235cc6b6803f094a35942d8878f1ae2184c6b0848d061610c469b8c3b028633cc4f780f902d2) (ReplayFast.packedGroup 6 0x2ae0608dd0811b05a41c08396806f08746864025871a049c30e808d015607a4012858b1cba0f1412e8341006e11642f280af07ba122c09784da815f023405581270c3a079c1c680250b1639bc72e8341046207a401b80b704ba114c22c83530afe02bc6bc837d078e29842fe40b7826603344f340af88a611641a9861d0b1639bc72e83790c8a022420880af06320b3418a85fc815f187410b87ff1c5e0a5a012c38d024e02340558025015e10740f480370c3a079c398845f04c2390421385791ce611141db880504de104407285f71c5e085a057c0ab011a00941ce841c815702340938025071a134c055857303ae269c72f827b015d02ae269808d024e256c055832b154e13a454782c304da3abc74a80ec8157134c0938025011a15cc4ad861d046a05441098331022e06945a7408d824e1874055808d0b16036c12e845306a60284322817b024102861c38112811b0e34055812701b207a430e80a1006e0b9c04682b505520afc1ee85e1016e1214245837b06f2021c1a583d304b60d52046c127015607a41c680d9014200dc173861d011a39bc07a8e73055e191a07ac1270c3a02ac0f4838d01b2028401b82e7011a39bc2d681e709160dec1bc88091d8a17dc07a83d3116a13d402740a18c3a079c06c81e91cba113406082d3014203e43ff845908a60da41b584f5055603ec02980fd009d0d960fc8556816f098c05b408d811a0c4c131834305990b9e30e87fc8243049c7398d790a1e0e3405580d906fa0d9408a860081fb01ec0e4408d84260234127833b0599036630e812108be098472084271ce6167c1e984a68157009407181270c3a009454480ab09a60f1411a80fd03ae15e41098331051a0adc195826305ce1eb403980a3013e115c07983530bfe1a746bc847b19ae084c128848908aa047457e80d88157049c1c6848d01560f8423980ae824f049c060837488ab35a40048c3a888f31f40018c26873b18640a8846308be39041ce8445088e12147a583431a5d107620e826584ca001c0088c0a86eb1154093859306e916be1108d8c8aa333dc10f8d128a3f147c00a80131a05147e6cc80111a4d134e1cf8024892b0f9c71e4127871a049c2178495004a038e2bb80e2892b0e3409380af024e0e34217802501561022217c0af091a185472f843109a61374229842f070e1252055c615091a10c422b8e5f071a042426e842f0156103402784170e8102ae30a848d0862115c0e780aa88131a8c2048c52873f26e41cf4127824e335a28cccc7002a333225ec4bd1836004460c44bd800e001465f4127824e3532244c6e91a85121e61a80031919049e0938dba890331440018caa824f049c6f3420b98be000c65c412786ea1154012848107da0e3462e8ddf000a34541058d73024e047414f84c91d02378a240c02518ba000c65b44619876000c64a445598ba00940048dc6881f243c0384409800632b2105c45f04c21fe42cf855104150e7e5238d8486eb363c012800718b90b9e11a82e704250c2e0b1879d02c909ee11a80fd01ca2d3a0ebc3c50c3a08d407e82130626098c1a1827b0f5a057c0eb82cd086a06920ebc2350c0a06bc4ea4123814a047e0b189e302c903064228619091a048a01bc0af091a030401b83dc820f06f476d40c18c2a123472f8431015e134c2298369092902ae0eb83df081e10241be402b857e064408384b710dd0096015838d061602ac2468e73004a16a472e848908e6030440d8460815700ac18580ab0c3a047c68e8dc6823f0c2c055802b01f236b430e860f1bbe26ec6c740ab80560c2c1cf85a90c3a0dd425d881b0eea00046888d491b1631640ad86068143397430e89ad023e028405588d5103d0dd6015830b073e0dd430e8ddf11aa378c6c780e11a29113630e851f11aa14621cfc02b0616054472e86fd0f6e0e7c242848b06a6021c22689ad015602843ff86dd0979113621b808518b90e7e739839f08ae0d4a1eecd791ce60f74287845306a50f7630e8d791ce60df428784dd1556021c1c38480873f39cc1ee837c86170e34185839f015f121c057439f86160e7c66b8de71ae635342ed8dac873f00ac226839f0c3a39c46e3439f805611341858cd7071a00fc30e8dc7073e049c21385ad051a207c2bf444d805618742268b7f005618742d7444d80560c2c66b838d007e18742d7844d11ae0a341cfcde70e663532185c02b0c3a0c2c22a839f091a397c73984b509ba0004707815b07ce1d04555837f085e0e1c6a18d0b18a61204313801701510e7e22a830b00560e7c30e8d151a9a371c6d68c5d03ce377c2f68d8f0b1609741a084370a3b08641a344558a3a1152303c1690f0d16be3ba8dde8a3b181c0154455861600ac30e80010eea056c6ef8d151a9a31743c38455083e28442248668873f1824015430b8a3a00ac30e839f091a397c1858e7307c212d46e484570e120c3c41586cf01a61a2c146870d04290e7e30e839f0b5e0424222845f1b8d16be30e85af0e121dbc65b8c5d1b5a363c0c98914873f0afc1cf87ff132a18e21cfc191073d1476015851d0c0f123472f8e73096a10dc70786fd07ce1edc67f87408a3b1474084844c8b5f08d407e821306260694131451d8c3a111421b8455905e3172226ccb70c3a16ba1cfc61d057e0b8435487fe80b7203c1d98d3500b6292a167c3e70301)) (q (ReplayFast.packedGroup 6 0x9ec01f829b098a34ec08e835111e638f46c783a7086e0f9c3eb84f106d908261c681df1b06360406387050ea6363c2788d8b1a76016c64c827b007e131439541df9b02077c24e80c7071a0ef401f82091b1d077e06381df1ac20ef464c805b052b362c2788d8e83bf1314707802304d20e846c740c787ea031c0ef8d9109860a546c2839f052e1bf413f87db0f860f9c080839312ee10dc1d68c99026a362c08781090596235a14bc38d018e077c41b82bf007e0a341a08d90852b0e3425983a718860e4c3df87c30ea61bf40018c99047e00fc1458d3b052e360a0efc3f51b1a36441ca80c71b1a3644261838d004a16b40ef8d8318860a540018c9905da362c69d86b11b1e10bc238803e852b130c5c784270e0a09a437e827f0b06386c41483a30f860fa46c58101052a0e4c35883b1087614bc34341df8b5a0e346c7898d08b2118c2c18c99007e362c24684e4818f077c1fa8d911b022e3c261848506d2360c14e839f0e121c1454f8e2d0dfa22543ca882b1c361f0c10286890202031c1c943699b02184441b85d704720a342ce8d8b1e72326420a8368890b130c3108d810b0e0a2c259846d1b060e9c14e83930f7e20643e541df83be0fd60108d8683bf36446c681df072b36141cf842a83bf3644261838d1b1a36041ab83f51b060a7462183a30f7e1de4382839507261b540bf800307d20e9c0ef818f19321f24678848b1a750fd66c884c3071a36346c080251a7612146c7861703ce362c1fa86b10917122c01f43f59b2236346c5864307ea127664c848d8006310a245c2a108a90fd61c68109169e08642948437026a0fd41fe810d09da1332242c4851b16160c21344859a76176c02d86fd04fe358464c87db07ce04240808437026911ce2c1847289070b0441b442789861bf43ed87c30a2a0e4a1b4c8370bae08e418982cd06860da220ac109086a09f45a74107817e0f6c084804f020e33c21ecc6130db21f5c250853e8797168c71a43bd84da0b0c2ac8a028663110c19843a187ce11ec1d0427b821209ec1e5436d882a0db2104c6d909e2184c26285a90c8613cc750828d041207c41f383f507fa0ef411387bf014a1d4c2a643cb82120f6421383ca88eb0b0c279445988b22632055ce69015510be140846307e210dc2358e3b051a2054217863888e70f5c235837285db169c1764471853e1152140c2ad05010b1e25a84c50b8e0b1a176c58307b6235c0db837300a617a428d82ed0d91118e30b85f8857716c415d44598c860bc222ac11d1cf1114e00a89ba889b14f409c4449804600fa218c7e9085f14f427640dd853603744a18204871f08841c7442787b602fc137810907b23b6c02740458e4a011220ec1f90d71104615084c7096110064da8cfc822b045427b8dea87e3167c2cd87f887c33bfc2578794847f11b40b787f9047e167a1eec4ed0ad614446f543c787d2120a194c701089e131c1e383288797102c0e4855507950f661a58479169d029e14e80a6878f022c1344375801a0dd21e2c08b1dd90ede003819d0e310e763098e9e872f01a44b9438f888618d21bdc4eb0cc603ac2a384da86eb229423a436b875e0034238418189920602085c10b01dd09be1ed826e86d30bb45a741818cde06021aac54d1e650d4e05d8d288253019c4b940c1832a030409443418eba34ea17ac2f5099d0cc61108346863b110c31b431992ee1d5c70f430999ee11046c242e7871e3612169c7a319ed0abe30885f885570f6c05f81b7169610040284297853e22c2149ccf1129a2052142c005004509ee1368a030a8a0892137c46d0dcd096e1e48109081a1f7c6f58ca5082e096a0d5c1d9035503ee12b80fa84c3095c719410d87b204320f4c1010343130c21b8a49072503f662e8169000e03f43598219043a087c68a8de308da05bc051837f0172068207ecc5d1b8e03f409bc007011a0002099c0251b1204dc01281d718ae001c0b485ad19a204cc00d87fb1bad04ce012838d18ae04dc0bb8dc1070205ec0998cb102d2001c35981a10432087405c84351a1d075e0128dd882f70ebc26a4137804a36240a88137004a32c40bd8c57000e064c3808dfd1bee087c0bf8dd7053a12ec6ed417b804a315c6ea83b30e2a334209bc13702f600944e0876f03ae07a43c08d0e83af075c0bd425d8976268a117c34b081507a600380010ed216840f4818f122907a667886b9074e04ec45a88dd12c9075e0a880250bda37520a8c0251b4d04de0128d89004a0e3401f8da7026e05ec14d8150826f04dc0bdc02518ad05460128dd905aa2eb46eb4137800e00944208dd4826700fc012812f1096334437e8d891b4e315c6a387c30f6e04cc10f8dd7093204dc6ea8cb109760ebc3f78dda826f009424c8dd511ae12ec14688630e6d04ce4e087951bfa0a14102818f1bb60a3424e412f804a3702091c2430245049e0c9817e80b71bf438480010f861dec392805a8243228c2c485851bb9045e00786ca822729a447040fd8a3e371c6c78d151a9a1e2462e40fb845e084a07cc551043a16ba07ac18f0a49036e00789ec81b311241f8402580420092055c13717620c74336402581560092064c293019100960128dbf1ba2123430a8431086e315404287b7004a36fc4ae8c5481570094055842f1ba102ae01280aa81830c2478340b793763692057c0211a89) (q (ReplayFast.packedGroup 6 0x12240128d471a920eb41cb8d3f090e353c261803b08660a746a587c719c90e5e6a48d45078e350c0128d47072e352c21f803b0da6353c69b83f90b620b1476b8c8c872f35146a483ad186a16242b98ce5072e2d1c6a74573901a1e94646818f11fa330a243cd4d004a351c3098a67086e110421f8ce50c7e352a1e3cd3b090e353c69d8d43078e35240108d45075a30d4244879e890f350c24480251a8e30d40108d45007603f46a58bad1a920eb43cf43c7804a351c61a84bb0996352a03ec02100fa34fc0128d471a8a00ec6a5858703b60f1c69d41db927203f203ec0251a8e0a740108d450076121c61a81db00fa34ea243c0251a8e00ec2cb81db0e110f1e0128d470b1600846a2803b1a9624e46a64397986a00140128d47086602ba0edc1db19ca001461a41db8912352c61a800702b234ea01dc03b16c22d941cb8cc28077076c01d8c8c83b712240ed800d078d00ee2448c35000e00ec69d83ed1a9100ee244803b000e0f1e2c58d3a872f130c1148e0f04d210ec21e83c683b7130c0ed81171a85076e0178487084d00ee26186b10dd6350c0ed8c8d076600c43dc8e310fe216442e1858f031e0674316803b1a75076e26186eb1a86076c1cb8d3a8ab70d1428d41db89861bac6a186b10b6a19f4310841b071a02843ee8d3f05a2339425786c703b60a3429084b11056208470387f1153200c20edc67d0ab634dc03a81da8ab7084431c853d102915666598bad196913366b28d3f040e368a197c32f199911d6012810907bb04941ee84cc88d300940998dca84cb053413242cd88823c7c3e88360821f1fe4052810f0599049e3bd876f0326049c4828776817b067c05e41978b060e9208ac5a90db211d201ac3c91c461f3401a846906ee065c35d8114847b16b42c4860b035a0c24273823d0ce619322aac4c3022d154e2c5880b1d520a04124453f8afa15ec3f044ef80061982217c58501aa01c4531834986960d24185431b8b16322c389830b06862a3210bc4c501bd07ae277853f1859062624d8b068233157c29e81190aa101662c28058830f06bc25b81870af210a42ad818909a607ac2174187896e06bc3f08ea9194615f40c385bb03f2018c15989e50636085a170c2bf05c23ca433c4551857e03ba2a6c36f11a20dca2a2cecd0aa514fe277800b182914de00984768a5f1f543df89968a47162c28ec51d0c9103d650e813d153e1cec38f80f4834300144af82670f86068228fc2190c9106061508df70f7a209c0c042d189860b4228dc7e909d914567578eb106e510be1158062830f10a415f84b71d520b844f281870636018a1f6c42f07d913de12c84f689fb09643718ea089ef0ad410b44f59c3e1d4468244ef800a000c64244e989861c2a167c7090ef61bf4416829d09860b3c13f44d58dfa1f6c14f8ee5098e129e21b839089430ebc2208323864600c223bc44104cd0ee635f8199077212820d3c23509a606444188477094d061e0d3816103da061a269c80b035e15e42bd815f031220f41094329853e1c2419487951231129e25389d488ef08ec12f8162835b06b41568e9a8613076418443458ac214dc23b4309831a0c240c4407984861cbc3d2858900f10a261a283430482134a03cc60b061618fc144807889a706fc33b44cf846a042421a87ad169d13261d386af126912ce0848963102912be120852287470a741d140db8986036a253c96f169d1286320877283e7131479c41cd83e607341a1817285830b04558449d83e2047424a4499846a1922248c3ad075e1faa246c16d02c1122e21f83f8890b1b6430985a9150e14fc0b2447188ca2aa2231c6db1d8910be2c583db038601c47568d21003a05ca212c48f07b6070c4aa80d48843059c13d43f58c360db21ecc59f01961fe21d8c0070df90e861d384b2872f001c21343958006109a1b6c2350c7608521b4c29d0d7d0d467038e1d072625fc08043418b16064411a87131016097c18541598f4a1cbc0ac81f309dd0c260d382b900c50bb6001850c85cf162c3ee42d38b162952165c5a907b10a660038718852f004c50a411386ae044a14ac025109502d601280b48527009414c427b80060e5a086c56b0219082600285d081fb053407e40fb8c1603ea0acc24302b1080e0128cd0818f031c66341df8c22161c73741258abe13f2063c0251b12031c1048125061219c46c285cf188504961698cf70b521e3c6c6844304f6360c11081df0fb6080c210825108f604946c7427b8b521e3c0108d870c3634746c786d908ea180c01f4209818e00846c38cf71b22130c1048d850ce2125a104c0211b0e36442618cf70412363438581df0fb508266c880211b0e161c169842683bf0b4c37e40c787ea031c1048c4303be36141cf827a83bf077c063849104130fd46c681df018e08246c2843f073e180c5168d61075e159c64c4209871a031c6218209007e0a4c64c800309ca0a52149c38d018e077c6218209007e131403b82ab1a76363c13582bb0a260cec14681b9116211ec2124209818e077c1a78567031e326447e83b30529077e06381df07ea08246c2839f188609ee37e87b7097612646c542098b0e1f5c6c741df87ea36046c681df1b0a10fc104839f0e1228b430186fd0ef60e9c6b087db14ae0a4a104cd8505ce2a4c64c41df9b020e3406381df1b06310c10480031932) (ReplayFast.packedGroup 6 0x373c6e886131ba60f941398da4876b182c6e843a18c2637421b4c3031b9d0cce62a8015027a1bf438f87b706d208e41d08437070205a419943a1810a31521b4c0251b9631542f58d0c814f029c6d2414b888237a205bc0251b95006e6e883e3004a006c6e540379b6631540128dcb006e05dc00980b7044204dc6e740b7804a372c05b8c54806f31540128dcb010600dc05bc441068e351200dcd4518aa361c003861703fe0da42bf801b0b06373c6e6862f0742052c05b43a198aa0edc657436998aa361c003861703ce0c664a489bb1b990c4e6d98d45060f0884221834718a90aee2c389391ba1079600480051b7e05646864137815a36946c38589057636fc0f28d0d04861e9409b8661031e32bc6e984bb0369079637e8d87057636fc3db81e485771c242cb89f91ba504de62a8009026e361c406858904861e946d2818f0dfa194428087db051a16346b54137826e3152053c5a1103a029c6e642a3815a31540038dcd054632bc6a282bb1b7e081c6b5856708e90aee4fc823f1ba620ec6b542a38e2e1c541d08dbe836b06d447e426f834e36ca130c26f1b9905760ae826102d909ae30b84f683df042411a84cf02c610d40b2828702da0ad41da820e82fb1f5c3e78dd2829736cc22c8d0c826314746a240ff81de113407440ed81da372a01bc0371b6501de03b826b057503b61d68dd4817b04c407640ad817a333418380ad19b212ec0f740ad804a33440568ccb03de16d405e8ccd0042333c2618313060e03fc3c280c70a3203f40ed860b19920a742538266815b02f46668021199e052c66a80ad02fa3362056c0bd199a0094668814b19aa10fc1518cc10042333c1fc8c73077a02b20a5c2a3198207bc05e8ccd0042333c41b828d0296120a151c0bd054633320f7c0bd199a334c0108ccf0ca6307205ec021199e009466881ef0b0e128c66c84bf19a602f463983b3097a335c01889390f8633243878368817b07bc05e8319018e009466884a319b207bc2c38021199e06ac4ac4319897e334c2518cd9063233040f78587097a0bec0ed8cc8897f07bc66b860b03cd12f60f780bd817a332a251c9f903df0c6466a8cc119ae009466884430042333c0f78c1d198618bc29180c6891304243fc8435095a11bc2af84d709b50cbe2c38611170902f605e828b0b0e397466c8017097a0cba18cc02109120c6466744899996122418980bc89130d5c66a86ef02b2031c05e8c1d000e076c66485ed065e334c241c4bb19b10c6660e84830b06162c66980c719ae270418c85ed0c861dbc664896105e231ca241c02519a230742418cd90cce186c1fd8d1d018e33242518cd28907109c66b800707c6031a197c025084e334218cc16702d2031c11a8712862718841838ccd183a335c1898759018d0c4e60e802519a2162c18987d718e60e5466c41ef8c420c1c6668ccb19ae307431081ef18e6000c60e802519a21d64063858b0fae109c66c41ef99aa00946688cd70626031c10f81ef0ede1db470e87f5020218c42608cd886270094668858b0fae1f7466c81ab19910c1e60e8cd5004a3344181c43f105d02b605680bd8042333a056c357004a3344056861b198a02f43ea87bd0e22334c2d184bb072e0cbc2bf40bd804a334433e86d119aa02f466b42a3983a00244da8c1d004a079466840ff82fa33540128cd1098603fc639800f075e25dc3dc87bf0e4a386c78f8cc104861e940c7804701e63cc421140ff82fa33540128cd1002e332c60e800901fe330412187a5101a03540c78cc919a60a744a340ff804a334426184411e3e0c1c3ed8cd30f2e051406a80ff199105f60128cd1098610fc375805501b6334c1d38c7302fa031c06a81c305463304009842a854708640128cd1046a33c466582a3198905f600a8025085633420a5ccd70bae052c063831304720d5c0128cd10912130c18182bf082a05f46644303804a33446628267086e0c0c46384ff19a50c0e0128cd1098619f4664810f02fb228463940bd804a334466c80bd198220dc2eb891709060a340a58cc51992031c26284bb128a334a05eccd902fa0a3405e417d804a33442208cd906ae12243108b1d164212fc11b80c70976334c181817d198a0c9c66440bd804a334422084d901f60d5c24482c3198a0c0c2628cd306320bfc63983a70179122600b8518890f12d4210410d821a1532210c4af09650e5e2c2866686931f5c68a42cb999a01a4656424986160d2412481731d450ace141828702c50a9e0028446836b00bc1d389d101121c4c1bf8420815f02bc0c5818d036a0762148c2cb0315086e148821b040907a64808a39191506ae2cb84c306a102be15382b3035501f6057807d1a760e5c07e8c3503d234fc2d6801b0eb2352a0f4c07d1a7630d40f485ed1a9107a61cb807d1a7630d400380fd004a351c2c184f1084e353a03ec397004a351c2c580211a8a01f40a08d3f090e353c2cb8e071c3a07a2243c39700fa13c46a6407d9a920e5c03e8d4f0b161f5c6a64397804212246a784871a7e0f1c6a180251a8e35141cb84c3007605140d88d4b191a1e944bb876119c912262438d3f078e350c24480251a8e00846a28397028a06c4646834f075e34dc2628ed50976352a243c0af078e12240128d47071a0e5c2438d4b0076353c5098d4c890f16143308af71a9d0e5e6a283c71a86))))) (q (q (q (ReplayFast.packedGroup 6 0x4ac0988dc3028e37842618267086e11046888239106e175c14682591142043c6594147804a375409581771cba1b6420381f1085a0f9c41985f31add04c609580251baa161c2138e5d1bc104ae00880151a220a2c6e1411f9b6e31640b4811f015a1acc13d821f043a0dfc02b816f1a21047e6e1817b015904666ef84c3001a053430b838d0c0a02b46a4803f020b180c2f986b5086e0f9c06bc0f3026903462fa8d1102ee00bc1148437087e370c0688d8b0326244430b8dde81a3162c11a811f0e5902360cc84b080af029c6e280cf18b60e04004808d143e378c1d68121014e37140688c5b001236e402b8dab011a363433086511bca0a34509848481a3378c0128dd7019e03446f280a71b8a02346c68617142237741d680310f7a291462d40d1819e029c6e280251bae02346c6861b12b639745088121075a378c08a85131a9602b46b8828d023a13143b3409181e6035c4b68090814f009462d81051bca375c0688d71014e37740468d8d0b16015c6d58021003606ac6dc82ed084e32d400281ef1a2504160468d8d0b161f5c6f140df856634ba068c0cf00ae36ac0538ddd011a36342c580251bae13144cd8a530ef620ac6dc8e5d1bca0a843a5868b0d12063c36785bd13ce1014510843708f61d1c6f180d10f81029e6f18c5b011a36341f68cb50006008400d858b004a375c50980a6811b02346e28c5b000e00946eb814d0cd20e0437e813d029638043db871f1a2608641b080b793b200b2046c0cf016e079c2c18c5b000e00946eb80a70c36184c04640cf8042006a064c0251342299a05bcddd18b6015c2f68daa814f109c6f24057814e16b4010801b00ae02dc38086fd0f7a1f6c62d80cf1ae203246f2803102020e9c21b81410e9237741d68dc4819f1f6c010801b132e05046e287111bb90326056802100360b141a78ed7031e06c465a88fd0766377205bc05718b600240018dc505ce32d202bc0571b1a0ec462d4057819232d402b8de500ee0cec6c6802100361f6c05b82c7193606e2064cc5b1b1a003402b8de50042006c05687010e4e1a4c6ee80b70c260b1c0f385331b8902de01b808d81fa36e202bcd8d006e36e4010801b015a2f145e084c318b6270400387950dfa383c134822904361f0c1f383eb07d211ec249843700620df46a5850306fe20ec2ae876300ae19a413d40579ae200dc6dc8cb5020a0a041f88d1301f200e201bc0571ae20c9c6f280251bae10a401b8d8d0042006c0468427000e316a046c021003600946eb80571ae20c9c6f284c3057e00dc6c68dc5002a14cc1338cb51346235c23a4057804a375c010801b098a015c6e280371b1a005462d8001045202344d14057816e32d406480571a25032604180371b1a316c00380251bae008400d84c5019e352c05d8e0f07ce0fec334814300ea032446740b7804a375c01b8d8d001a008400d84e50baa377201bc0b7068202dc01b8cb5058237940c88d710042006c6e2864f075e1ee43d782f318b502de0c38d13004a375c010801b196a002c05b8d71064e05046f2850d1bb902de6898cb50016008400d80251bae05042728ddc814f00946eb4099806e061a02bc4591bc500de11a84d2805719fc0ca834c803702dc00d8db3006e36fc6e88c550232361c2c580a70fae373c6e9802b1b4a015c1898d0d0cc2000c65780a1042210846a281470689015e6d2801b026200dc6df858b0fae374c6d9841b1ad6271403a824d14a605f41d18aa50eaa10dc3bc80df013204ac48780ad00ae21fa015cdd118aa04646c38131006e36fc0538dcf0b161f5c20d80590b5a1f847378dcd195e00ac001870510521032098c0371b7e162c3eb8dd3003636cc14f829d1ad636940158e6e8233006c62a8db302321d646e74119806e029c6df401b806e36fc08c8d870b16029c6e7801b1a1a110c6e8813118a9046601b8dbf0232029c6e741b58c2239ba08cc0371b7e006c6868c550c5e351201bc1b51b0e046421f8dcf002e06d46c38dd111da38345d68079129200dc68641b5836a36cc62a84cb1b9e153c6868dd1175a373415185ed1b4906d66a2833306d2315209bc8fd0159029e62a8587004a372c0da8db3014e361c0f282bb026d029e62a80071ba224e4053879a836b315400d8d0d000a18442c380171b0e15fc20f8318831318444884119905e3152015c0251b9614fc2bd857d036a36cc13784b7005604640c441b59a8a051c1da8dce828f100462a857b0afa09840bb83071a1a11c405683310dfa1c0413988130e4e361c6e888390282051c30980691b9a063c6e980410d6206d40798219152228ea198c57b0afa001c00188391b0d098662a826106623432130c40103fe315420d857b1b4a0f946b5829b04c2361c32881e50006373c65783ed014212bc6e682110abe1b341d08dd300ea218c126844d8d622afa206cdd310c61482130c29b000e0b541af85011b9e32bc0ca826087cb369462a840d1b0e374430586131b9e0f946e9440d9b4a100462a857b081a10dc1ec8caf074213bc6e9440d8742369420081ff18aa15ec6e9859709de38746578487084510066df84831a1a081c6b5844d1b0e0ed46e7843f18aa00242bd86fd080228b46e887db06fe0e9c30988eb1ba611ec330837d1b4a10340a089d08907315422083471ba208843058dce889b3154004857d076a) (ReplayFast.packedGroup 6 0x11b42a4854708f2077453a85fc80e301240ec86b9086a0fbc040834b1a5d013608480eb00920134037c59f009f0a0c04d404d902a0af4158810901d601240ec8cf10d72007c03d8517009a018c12381fd08ce0efc04383df0a8e198a026c22f0093012c03d80490672013440a82bd0965013600f804b00920ce419e81c9009a14f429c853b0c720c5402785d90bf9013e026856300dd013602685690a1e073a026c04d003e012c0248339067a072403882bd0b4618e41928107009e183476f404f86760ce400f802500f6091c0be404d803e012c0248339067a067c0e44049809601ec08480ff05d60b241bd80c500920e9c012801f00f6042407f82eb00960b241468073031e006c05384b501d6136c2a3804f03ea07dc026404f821201ec012804b031e03fc14682eb059203141d3801b014e12d426d85610abe03ac2a4804f07be06f432c846f11f50316027806f821237aa027c025003e01ec08480ff05d6012c164828d031e15ac2b1856f09b612d4037869509d6006c05383a7009e079420c84170392178c4488a3b0b0211ba053c39319ea1ef46d08f331b4d01c6025802500f613b4259404d8b5217ea00fc04b004a01ec0848071003e013402781bf0966029c2888563078613b2053c109003e013c053804d0386012c03d8071037e12cc28883df0212007c027804b00f601c402681bf096613840e2802505b60fda00fc01f018a01c403d804b02de144420980a7081e0f7a00fc109018a012c03d8071003e1e94053802509120904259839b05b616e40e6833d0642211a062c0710096009403d8cf103ca06fc25980810ad6158c19b84ec80e3029c08480c501a615a42b78deb09b613ac1ef81c300e20d9435c40d3818a029c01281091476136c287846f04861cbc21a8287169d031605380250212157c2b084e301d6151c51d866308de24a409240a78b1612bc05380c50ac2138c40a82bd01be10d411d816d00c6107424640c58212031411383d8818b0f4c02784170111029e12d804b00f6162c25784b3084a00940c3851b0592158c29c853b067a0c540b5404b804a042402580c501ce11ac069863901d60b14276856302720314073846d00f600940698639058a042407584b5051a10dc083804b018e006c053813b074e0e4c3dc87bf0f7a1fc44148183043e3ccc3188dd50d62376a0c1cdb70a4236f209dc10901a603ac02580c501ce11ac0128639058a13b42b18dea81a7031402580250212159c0c383d50ac6034c09cce39121e0912069c04b004a03142b3818707aa151c15680d301ce11b403d8139045e091c04d8434827300940258567030e06140f740e7818a01ec2cf87f90506039c6c9809b047e1d1c0d983f081cf167c3fc82830c720ab415c84a4818b012c0128109018a06dc2b383dc818b012c08486b919e2076406283df02762d2a062c5690a2e28ea025c109009620540758e67062e151c09c404b8b66138402580e709360632025c639057216cc16b84d7009600940c189a90352018c2ef825b03a20b6c062859f08ce0a4a0c1c63903061ae409d8cf083df060c2ff41d98d72104c67841cd859203fa0cfc5a5079e177a03dc07b019d05f63fc8f430869026e08485571a5e0cf4376407b83de067c1c681d902fa01ec41981870552026c0e4840a81370e340ec809b020e07320fac04d172a013a0ecc19f00f610d4084861d13221f642b2827d00c5067e03d834b02122d3a04dc1d900f70e34084822d0466067c04d856500f6018a04dc61b041a061a03dc33d033e0e34084807b0ac204e42b08569044a25d203dc07b0136073e0848a3a833f01ec04d81090c3a111203dc233045a04242cf819f0c3a115c2b2806303ca01ec0e782e509ba03aa03dc233045a04240cf861d0aca018c0f283a70b3e116c22f832b086e08e402b8219071a07bc1ef807b009a063c1cf81f51b0a299c6c541f58732370c2858dc8833f167c1c681f502fa08cc11681ef021211ac28b81cd19e207942b2819f039107d62cf8437047207d4237810703de031c1c6817d0472015c10c83bd030e0a341098da71baa315c00382e28427080410982e3000e14a462f42138a5236ba100c0d11b5107d60f780c70b3e0864084856f08ca37ac1cf83a703ea1acc62941f58b3e158421b810905fe12d426d41e58212013c0fa8cf083b3105410941cd8c3618440c3820d056a1fe421a84ad08de157c2b5850f027222ca0c3c109102a18e429e84ed0ad2143c51d417d82120c9c15f85510c7214f4276850f0a22167c3fc8cf1050608cc0d482e100c615f41908b0682df0a24259402b9b5a006c0b7802f0c1605f4683859d005636043d281cd0e5d00ae1d7802f005616dc627417d8186006a0bdc28d107d05be02b843f105e313a0a3c5ad1d72062c15681d882630fc427c87f882571fa43a6411b9c0e150a087c28d01de03c4079811b007208041a940d181a2001c62c40d19bbe00f60128dd5177e2eec087805702561bf43ed87c30262378426180d104ce09fc59c8031087a10ec1ff852d007904c60128dd51a92043c02b861702ee04c42218d110c8612a465983bd073a07c46b783e70be504c60128dd50e0a1cec1148603096a35bc41984a904323164659809314063442095c10f00ae00946ea843f0856378409581151add04ae01286031ba9043e0128dd502ee)) (q (ReplayFast.packedGroup 6 0x4a609480508263113c3a9852e821301f46a040b79b0a370c0938db10b5a04246e48c5305da1c2465684d1016d049e0e380490ce1046e6c281391b0a186c0988cad038e12a40934109815a36146e1813b023635a40848126823736141938833058602346d18219032a371c298815503a6046c3b7413b9b8636146d880fd18a60e7c38487011a861dbc3ca87270d2632b42d487d7012e35a40248d0b0f8a195c6d140979b862ed426281090be60f34301832d0e6e1ad46d183eb07d211f4281828f09a2025a098cd85026204e66d880a901f904c66c281ff07e6368c6e3803d18a501de36c85b1098a3334629812b00ee0cec0dc847b1226200c1348d4307ce1f4c00c811d0bfe389c3bf412b995a102427240a9942636146d884bb073e02a43fd8056824f0fec6d14125824a36146d8812b024e015a095c29f098e17142908d0b1056209c3aa8354824f16242da867d1b8e182c26a807901c504966d8829f029a0084666801b073e1ccc6a1408d811a005c1cf408d804a37040868da3011a04940e3408d804a049c6b480e3046a20cc6e4808d00420d72046c1271ad204346d18025011a0a344a88dc6811b015c3588dc1011a38ec656801f1345049e0868da3004a370402b812b1b921ac415084c71c76268c11a8126825704346d180251b8204ac728828d026232b401081f3003504c60958dc70c6639440a482b712b6095c0ae806302be07ec0f682f8825708d407141278d620a8426385211c7620ac3aa8e1d078904966c28671021201246b4410d881202641cf4109829a0e7c0ca81090a0236c2084c10d0212015a086c1950dae36c44dc84110a123722084c14d0c220e7c4dd40b78092342a051c8ed00ad00e6071805100a6019c079820900e600e40b386551345027626184c518be027461d408b804a04cc6da403d8bda00f2042c01d007d00f6003814d071a02dc01e8d491a820e9420f858300ae350c07f8381003a21a401f403d82d2001c4e086b30ede1bf40008219122a078c3db815b010a00f46d88db709e2160c2138dbc807b185c04581e70079022e380844f0dfa1f6c10c814d071a370c6568b8500be054c37b803f02f2088c4018d050116342a042c169000e181c1c08085005a33f421b80b900ae2eb40518d10816f05a400380251b6a375430b86b3170a079c37e800104321e346e087b702b6088c1c08085016e343a083c023003501ee0d1820280bf01ec012841f01e2268c02f81070f6d03fe01d8d4e81e30094078405f883e01ec02f80e301fd041e03d802501e2038c37e40ff804a03c407f8dc1010a315a07fc02501e2008400d826718be02146e440f18b060f6c08640e181fa106c4d08441083e342206fc0210916006a00ec025003a017c04e8db51b6212ec02b830318a102f633881c30a69027600e85a30b6a027405e861314262eac2bf80570fd6008400d846901be122c3ac8d8481bf314c21f80b4817b008404e801d0976006c02b8dc7004a37642458cb6816b314c1fc8c0e813b027407e805f0976363c024842e813b0074024805f01c6009412e85a314262eac0a1805704960c4407c8a2f0e8602a41e3834701c2310a00ec4f100be36ec00e84f101f900760638a0f016a11cc0a085830b4611c40628087013a007474982770a81007604e80b508e603142c18471010e02f415880df00c600742a040df817a02d423980c50b0611c4043812b1d5a037c04485d90a81037e1bb83791a3a1a642a540bd816a03142c18471025603c204ec0b508e603142c18471010e04ac024833b067a0af436f80bd061605cc353809d11160582005c447054e002a05ac05f0b0623b405a82491d5a037c1b98aa907ae17642a0808681bf017c1f6858311da09241a1851506762e1413a80de81cf2214312888281bf136c34f80fe81a7000c753405f8c36347407382c3156201244198219064e137c00d81c700be36146d18cad061a1dbc3b58e071bee2ab40e985431b8d017e073804909be006c02f849101bd017e073832b05862ac4024891700ae0c9c26f801b106608642d180d3038e36146d18cad061a064c02f85c10edd034e0e3832709be006c41982190c360b0c02f84b50d56034c35780f3020e362465881071b4e064c50d8126820f10fc17e8a7880bf071c1c987b90ed2041c084830d1962017c65641099b12017c6c241079b4e017c6d140e78b46039c2c2883304da09e42c0824f05ea3bc419c857081cf09b42d182c30c3620cc13c899d05ea1a9418f83cb04c5037e30d8b8481a70b0c07740c58b060e1c1e8836e812b086404a40a7875a1e84613400b8016303a04dc011000e309a040c01b075e03b40a28cb080e702ec1dd8a1c80e3185c27e406f99621144076404d9b82006c02481911962362462b804d009f063c0ce85070b4e3752026c3af0b6d012e6588cad085632e2024c071009e013402481d919e21ae4025807b00e61444043853d0c720d9c19e8080809f012400f807b07de013c2cf846700dd013e04d86390092013c1f7409b809a01241f7804b00f60d9c19e840a80e70134025807b102a0ba4259404d8092076402684e3003e01ec0398227047e04c2039c04919e2007c02684eb03b21444271808707de01ec1ef84bb00df11e4205404d821203ac0388815057a0124026806f003e012c0248cf1020e01c40ec807b044e) (ReplayFast.packedGroup 6 0x16401a82e71a32008400d80ad196e0ecc62e80210036000c47e8023031e0d3c6b940738b16016401a8d190282377a02cc07300fa01640a08d1080b3008400d867d05ce162c0ac805918b20e5465940738042006c261835100fa162c03981a7131a3452039c58b0042006c03e82e7012611c4418882b012e015c358896b0d9e130c29085b5084e120414f85ad08c201cc159823b14ba177453b864a812f0564049cc2705da31f203ec083004a00840bb85ad0126025c00f8013010201f41e089a3145901f60498025196205dc0108097003e006c42f80570b1239bc0498025004205dc04b801f010201f4306807680fb024c012802102ee025c00f8081002600d403e8c56812f024c01280830b161f746588c5703d6025c01a807d004a008400d83a7076607846ea407d815a00943ee8cb10042006c3c188fd00fa35b204bc0250126162c68c8dd88127020c0bb814d006e162c3ee800b0042006c21380230dfa00d43ed89f91a32015c38584b51ae60b140d6851501dd01e64c7818c80ef1be402b40538092309a023c58700ad00b60b2816302ce00b405c809f05ee03544ea4041996201246874035804a009e010801b1bb600d40138d910b1601046ba807700f1009e0138cb9006a011c6d7805318bd011e62f8299076e063c6f08de70b5a062c2c183a5175a0a346de82d500ad009e01380359b92376c01a8d170882024a01acdc90042006c0238d91006a32e41d7806100ae02b43d2818f11fa317a023c097029a011c62f4097806a32e2030c02500c200d60498035004a376c2208d17015a01246ba843f00ae10dc00b8239106e3644052828d002a03cc3d48d4e812720bc62f40918026052a047c01d022901ce2d6830880e30cec038406b803a072a033c38d058d01866ed80df1971014e0c9829880a3184402b4027804e35d40248d4f1a2e00d462f8051004a376c030843700a501860128ddb0c5e015c2c3837106fe05a40ea40538dfa1f6c09e8a05017601cc1a384231bce03cc10c84b51c6603ac12880b080a300440068d17009232e2013c091015a317c0128ddb179a2f440b482990d66063c16e806b1972353c0478de10336009c1d383c9065a006a013c11d0e0239ac000815b00a2014c03380f312e6009c39f80610d6a1df41c2838304e2149c25c83010f55023e05f83db06fe04a2035c169004a376c1db827b1bc20dfc2c186ff06de13ec00d4041815a00942c58ddb00d6317c02b8d4f0042010402480351a2e2874221873b1bce147c04940418036317c2c58cb9041601a438087271bee023c6f081411b5e025c0c7817f00820a3407980ef086203a204bc58b19160e2c4f3408f87661e9c47e8daf00fb063c756814680d7005c6a78c5f1b7a162c0ac8d1700d636bc49c8de680ef01f468b808f1b220b9c6d780771bcd023e04785cb18bd023e03e8d170af6160c6f0808f0123001c62f408f806a26ec6f384591b5d01f603e858b0b06161c6c88de10f16015a03ec28518bd01e6105802280ef0b4c1f18dbc80db0dac00d40479b220dd40564035806a011c6e4403598be36f401a8d1700da162c2c38d910eb2015a036c0ad009235d462f80251bb601b400380c70142008400d886305a604c46d782451a9e243c08e86c11c7101b601180ce806b317c6de80251bb6020c002806d1aea0e3c02b8587006a041a036c077018e01b46f3407798be36f410e86b280db353c62f80831b7a0fb40358daf047a154a035c58b017600140418025000203d40ad8739051a043c01085250a36024433d404798be36f40128ddb008e1ed468b4047804a376c0248d75040e01f201cc015065900de01480c7006e06bc056818f0362008400d81130072011c47e8c7d14be32ca023cc0f0186309a01cc6a30036044c04180390e121bf438088010f861c9c01887a118b2303c2e180470916040a01cc6a302260cb201bc0c7006e00e40048021003601ac3d28057087e05040898a2c80d7006c00486fd0fb61f0c036806b069e01dc1d780311a2e297c0a08de080ef31f447f8cb880db131429985ab18f901ae00d8025192a33cc299885f0146218a01cc0cf181e02d4245844100ae1e946134037818e00940a280990042006c01b884918b2012452f8c26806f031c04c80210036051401b86531b6d00de00480c7028a009403e82070042006c000815b0f420e9c1d68d6f009200e468840298042007e6a18da3004a007c01483fb06ba04340128dc10452371c22c898d134603ec1784029804a370400d8cad0052342c2b683fb1b920d7428685f51b86023c01b4029803632b40128dc107f6372462982ed1b86371c2d38643015d007e00d8da3004a37046d880ad003e35a46e3802900ee102409583291b8602a46e44029823a00946e084c518a62ed468580e3016600a41a986b508fe11f4035806d04a6095407b4077805e007c6b48db118a600946e080ad1b8e01dc6c2839f13820ca42d68dc90236025a03bc0251b8205046e1812500ee372200fc079073e038c00f840880f3314c6d880251b821c1439d80790092342c05d8dc7063a015c46380b70fce08f203cc0ad18a636c40128dc1059600a46858dc700f2015c0a18dc30282169c1398d84828732b41768a691b921eec47e4079918e02dc3f38078805304f438f80bb04121664014413b803a35a209cc5ad0521))) (q (q (ReplayFast.packedGroup 6 0x21c107809f007605d4749828d01ca127c54f8cf50066039a022c0250036008c00f804700e632dc6d68dbb03560b4c0138c5d1ae6000c00e80ad1bbe01a4000819907660112039c58b0036008c023807309020202039c58b003e01cc6278ca9000602063eb806e80e70094039407583320ecc09b40738b1606ac02dc7d7004d0036011801f001a32dc6d6819305323172006c0470046003460780210036007c654800700e6014e2f68cb2801b011c00f805300b6313c0b480210036003438480730ede258408f405b8042014c023801b001a01cc02d811e80e713c42c1806e80b702b4006805a80a7014c00f80ab019d014e30b85cc808f009462b8025004632c4001801f02a237640238d890b160f8c3eb80531b69011e010801b029a011a011c025003e01d4010801b018e008c0a88dd918ae011e099803c804701d402480a10042031c041804700e6317402480750142008400d84c5018e02b400380230c0617cc13485830b0e10dc1f3847b00ae0df409a8389070e03cc0888087015e1ad407f40478036007c04c8da1189e05a400387fb008e008a039c02500ea008400d80490142131406380ad003e017405880b300e6314402b86170c8630d40f3811d18b2020401385a90db20e7427981f1051a1252059c29b0166113c3a987910ef208140a7863c816707fc262872b021102c626287090e0a008c30187950ea615ec2c1843718b203744dd8c5080bb131401e800705361c1402e8753042d0286010803e8103065420840758b1602843eb80a107c6056402b83ed0b1612bc02480350d8e04b4012801f049a006c03a8863010202c46b28da9053e1132058c025053a06ac55f86b11ba90206012886300ea007c0408da0814300940ac805707da162c024801f1b5a376405080210422006c2af83fd03d202bc01a807510c606ac040823506da1c4c2be8a77019a17ea040c01f049a020455f86b11b6d02be2d484628157020c1c680990156054405783e31b5902be14580491b0232a46d6861703ce023c6d4845d006902ae1c680a59b46054404c8d07009200ac6544099803600946d38d650132368c5d4802b1a7e02b437080a3898a0cb430185f30d6a1cdc1d483ab08720fac16c40999aca0544683801b098a0264145861b1a3a196c6d686430a2634fc1ce828d093a02b204cc0251aca006c262828b00ae01d401a8dad0c2e079c6d486b11a7e185c01a80ad0156047422a8a17051a1b1c1198214812f005c02b4081853a0a846b3407985f63162035c01d00a5019e2c4805680a7198401a404f875a044c0248d108097014c60740379a160124656401f8042006c0bb8037003e031c056804b0052013c040805700ce00d426186b100d6001c4e084271c1e08a4134882b0af60f9c1f483eb087a10ec23d852112d60df4367830507120a941878bc680d7020402b804f00ce00d43588037018e008400d801f098618a4035845d015a16d40128c27181e012401f80750b5a047422a82ef051a01e450b4067803e02040358021003602b401b80c707f6024c0338139051a0b1401f87371162001c2278c5106b61722049c0fd1b75020600f8177009600a4010801b006e031c2c381db00e601f621389f9006901ce0038011184e0a2c628406b82ee012c014801f0042006c08483fb01fe077c02b404f806e031c00f8021003601ac6a48c350212001c1fd804f01fe015a035c021003602b401b80c7003e01ac62c800700fa015c31780731a2232cc024803f098a041203ec037018e01ac62c8007003e05dc02580290042006c2c381db1b6e0fec0374073806e031c0358c59000e01cc01a85b107f609cc6db407380d6007c01b80c718b2008400d862f1a22046408f406b82ee012c0148037018e0aac0358177009600a42c1801f0042006c01b8023007e0074037c4270069013e0bb804b0052160c2d3801f006e008400d82af0891012e010801b006e031c00f801500de012c22082970e12099c1fc83a7006a16c41fd84d118a232ac6db810901b21c8402b404b80de00dc0638015003e008400d804b0c46015c0278d49083e0422027c04f0042006c00f8037018e0054025862300ae131403780ad040e1cdc14688371b76231c6db404f8042006c01b80c7002a007c025832d074e1314299806f015a33946888c7d08061ad2025c06f006e031c00a80210036007c01f804b1a22007437e80350fb610ac0808057118e0382025c06f006e031c00a83570042006c0128049009e14cc6598cb7003a012c2ac406f806e031c00a80210036007c1d68a5f065a029c01f8049009e3842035c007001a303a02cc5b718a1013e00f80370042006c25a84c3006a0d3c162810b00d501360538d10803f01341d3801f0042006c01b808b004a362410183fb1a8e315c01a80070bde013c6b6873305320a340c78e9a809f0094214836f06fe0754020804f11ee14ac069404d8042006c01b808b004a36241fd8c57006a001c3c18d6d085226346ec401f8042006c01b808b004a36240bb801f052a05dc010801f004a080c1fd8d4718ae00d452287bd00b235b402684291a1e03640da805680b30094010801b0e661fbc327806e806f016401281770042007c0a68037010201963d08c5680b30b9c056858b00fa0094010801b00b2343c62b8cb1106205042738dd5031e019202cc0730b16) (ReplayFast.packedGroup 6 0x369c0008d07002218bc02b858700f9003e01285b5003e05341ab839f005a369c010801b075a000400480391a0e003c6d08d650866227474280350f6e12d441982c30e7a0252017c0091b4100b601d80350002010c0ca814d06ae0e7c01685f119e500b601d8035005e05341ab839f005900ee01d8195029a0d5c1cf85048087000402180a7019d010e01d802f032a05341ab839f0882299c00d84df006a03040c480568077002401d40418002342201dc1950042006c1d68058805f00940178037801236d2017c025005e184430d8057006a0304019c0011a1d00be012819518ae23140a68357073e1dbc3bd89088053007401a4015802237f4488822300a1003637e87db0f8604044bf8030801300040038009006a003409780291a16008414e801b01c6314c1f08d8505a2019c330400d804a002401a801f001a004c00a8da708820084133801a802b033c0048035053a0054006801303fe14dc019808a805b10cc0674015804a003400480350042006c29b8046801b00042bb800d009a033a006c0cf004a16d40008d0f001200d400f8d07053a130c68a842b04ce015c34084370c160e42004c0070002008400d80e3001200b4006804d0976007402b862319e50036010801b002a00b4003800101c6299c006882f18b10036010801b000e00040718009005a003450984bb003a015c3118d72801b00b40048007000207fc01080e300ca006c00a8a6718b2362c10e800c805b0054004800700020084071801b0052342c0168d85043a197422580851b8500b600080071a16005400480e303fe23b402b82210de6042200ac0250012001c000802101c6006c4d1825d001e00a46858dc30cba23b46c2400f88820132004c025000e00040ff80210036022c6e0800911da2682004c025000207fc010801b0116001c6e080e31bb2284c0768a2c800f0024063800100120084234800701f2015c04d8e010e121d0c408844306690026004858b029a00543eb8035001e00943eb8035003e369c0118c4e802b00940038057001208840ff8dd908863174006c34702110026012858b0002007c6838d0f0042006c0d58349004d001e012801f000200246838d0f000e0084476801b035600d2003c025000200242c38c271a1e33dc003802113f201bc00d4009804a00240068587002a2eb4016814d001d00b60108469004601e462140238042068400d401581fa003e01280210036031c0d58597123e315a006c587003e313c00289f9006a033c012801f084e369a004c9f9004d00060128023003e003404180011b4e008401580a51952368402484cc8003008401180010012064c0364009804a008c0008015006e020c004800f1b6a2ebc6b380ad019e028c084400f806e00240118001029a008401f8469040e0422004c083006e0124655804b004600040108025002a01040a6801b00a601940224001819e003c01b802301060024000802d0f3e012a016c083004600dc0078009000200b43cf8022805b00944244009804a00240258848800300dc00780c70046020c0008049009e32ac248806a8003009401183ad006e031c00780011ace35bc2c28661004e284c6b94001875a00bc31180570242090c3d2818f0002303c4948c5880030eb400086030a02056c1ac802d1b6d00be012838d010636d462b8041001235b414d86510b0a03b43d0400f805e003c056402f804a00dc0638021003600bc011801f18a2315c1fc848b0a6610dc02b809d0b12048a007c021003601a401183af001e1c044b283f90e4e0f9c21b80d7008500de01b80c70042006c01d800d004600dc1cf80750c36184401a842b00ad01d6010801b007600340118037073e007c229820100ca00d42158073883e015a032c01b003a12ec01f862300ad017630d8611006a155402b403b819e009401b8d8903fe376401e8c56806f0094011803b0932161401b8021008f03b403240378076174c14684990b0a005c02b8023087e00dc05680210036131436989a511e500de00b8057004610fc01d8499006e08d402387eb192a0084419801b0aea00d2023c023009212aa01dc025006e005c02b8235004632dc6ec804901aa008400d8ddf0da635ca01bc0cf004a005c02b8235004600dc2c283970c9200d42aa8dd8806f0094011800f002e015c11a803710662ac414683b91baa188c6b74037804a005c02b8235004600d42aa8dd507720a342e98dd8804700346e3800d004636c430b8083007635a401b80210052011c6c281270951011e0128617010600dc00d82350ba62844419828d1b860d7479c403b801a008c6d88021003604bc26280ad1b8e185c6a1803b0ba628441468dc3011a1cda01dc0ad0042006c0148d8500ba314a011c00d0042006c629812f0052008c6568409007635a403a8dc3003a0116167803480770034010801b081232b40978029053613141af8f391b0a370c019c5850ca1008e012800d025e008400d81ff0046009c2d480491ad21314014829b015a314c6e386d902121cac3a7844f1c4e3ccc07986b5023a006471e83e705be1cfa011c0491ad207fc33e81250652370c1cf89290b0a0cfa006c021001a031c00d8023003e011c2c5815908e2015c02280ab07c60fd411a836d196e19d401a871319160c6c185857d0986063c03f81bb08e603140e0833b034a097c15981dd0d92)) (q (ReplayFast.packedGroup 5 0x179c72e4011819e00940638015004e0044014801f0056004c016402b803a00ac016c009008100ae22080090c06359a008c0c7002a00a400f80010022002452f8d08805300040128029003e009c01588ab134601340098a6701220e0462c402b812e00ac67986d31a2100ae31080130c4603246b74029804a2674013401f804a009c0108025000200246878db50c362354076801700ed005606380cf004a005400f80010a6e31f40048d09002e015c4d184c300aa0e9c29b86eb1a22099c2d080bc803f130c00084a10aaa036c4bb80091a12015c21b87bf00ba08dc0b8882902f6085200ac025006e009400080171346343c00a8219004a315c1a38d46802b009400b80570002343c00980150b0a035465883af06c61ec439380251962315c0b2818f00f5005601280011a1e0e346ea80ed0d6229443d887b30fe61fd42df858f0c55001600f8007018e00040a880050012341c6d08013002e015c010801b0a6e188c0308d65011e36b2002c0251b4e00846d1801b004a001c6c0858b0002341c6d68c4f0fae00142138026800f007c003802f0012008400d8007007a36ea008c0091b6d001e01080070022010c039814d000e004400d8015006a003c1cf842b0059001e00080070b0600b4014804500ae00ac00f80391952341c1ed85a1027d00e6022805706ae00b401f84430071001e0228057005a001c00f8da9000200fc2218d10808b001c00f832f1b52006c00380d0807f006c00380d1005a006c0a6804501e200fc04d8602808b00b40148057005631f413285f4807310dc0158007001e0004688848f18f90046012801b0072005401a814d005600b40038083002232b46e18045083e268a022c01b02021f5402f8181007d00460088476807300b4003801f1b52368c0528029059a0e04627402b805a001c00f80391b5200840158da3032e36b201cc0390042006c003801f040100e6010801b032600b4014841f00ae1a3408b80011a16160c1d28d148053006c0a684c5098600a401f402d804a00b46e08025000e37542c183a51bb100b601280071baa00b402b86110f1a2e12016c0250002343c6a380d918ad00560128007002a37542d1800103ae38d401c878c802b00540a6839f071a00b40328043800e0004688402d88820e34003814d092e131401f801d1066086462c83471a910056003814d0236370a007c0011a15001e007802d032a001c0218001002a342a021c007001e00ee0048db0800f00ec010801b008600b4003803d807a3142021c093007700b40ca80010136005448886171a2900e60128c570f32343a016c01f001e368c00f8021003634fc6278025003e) (q (ReplayFast.packedGroup 4 0x6c221801318b231443eb8649006a08642944013804a031c007800500ae000c008858b0042006c168805a800b004400780c70b16000c00b81590012314468487d7004600d2001c0251a8e00940078011002613c401a8c570066001401280c7001e0fb465880030022247c50e80f50b2e1cec09e828d054236d438f89511ada08ac13581570a49004e01280c7001e00442c58c571baa1f5c01a80010012343c6da8649002e08c406580570a8a351c36386b1017624ac2ca866a8023031c0108011002e0072008c00f0022075c00a858b002500760048dba802b009401a874901120e1c1c4801b001a00546f5800113c10056000800a8023003c1d3858b0022004e0048e5d1b75004601280570036376401a80011a2a110c191400f818e0044009800f1b62161400f400f801e16e406a82190b0a07fc00a82050f2200740548dc6803b009400d8dc906ba0072007c00f0b0a00546d8801f874a371a00ac005053a0a6c09d8dc8801f00ec0128021003616146e0801700ae00546e4835d003a1f54274800e803b00940028dc11bee1ef4413817f00621a240c784c8802b0094010801b195a16146e0801d0cce09746b48d0b098a13d2009c0cf0022031c6e180091b62023400b8001004a370402b838d1a16268c38485f50c06204425a835d1ad2) (ReplayFast.packedGroup 2 0x7004a00440638005001e00042c5800b0006008400d800d00b50016012800f00120004063800500ae02b4008858b07da000c010801b002634246138d110c2e1924115823100e20d243638063091a03fc01a81f90986109c35880190ab62212009c00f0012031c00280570022162c1f680030042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32803 : (runProg 6 (evenMask 217) (s32803,get4 s32803 0) p32803).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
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
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h52 h57 h67 h99 h116 h119
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u68 := (R u99 (R u67 (R u65 Z118 65) 67) 99)
  have u71 := (R u99 (R u67 (R u65 Z127 65) 67) 99)
  have u75 := (R u99 (R u67 (R u65 Z129 65) 67) 99)
  have u83 := (R u99 (R u67 (R u65 Z130 65) 67) 99)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u52 (R u51 (R u49 Z2576 49) 51) 52)
  have u59 := (R u52 (R u51 (R u49 Z2577 49) 51) 52)
  have u19 := (R u52 (R u51 (R u49 Z2579 49) 51) 52)
  have good : Claims4 f s32803 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3816,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1255,Z5272,Z1255,Z1255⟩,⟨(R u48 Z2039 48),Z6642,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2840⟩,⟨⟨(R (R Z404 u68 68) u71 71),Z4868,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R u96 Z1450 96),Z5537,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2212 u59 59),Z6906,(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3109⟩,⟨⟨Z693,Z4992,Z693,Z693⟩,⟨(R u32 Z1574 32),Z6054,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2352 48),Z7210,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3321⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5132,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u52 Z1834 52),Z6318,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u113 Z2553 113),(R (R Z7489 u19 19) u83 83),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3528⟩⟩,⟨⟨⟨Z159,Z3865,Z159,Z159⟩,⟨Z1317,Z5328,Z1317,Z1317⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6741 u68 68) u71 71),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z2946⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4924,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1486,Z5658,Z1486,Z1486⟩,⟨(R u112 Z2269 112),Z6954,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3151⟩,⟨⟨Z737,Z5022,Z737,Z737⟩,⟨(R u96 Z1606 96),(R (R (R Z6119 u19 19) u71 71) u83 83),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2390 112),Z7249,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3357⟩,⟨⟨Z1116,Z5160,Z1116,Z1116⟩,⟨(R (R Z1920 u69 69) u97 97),Z6382,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R (R Z7567 u19 19) u83 83),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3614⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3882,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1350,Z5358,Z1350,Z1350⟩,⟨Z2145,(R (R Z6791 u59 59) u68 68),Z2145,Z2145⟩,Z2987⟩,⟨⟨Z590,Z4940,Z590,Z590⟩,⟨Z1510,Z5746,Z1510,Z1510⟩,⟨Z2311,(R (R (R Z7040 u19 19) u71 71) u83 83),Z2311,Z2311⟩,Z3184⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5066,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1647 96),Z6186,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z7321 u19 19) u75 75) u83 83),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3427⟩,⟨⟨Z1139,Z5201,Z1139,Z1139⟩,⟨Z1953,(R (R Z6437 u19 19) u83 83),Z1953,Z1953⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7590 u19 19) u83 83),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3668⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4761,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R (R Z1410 u75 75) u83 83),Z5394,(R (R Z1410 u75 75) u83 83),(R (R Z1410 u75 75) u83 83)⟩,⟨Z2172,(R Z6829 u68 68),Z2172,Z2172⟩,Z3038⟩,⟨⟨Z647,Z4958,Z647,Z647⟩,⟨(R u32 Z1532 32),(R (R (R Z5978 u19 19) u68 68) u83 83),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2336,(R (R Z7156 u59 59) u71 71),Z2336,Z2336⟩,(R u119 Z3254 119)⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5089,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R (R Z6241 u19 19) u75 75) u83 83),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2473 112),(R (R Z7398 u19 19) u83 83),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3456⟩,⟨⟨(R u32 Z1206 32),Z5247,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1972,Z6490,Z1972,Z1972⟩,⟨Z2780,(R (R Z7626 u19 19) u83 83),Z2780,Z2780⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3831,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1281,Z5278,Z1281,Z1281⟩,⟨(R u112 Z2058 112),Z6686,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z2892 u116 116)⟩,⟨⟨Z472,Z4905,Z472,Z472⟩,⟨(R u96 Z1457 96),Z5545,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u99 Z2223 99),(R Z6915 u59 59),(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z702,Z5004,Z702,Z702⟩,⟨(R u32 Z1578 32),Z6070,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2362 48),(R (R Z7216 u19 19) u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3325⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5140,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u99 Z1846 99),Z6338,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 Z2557 113),(R (R Z7494 u19 19) u83 83),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3534⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3870,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1333,Z5340,Z1333,Z1333⟩,⟨Z2115,(R Z6753 u68 68),Z2115,Z2115⟩,Z2965⟩,⟨⟨Z518,Z4928,Z518,Z518⟩,⟨Z1498,Z5669,Z1498,Z1498⟩,⟨(R u112 Z2279 112),(R (R Z6959 u19 19) u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3155⟩,⟨⟨Z741,Z5035,Z741,Z741⟩,⟨(R u32 Z1628 32),(R Z6138 u71 71),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2404 48),Z7256,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3378⟩,⟨⟨Z1124,Z5183,Z1124,Z1124⟩,⟨Z1925,(R (R Z6403 u19 19) u83 83),Z1925,Z1925⟩,⟨(R u119 (R u113 Z2718 113) 119),(R (R Z7573 u19 19) u83 83),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3618⟩⟩,⟨⟨⟨Z289,Z4734,Z289,Z289⟩,⟨Z1356,Z5365,Z1356,Z1356⟩,⟨Z2156,(R Z6799 u68 68),Z2156,Z2156⟩,Z2991⟩,⟨⟨(R (R Z613 u68 68) u75 75),Z4944,(R (R Z613 u68 68) u75 75),(R (R Z613 u68 68) u75 75)⟩,⟨Z1514,Z5879,Z1514,Z1514⟩,⟨Z2315,(R (R (R Z7095 u19 19) u71 71) u83 83),Z2315,Z2315⟩,Z3207⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5070,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1651 96),Z6194,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2437 112),(R (R (R Z7327 u19 19) u75 75) u83 83),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3437⟩,⟨⟨Z1143,Z5211,Z1143,Z1143⟩,⟨Z1957,(R (R (R Z6442 u19 19) u59 59) u83 83),Z1957,Z1957⟩,⟨Z2768,(R (R Z7596 u19 19) u83 83),Z2768,Z2768⟩,Z3677⟩⟩,⟨⟨⟨Z354,Z4773,Z354,Z354⟩,⟨(R u32 Z1414 32),Z5416,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2179,(R (R Z6846 u59 59) u68 68),Z2179,Z2179⟩,(R Z3049 u115 115)⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4967,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1546 96),(R Z5998 u68 68),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2340,(R Z7178 u75 75),Z2340,Z2340⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u52 Z1005 52),Z5095,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1752,(R Z6250 u75 75),Z1752,Z1752⟩,⟨(R u112 Z2477 112),(R (R Z7413 u19 19) u83 83),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3488⟩,⟨⟨(R u32 Z1221 32),Z5260,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1981,Z6530,Z1981,Z1981⟩,⟨Z2785,Z7644,Z2785,Z2785⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3848,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1302 u81 81),Z5298,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2070 112),(R Z6719 u68 68),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z481 u9 9),Z4911,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1473,Z5588,Z1473,Z1473⟩,⟨Z2242,(R Z6927 u75 75),Z2242,Z2242⟩,Z3134⟩,⟨⟨Z715,Z5013,Z715,Z715⟩,⟨(R u32 Z1582 32),Z6090,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2376 112),(R (R Z7222 u19 19) u83 83),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3331⟩,⟨⟨Z1098,Z5144,Z1098,Z1098⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z6350 u19 19) u83 83),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u52 (R u51 Z2634 51) 52),(R (R Z7500 u19 19) u83 83),(R u52 (R u51 Z2634 51) 52),(R u52 (R u51 Z2634 51) 52)⟩,Z3557⟩⟩,⟨⟨⟨Z258,Z3874,Z258,Z258⟩,⟨Z1338,Z5346,Z1338,Z1338⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z6762 u59 59) u68 68),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4932,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1502,Z5714,Z1502,Z1502⟩,⟨(R u112 Z2286 112),(R (R Z6964 u19 19) u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3163⟩,⟨⟨Z766,Z5058,Z766,Z766⟩,⟨(R u32 Z1633 32),(R (R Z6162 u59 59) u71 71),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2408 48),(R Z7285 u59 59),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3394⟩,⟨⟨Z1128,Z5193,Z1128,Z1128⟩,⟨Z1932,(R (R Z6408 u19 19) u83 83),Z1932,Z1932⟩,⟨(R u113 Z2725 113),(R (R Z7578 u19 19) u83 83),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3635⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4742,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1360,Z5373,Z1360,Z1360⟩,⟨Z2162,(R (R (R Z6807 u19 19) u68 68) u83 83),Z2162,Z2162⟩,Z2996⟩,⟨⟨Z621,Z4949,Z621,Z621⟩,⟨Z1518,Z5923,Z1518,Z1518⟩,⟨Z2327,(R (R (R Z7100 u19 19) u71 71) u83 83),Z2327,Z2327⟩,(R (R Z3233 u55 55) u59 59)⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5074,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1655 96),Z6206,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2458 48),(R Z7355 u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3445⟩,⟨⟨Z1147,Z5224,Z1147,Z1147⟩,⟨Z1962,(R (R Z6447 u19 19) u83 83),Z1962,Z1962⟩,⟨Z2772,(R (R (R Z7610 u19 19) u59 59) u83 83),Z2772,Z2772⟩,Z3697⟩⟩,⟨⟨⟨Z372,Z4779,Z372,Z372⟩,⟨(R u32 Z1425 32),Z5455,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2184,(R Z6887 u71 71),Z2184,Z2184⟩,(R Z3075 u59 59)⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4973,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1556 96),(R (R Z6022 u59 59) u68 68),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2344,Z7188,Z2344,Z2344⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R (R Z1039 u68 68) u83 83) u116 116),Z5105,(R (R (R Z1039 u68 68) u83 83) u116 116),(R (R (R Z1039 u68 68) u83 83) u116 116)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6290 u75 75),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2482 112),(R (R Z7420 u19 19) u83 83),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3496⟩,⟨⟨(R u96 Z1236 96),Z5264,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u99 Z2004 99),Z6558,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R u119 Z2827 119),(R Z7761 u59 59),(R u119 Z2827 119),(R u119 Z2827 119)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨Z153,Z3860,Z153,Z153⟩,⟨Z1307,Z5306,Z1307,Z1307⟩,⟨(R u112 Z2076 112),(R (R Z6731 u68 68) u71 71),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u113 Z2936 113)⟩,⟨⟨Z498,Z4916,Z498,Z498⟩,⟨Z1482,Z5610,Z1482,Z1482⟩,⟨(R u48 Z2254 48),(R (R Z6946 u19 19) u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3144⟩,⟨⟨Z723,Z5017,Z723,Z723⟩,⟨(R u96 Z1602 96),(R Z6110 u71 71),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2386 112),Z7228,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3339⟩,⟨⟨Z1105,Z5152,Z1105,Z1105⟩,⟨Z1900,Z6362,Z1900,Z1900⟩,⟨(R u52 (R u51 Z2638 51) 52),(R Z7529 u59 59),(R u52 (R u51 Z2638 51) 52),(R u52 (R u51 Z2638 51) 52)⟩,Z3564⟩⟩,⟨⟨⟨Z263,Z3878,Z263,Z263⟩,⟨Z1343,Z5353,Z1343,Z1343⟩,⟨Z2138,(R (R (R Z6777 u59 59) u68 68) u75 75),Z2138,Z2138⟩,Z2983⟩,⟨⟨Z565,Z4936,Z565,Z565⟩,⟨Z1506,Z5738,Z1506,Z1506⟩,⟨Z2302,(R (R Z6970 u19 19) u83 83),Z2302,Z2302⟩,Z3179⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z5062,(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨(R u96 Z1643 96),Z6178,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2429 112),(R Z7302 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3412⟩,⟨⟨Z1133,Z5197,Z1133,Z1133⟩,⟨Z1943,(R (R Z6422 u19 19) u83 83),Z1943,Z1943⟩,⟨Z2749,(R (R Z7585 u19 19) u83 83),Z2749,Z2749⟩,Z3661⟩⟩,⟨⟨⟨Z309,Z4751,Z309,Z309⟩,⟨Z1399,Z5377,Z1399,Z1399⟩,⟨Z2167,(R (R (R Z6813 u19 19) u68 68) u83 83),Z2167,Z2167⟩,Z3029⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4953,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1522 32),(R Z5962 u68 68),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2332,(R (R (R Z7106 u19 19) u71 71) u83 83),Z2332,Z2332⟩,(R u119 Z3248 119)⟩,⟨⟨Z922,Z5078,Z922,Z922⟩,⟨Z1723,Z6222,Z1723,Z1723⟩,⟨(R u48 Z2466 48),(R Z7378 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3451⟩,⟨⟨(R u119 Z1178 119),Z5236,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1968,Z6466,Z1968,Z1968⟩,⟨Z2776,(R (R (R Z7616 u19 19) u59 59) u83 83),Z2776,Z2776⟩,Z3704⟩⟩,⟨⟨⟨Z379,Z4805,Z379,Z379⟩,⟨(R u96 Z1440 96),Z5470,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2188,Z6902,Z2188,Z2188⟩,(R Z3103 u116 116)⟩,⟨⟨Z678,Z4979,Z678,Z678⟩,⟨(R u96 Z1560 96),Z6042,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2348,Z7203,Z2348,Z2348⟩,Z3317⟩,⟨⟨Z1044,Z5116,Z1044,Z1044⟩,⟨(R u99 (R u67 Z1800 67) 99),Z6302,(R u99 (R u67 Z1800 67) 99),(R u99 (R u67 Z1800 67) 99)⟩,⟨(R u113 Z2507 113),Z7450,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3522⟩,⟨⟨(R u96 Z1244 96),Z5268,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 (R u99 Z2015 99) 119),Z6610,(R u119 (R u99 Z2015 99) 119),(R u119 (R u99 Z2015 99) 119)⟩,(R u119 (R Z2835 u115 115) 119),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5274,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2045 48),(R Z6646 u59 59),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z2864 u55 55)⟩,⟨⟨Z459,Z4895,Z459,Z459⟩,⟨(R u96 Z1451 96),Z5542,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2214 u35 35) u59 59),Z6907,(R (R Z2214 u35 35) u59 59),(R (R Z2214 u35 35) u59 59)⟩,Z3115⟩,⟨⟨Z694,Z4994,Z694,Z694⟩,⟨(R u32 Z1575 32),Z6058,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2359 48),(R Z7213 u59 59),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3322⟩,⟨⟨Z1070,Z5133,Z1070,Z1070⟩,⟨(R u52 Z1837 52),Z6322,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u113 Z2554 113),(R (R Z7490 u19 19) u83 83),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3530⟩⟩,⟨⟨⟨Z160,Z3866,Z160,Z160⟩,⟨Z1327,Z5330,Z1327,Z1327⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z6746 u59 59) u68 68) u71 71),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z2958⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4925,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1488,Z5665,Z1488,Z1488⟩,⟨(R u112 Z2273 112),Z6956,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3152⟩,⟨⟨Z738,Z5029,Z738,Z738⟩,⟨(R u96 Z1607 96),(R Z6122 u71 71),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2401,Z7250,Z2401,Z2401⟩,Z3359⟩,⟨⟨Z1119,Z5167,Z1119,Z1119⟩,⟨(R (R Z1922 u69 69) u97 97),Z6398,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2712 113),(R (R Z7568 u19 19) u83 83),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3615⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3884,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1353,Z5360,Z1353,Z1353⟩,⟨Z2146,(R (R (R Z6793 u19 19) u68 68) u83 83),Z2146,Z2146⟩,Z2988⟩,⟨⟨Z591,Z4941,Z591,Z591⟩,⟨Z1511,Z5771,Z1511,Z1511⟩,⟨Z2312,(R (R (R (R Z7055 u19 19) u71 71) u75 75) u83 83),Z2312,Z2312⟩,Z3189⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5067,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1648 96),Z6188,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z7322 u19 19) u75 75) u83 83),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3432⟩,⟨⟨Z1140,Z5202,Z1140,Z1140⟩,⟨Z1954,(R (R Z6438 u19 19) u83 83),Z1954,Z1954⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7592 u19 19) u83 83),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4763,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R Z1411 u75 75) u83 83),Z5397,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨Z2176,(R Z6836 u68 68),Z2176,Z2176⟩,Z3044⟩,⟨⟨Z648,Z4960,Z648,Z648⟩,⟨(R u32 Z1533 32),(R Z5982 u68 68),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2337,(R (R Z7170 u59 59) u71 71),Z2337,Z2337⟩,(R u119 Z3255 119)⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5091,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R (R Z6242 u19 19) u75 75) u83 83),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2474 112),Z7408,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3458⟩,⟨⟨(R u32 Z1209 32),Z5253,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1974,Z6494,Z1974,Z1974⟩,⟨Z2781,(R (R (R Z7630 u19 19) u59 59) u83 83),Z2781,Z2781⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3832,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1284,Z5280,Z1284,Z1284⟩,⟨(R u112 Z2061 112),(R Z6714 u68 68),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u113 Z2921 113)⟩,⟨⟨Z473,Z4907,Z473,Z473⟩,⟨(R u96 Z1458 96),Z5546,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u99 Z2226 99),Z6916,(R u99 Z2226 99),(R u99 Z2226 99)⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z703,Z5005,Z703,Z703⟩,⟨(R u32 Z1579 32),Z6074,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2363 48),(R (R Z7217 u19 19) u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3326⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5141,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R (R Z1870 u68 68) u116 116),(R Z6342 u59 59),(R (R Z1870 u68 68) u116 116),(R (R Z1870 u68 68) u116 116)⟩,⟨(R u113 Z2558 113),(R (R Z7496 u19 19) u83 83),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3540⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3871,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1335,Z5342,Z1335,Z1335⟩,⟨Z2121,(R Z6754 u68 68),Z2121,Z2121⟩,(R (R Z2967 u50 50) u57 57)⟩,⟨⟨Z519,Z4929,Z519,Z519⟩,⟨Z1499,Z5710,Z1499,Z1499⟩,⟨(R u112 Z2280 112),(R (R Z6960 u19 19) u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3156⟩,⟨⟨Z742,Z5054,Z742,Z742⟩,⟨(R u32 Z1629 32),(R Z6142 u71 71),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2405 48),Z7271,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3384⟩,⟨⟨Z1125,Z5184,Z1125,Z1125⟩,⟨Z1929,(R (R Z6404 u19 19) u83 83),Z1929,Z1929⟩,⟨(R u119 (R u113 Z2719 113) 119),(R (R Z7575 u19 19) u83 83),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3619⟩⟩,⟨⟨⟨Z293,Z4735,Z293,Z293⟩,⟨Z1357,Z5366,Z1357,Z1357⟩,⟨Z2158,(R Z6803 u68 68),Z2158,Z2158⟩,Z2993⟩,⟨⟨(R Z614 u75 75),Z4945,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1515,(R Z5883 u71 71),Z1515,Z1515⟩,⟨Z2318,(R (R (R Z7096 u19 19) u71 71) u83 83),Z2318,Z2318⟩,Z3208⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5071,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1652 96),Z6196,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2453,(R (R (R Z7329 u19 19) u75 75) u83 83),Z2453,Z2453⟩,Z3439⟩,⟨⟨Z1144,Z5212,Z1144,Z1144⟩,⟨Z1958,(R (R (R Z6444 u19 19) u59 59) u83 83),Z1958,Z1958⟩,⟨Z2769,(R (R Z7605 u19 19) u83 83),Z2769,Z2769⟩,Z3679⟩⟩,⟨⟨⟨Z359,Z4774,Z359,Z359⟩,⟨(R u32 Z1419 32),Z5422,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2180,(R Z6847 u68 68),Z2180,Z2180⟩,(R Z3050 u115 115)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4968,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1547 96),(R Z6002 u68 68),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2341,(R Z7181 u75 75),Z2341,Z2341⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z5097,(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨Z1755,(R Z6254 u75 75),Z1755,Z1755⟩,⟨(R u112 Z2478 112),(R (R Z7415 u19 19) u83 83),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3491⟩,⟨⟨(R u96 Z1229 96),Z5261,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1992,Z6538,Z1992,Z1992⟩,⟨(R u119 Z2821 119),Z7666,(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3849,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5303,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2071 112),(R Z6721 u68 68),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u113 Z2930 113)⟩,⟨⟨(R Z483 u9 9),Z4912,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1476,Z5592,Z1476,Z1476⟩,⟨(R u48 Z2243 48),Z6932,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3138⟩,⟨⟨Z719,Z5014,Z719,Z719⟩,⟨(R u96 Z1599 96),(R Z6094 u59 59),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2377 112),(R (R Z7224 u19 19) u83 83),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3333⟩,⟨⟨Z1101,Z5145,Z1101,Z1101⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6354,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u52 (R u51 Z2635 51) 52),Z7504,(R u52 (R u51 Z2635 51) 52),(R u52 (R u51 Z2635 51) 52)⟩,Z3559⟩⟩,⟨⟨⟨Z260,Z3875,Z260,Z260⟩,⟨Z1339,Z5347,Z1339,Z1339⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z6764 u68 68) u75 75),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z2976⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4933,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1503,Z5720,Z1503,Z1503⟩,⟨(R u112 Z2287 112),(R (R Z6966 u19 19) u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3164⟩,⟨⟨(R (R Z771 u71 71) u75 75),Z5059,(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,⟨(R u32 Z1636 32),(R Z6166 u71 71),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2410 48),(R Z7290 u59 59),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3395⟩,⟨⟨Z1129,Z5194,Z1129,Z1129⟩,⟨Z1934,(R (R Z6410 u19 19) u83 83),Z1934,Z1934⟩,⟨(R u113 Z2726 113),(R (R Z7580 u19 19) u83 83),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3637⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4744,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1363,Z5374,Z1363,Z1363⟩,⟨Z2164,(R (R (R Z6808 u19 19) u68 68) u83 83),Z2164,Z2164⟩,Z2997⟩,⟨⟨Z622,Z4950,Z622,Z622⟩,⟨Z1519,Z5951,Z1519,Z1519⟩,⟨Z2328,(R (R (R Z7102 u19 19) u71 71) u83 83),Z2328,Z2328⟩,(R Z3234 u59 59)⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5075,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1656 96),Z6208,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2461 48),(R Z7357 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3446⟩,⟨⟨Z1148,Z5225,Z1148,Z1148⟩,⟨Z1963,Z6450,Z1963,Z1963⟩,⟨Z2773,(R (R Z7611 u19 19) u83 83),Z2773,Z2773⟩,Z3699⟩⟩,⟨⟨⟨Z374,Z4799,Z374,Z374⟩,⟨(R u32 Z1426 32),Z5459,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2185,(R (R (R Z6888 u19 19) u71 71) u83 83),Z2185,Z2185⟩,Z3082⟩,⟨⟨Z671,Z4974,Z671,Z671⟩,⟨(R u96 Z1557 96),(R Z6030 u71 71),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2345,(R (R Z7189 u19 19) u83 83),Z2345,Z2345⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R (R Z1040 u68 68) u83 83) u116 116),Z5106,(R (R (R Z1040 u68 68) u83 83) u116 116),(R (R (R Z1040 u68 68) u83 83) u116 116)⟩,⟨(R (R Z1763 u66 66) u97 97),Z6294,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2483 112),(R (R (R Z7421 u19 19) u59 59) u83 83),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3517⟩,⟨⟨(R u96 Z1238 96),Z5265,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2006 119),(R Z6562 u59 59),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2828 119),(R Z7817 u59 59),(R u119 Z2828 119),(R u119 Z2828 119)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨Z154,Z3861,Z154,Z154⟩,⟨Z1312,Z5317,Z1312,Z1312⟩,⟨Z2083,(R (R Z6734 u68 68) u71 71),Z2083,Z2083⟩,(R u113 Z2937 113)⟩,⟨⟨Z501,Z4921,Z501,Z501⟩,⟨Z1483,Z5611,Z1483,Z1483⟩,⟨(R u48 Z2255 48),Z6947,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3145⟩,⟨⟨Z724,Z5018,Z724,Z724⟩,⟨(R u96 Z1603 96),(R Z6114 u71 71),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2387 112),Z7230,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3341⟩,⟨⟨Z1108,Z5154,Z1108,Z1108⟩,⟨Z1905,Z6364,Z1905,Z1905⟩,⟨(R u52 Z2645 52),Z7530,(R u52 Z2645 52),(R u52 Z2645 52)⟩,Z3566⟩⟩,⟨⟨⟨Z264,Z3879,Z264,Z264⟩,⟨Z1347,Z5355,Z1347,Z1347⟩,⟨Z2139,(R (R (R Z6780 u19 19) u68 68) u83 83),Z2139,Z2139⟩,Z2984⟩,⟨⟨Z567,Z4937,Z567,Z567⟩,⟨Z1507,Z5743,Z1507,Z1507⟩,⟨Z2304,Z6994,Z2304,Z2304⟩,Z3180⟩,⟨⟨Z777,Z5063,Z777,Z777⟩,⟨(R u96 Z1644 96),Z6180,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2430 112),(R (R (R Z7307 u19 19) u75 75) u83 83),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3417⟩,⟨⟨Z1134,Z5198,Z1134,Z1134⟩,⟨Z1948,(R (R Z6429 u19 19) u83 83),Z1948,Z1948⟩,⟨Z2750,(R (R (R Z7586 u19 19) u59 59) u83 83),Z2750,Z2750⟩,Z3663⟩⟩,⟨⟨⟨Z310,Z4754,Z310,Z310⟩,⟨(R (R Z1407 u75 75) u83 83),Z5379,(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,⟨Z2169,(R (R (R Z6815 u19 19) u68 68) u83 83),Z2169,Z2169⟩,Z3031⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4955,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1523 32),(R (R Z5966 u68 68) u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2333,(R Z7130 u71 71),Z2333,Z2333⟩,(R u119 Z3251 119)⟩,⟨⟨Z924,Z5080,Z924,Z924⟩,⟨Z1730,(R Z6226 u59 59),Z1730,Z1730⟩,⟨(R u48 Z2468 48),(R Z7380 u75 75),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3452⟩,⟨⟨(R u119 Z1189 119),Z5237,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z1969,Z6474,Z1969,Z1969⟩,⟨Z2777,(R (R Z7617 u19 19) u83 83),Z2777,Z2777⟩,Z3706⟩⟩,⟨⟨⟨Z395,Z4817,Z395,Z395⟩,⟨(R u96 Z1444 96),Z5473,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2189,Z6903,Z2189,Z2189⟩,(R Z3104 u116 116)⟩,⟨⟨Z679,Z4981,Z679,Z679⟩,⟨(R u96 Z1561 96),Z6046,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2349 48),Z7204,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3318⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5122,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u99 (R u67 Z1809 67) 99),Z6306,(R u99 (R u67 Z1809 67) 99),(R u99 (R u67 Z1809 67) 99)⟩,⟨(R u113 Z2508 113),(R Z7451 u59 59),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3524⟩,⟨⟨(R u96 Z1245 96),Z5269,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u119 Z2017 119),Z6618,(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R u119 (R Z2836 u115 115) 119),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3829,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5275,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2048 48),Z6650,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u119 Z2870 119)⟩,⟨⟨Z470,Z4896,Z470,Z470⟩,⟨(R u96 Z1452 96),Z5543,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u99 Z2217 99),Z6910,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3121⟩,⟨⟨Z695,Z5002,Z695,Z695⟩,⟨(R u32 Z1576 32),Z6062,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2360 48),Z7214,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3323⟩,⟨⟨Z1077,Z5138,Z1077,Z1077⟩,⟨(R u52 Z1838 52),Z6324,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u113 Z2555 113),(R (R Z7491 u19 19) u83 83),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3531⟩⟩,⟨⟨⟨Z161,Z3868,Z161,Z161⟩,⟨Z1328,Z5332,Z1328,Z1328⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6750 u68 68),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z2959⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4926,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1489,Z5666,Z1489,Z1489⟩,⟨(R u112 Z2274 112),(R Z6957 u59 59),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3153⟩,⟨⟨Z739,Z5030,Z739,Z739⟩,⟨(R u96 Z1608 96),(R Z6126 u71 71),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2402 48),Z7254,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3372⟩,⟨⟨Z1121,Z5173,Z1121,Z1121⟩,⟨(R (R Z1923 u69 69) u97 97),Z6400,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2713 113),(R (R Z7570 u19 19) u83 83),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3616⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3885,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1354,Z5362,Z1354,Z1354⟩,⟨Z2151,(R Z6795 u68 68),Z2151,Z2151⟩,Z2989⟩,⟨⟨Z607,Z4942,Z607,Z607⟩,⟨Z1512,Z5776,Z1512,Z1512⟩,⟨Z2313,(R (R (R Z7069 u19 19) u71 71) u83 83),Z2313,Z2313⟩,Z3193⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5068,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1649 96),Z6190,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2435 112),(R (R (R Z7324 u19 19) u75 75) u83 83),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3433⟩,⟨⟨Z1141,Z5203,Z1141,Z1141⟩,⟨Z1955,(R (R Z6439 u19 19) u83 83),Z1955,Z1955⟩,⟨Z2763,(R (R Z7594 u19 19) u83 83),Z2763,Z2763⟩,Z3672⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4768,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R Z1412 u75 75) u83 83),Z5403,(R (R Z1412 u75 75) u83 83),(R (R Z1412 u75 75) u83 83)⟩,⟨Z2177,(R (R Z6837 u59 59) u68 68),Z2177,Z2177⟩,(R Z3046 u115 115)⟩,⟨⟨Z654,Z4961,Z654,Z654⟩,⟨(R u32 Z1534 32),(R Z5986 u68 68),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2338,(R (R (R Z7175 u19 19) u75 75) u83 83),Z2338,Z2338⟩,Z3260⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5092,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1749,(R (R (R Z6243 u19 19) u75 75) u83 83),Z1749,Z1749⟩,⟨(R u112 Z2475 112),(R (R Z7411 u19 19) u83 83),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3460⟩,⟨⟨(R u32 Z1215 32),Z5258,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1976,Z6502,Z1976,Z1976⟩,⟨Z2782,(R (R Z7631 u19 19) u83 83),Z2782,Z2782⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3842,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1287,Z5287,Z1287,Z1287⟩,⟨(R u112 Z2065 112),(R Z6717 u68 68),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u113 Z2924 113)⟩,⟨⟨Z475,Z4909,Z475,Z475⟩,⟨Z1466,Z5548,Z1466,Z1466⟩,⟨(R u99 Z2229 99),(R (R (R Z6919 u19 19) u75 75) u83 83),(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3132⟩,⟨⟨Z706,Z5006,Z706,Z706⟩,⟨(R u32 Z1580 32),Z6076,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2364 48),(R (R Z7219 u19 19) u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3327⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5142,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1871,Z6346,Z1871,Z1871⟩,⟨(R Z2574 u116 116),(R (R Z7498 u19 19) u83 83),(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3542⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3872,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1336,Z5344,Z1336,Z1336⟩,⟨(R Z2130 u97 97),(R Z6757 u68 68),(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R (R Z2968 u50 50) u57 57)⟩,⟨⟨Z522,Z4930,Z522,Z522⟩,⟨Z1500,Z5711,Z1500,Z1500⟩,⟨(R u112 Z2281 112),(R (R Z6961 u19 19) u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3157⟩,⟨⟨Z748,Z5055,Z748,Z748⟩,⟨(R u32 Z1631 32),(R Z6150 u71 71),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2406 48),(R Z7276 u59 59),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3385⟩,⟨⟨Z1126,Z5185,Z1126,Z1126⟩,⟨Z1930,(R (R Z6406 u19 19) u83 83),Z1930,Z1930⟩,⟨(R u119 (R u113 Z2720 113) 119),(R (R (R Z7576 u19 19) u59 59) u83 83),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4736,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1358,Z5367,Z1358,Z1358⟩,⟨Z2159,(R (R Z6804 u59 59) u68 68),Z2159,Z2159⟩,Z2994⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z4946,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨Z1516,Z5887,Z1516,Z1516⟩,⟨Z2319,(R (R (R Z7097 u19 19) u71 71) u83 83),Z2319,Z2319⟩,Z3210⟩,⟨⟨Z883,Z5072,Z883,Z883⟩,⟨(R u96 Z1653 96),Z6202,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2456 48),(R (R (R (R Z7330 u19 19) u59 59) u75 75) u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3441⟩,⟨⟨Z1145,Z5213,Z1145,Z1145⟩,⟨Z1959,(R (R Z6445 u19 19) u83 83),Z1959,Z1959⟩,⟨Z2770,(R (R Z7607 u19 19) u83 83),Z2770,Z2770⟩,Z3680⟩⟩,⟨⟨⟨Z360,Z4775,Z360,Z360⟩,⟨(R u32 Z1420 32),Z5436,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2182,(R Z6864 u68 68),Z2182,Z2182⟩,(R Z3051 u115 115)⟩,⟨⟨(R Z668 u69 69),Z4969,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1548 96),(R Z6010 u68 68),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2342,(R Z7183 u75 75),Z2342,Z2342⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R Z1037 u83 83) u116 116),Z5100,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6274 u75 75),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2480 112),(R (R Z7416 u19 19) u83 83),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3493⟩,⟨⟨(R u96 Z1232 96),Z5262,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z1999 u35 35),Z6542,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u119 Z2822 119),Z7672,(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5304,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2073 112),(R Z6724 u68 68),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z484 u9 9),Z4913,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1479,Z5601,Z1479,Z1479⟩,⟨(R u48 Z2248 48),(R (R Z6933 u19 19) u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3141⟩,⟨⟨Z720,Z5015,Z720,Z720⟩,⟨(R u96 Z1600 96),Z6098,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2378 112),(R (R (R Z7225 u19 19) u59 59) u83 83),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3335⟩,⟨⟨Z1102,Z5146,Z1102,Z1102⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6356,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u52 (R u51 Z2636 51) 52),Z7505,(R u52 (R u51 Z2636 51) 52),(R u52 (R u51 Z2636 51) 52)⟩,Z3560⟩⟩,⟨⟨⟨Z261,Z3876,Z261,Z261⟩,⟨Z1341,Z5349,Z1341,Z1341⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R (R (R Z6766 u19 19) u68 68) u75 75) u83 83),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z2978⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4934,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1504,Z5727,Z1504,Z1504⟩,⟨Z2295,(R (R Z6968 u19 19) u83 83),Z2295,Z2295⟩,Z3165⟩,⟨⟨(R (R Z772 u71 71) u75 75),Z5060,(R (R Z772 u71 71) u75 75),(R (R Z772 u71 71) u75 75)⟩,⟨(R u32 Z1638 32),Z6174,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2411 48),(R Z7292 u59 59),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3397⟩,⟨⟨Z1130,Z5195,Z1130,Z1130⟩,⟨Z1937,(R (R Z6411 u19 19) u83 83),Z1937,Z1937⟩,⟨Z2734,(R (R Z7581 u19 19) u83 83),Z2734,Z2734⟩,Z3639⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4745,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1372,Z5375,Z1372,Z1372⟩,⟨Z2165,(R (R (R Z6810 u19 19) u68 68) u83 83),Z2165,Z2165⟩,Z2998⟩,⟨⟨Z628,Z4951,Z628,Z628⟩,⟨(R u32 Z1520 32),(R Z5954 u68 68),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2329,(R (R (R Z7104 u19 19) u71 71) u83 83),Z2329,Z2329⟩,(R Z3235 u55 55)⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5076,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1658 96),Z6214,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2462 48),(R Z7359 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3447⟩,⟨⟨Z1162,Z5230,Z1162,Z1162⟩,⟨Z1966,Z6454,Z1966,Z1966⟩,⟨Z2774,(R (R Z7613 u19 19) u83 83),Z2774,Z2774⟩,Z3701⟩⟩,⟨⟨⟨Z377,Z4802,Z377,Z377⟩,⟨(R u32 Z1430 32),Z5466,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2186,(R Z6891 u71 71),Z2186,Z2186⟩,(R Z3099 u116 116)⟩,⟨⟨Z676,Z4976,Z676,Z676⟩,⟨(R u96 Z1558 96),Z6034,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2346,Z7192,Z2346,Z2346⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z1041 u68 68) u116 116),Z5107,(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R u99 Z1796 99),Z6296,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u112 Z2485 112),(R (R Z7422 u19 19) u83 83),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3519⟩,⟨⟨(R u96 Z1241 96),Z5266,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u119 (R u99 Z2009 99) 119),Z6566,(R u119 (R u99 Z2009 99) 119),(R u119 (R u99 Z2009 99) 119)⟩,⟨(R u119 Z2833 119),(R Z7825 u59 59),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨Z156,Z3863,Z156,Z156⟩,⟨Z1315,Z5319,Z1315,Z1315⟩,⟨Z2084,(R (R (R (R Z6735 u19 19) u68 68) u71 71) u83 83),Z2084,Z2084⟩,(R u113 Z2939 113)⟩,⟨⟨Z504,Z4922,Z504,Z504⟩,⟨Z1484,Z5612,Z1484,Z1484⟩,⟨(R u48 Z2260 48),Z6948,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3147⟩,⟨⟨Z735,Z5019,Z735,Z735⟩,⟨(R u96 Z1604 96),(R (R (R Z6117 u19 19) u71 71) u83 83),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2388 112),Z7238,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3351⟩,⟨⟨Z1114,Z5156,Z1114,Z1114⟩,⟨(R Z1918 u97 97),Z6370,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u52 Z2646 52),Z7551,(R u52 Z2646 52),(R u52 Z2646 52)⟩,Z3589⟩⟩,⟨⟨⟨Z265,Z3880,Z265,Z265⟩,⟨Z1348,Z5356,Z1348,Z1348⟩,⟨Z2142,(R Z6783 u68 68),Z2142,Z2142⟩,Z2985⟩,⟨⟨Z568,Z4938,Z568,Z568⟩,⟨Z1508,Z5744,Z1508,Z1508⟩,⟨Z2305,(R Z6999 u59 59),Z2305,Z2305⟩,Z3181⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5064,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1645 96),(R (R Z6182 u19 19) u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2431 112),(R Z7315 u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3420⟩,⟨⟨Z1137,Z5199,Z1137,Z1137⟩,⟨Z1950,(R (R Z6430 u19 19) u83 83),Z1950,Z1950⟩,⟨Z2754,(R (R Z7587 u19 19) u83 83),Z2754,Z2754⟩,Z3665⟩⟩,⟨⟨⟨Z320,Z4757,Z320,Z320⟩,⟨(R Z1408 u83 83),Z5380,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2170,(R (R (R (R Z6816 u19 19) u59 59) u68 68) u83 83),Z2170,Z2170⟩,Z3032⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4956,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1530 32),(R Z5970 u68 68),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2334,(R Z7134 u71 71),Z2334,Z2334⟩,(R u119 Z3252 119)⟩,⟨⟨Z927,Z5083,Z927,Z927⟩,⟨(R Z1734 u33 33),Z6230,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2471 48),(R (R Z7381 u59 59) u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3454⟩,⟨⟨(R (R Z1195 u71 71) u83 83),Z5241,(R (R Z1195 u71 71) u83 83),(R (R Z1195 u71 71) u83 83)⟩,⟨Z1970,Z6482,Z1970,Z1970⟩,⟨Z2778,(R (R Z7624 u19 19) u83 83),Z2778,Z2778⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u71 71),Z4843,(R (R Z401 u68 68) u71 71),(R (R Z401 u68 68) u71 71)⟩,⟨(R u96 Z1445 96),Z5479,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2193,(R (R Z6904 u19 19) u83 83),Z2193,Z2193⟩,Z3105⟩,⟨⟨Z680,Z4983,Z680,Z680⟩,⟨Z1572,Z6048,Z1572,Z1572⟩,⟨(R u48 Z2350 48),Z7205,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3319⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5127,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z6310,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u113 Z2515 113),(R Z7472 u59 59),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3525⟩,⟨⟨(R u96 Z1247 96),Z5270,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 (R u99 Z2020 99) 119),(R Z6622 u59 59),(R u119 (R u99 Z2020 99) 119),(R u119 (R u99 Z2020 99) 119)⟩,(R u119 (R Z2838 u115 115) 119),Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5277,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2050 48),Z6678,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u119 Z2876 119)⟩,⟨⟨Z471,Z4904,Z471,Z471⟩,⟨(R u96 Z1456 96),Z5544,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2218,Z6914,Z2218,Z2218⟩,(R (R Z3126 u53 53) u57 57)⟩,⟨⟨Z697,Z5003,Z697,Z697⟩,⟨(R u32 Z1577 32),Z6064,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2361 48),(R (R Z7215 u19 19) u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3324⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5139,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u99 Z1845 99),Z6330,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2556 113),(R (R Z7493 u19 19) u83 83),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3533⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3869,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1330,Z5334,Z1330,Z1330⟩,⟨Z2110,(R (R (R Z6751 u19 19) u68 68) u83 83),Z2110,Z2110⟩,Z2962⟩,⟨⟨(R Z511 u66 66),Z4927,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1497,Z5667,Z1497,Z1497⟩,⟨(R u112 Z2275 112),Z6958,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3154⟩,⟨⟨Z740,Z5031,Z740,Z740⟩,⟨(R u32 Z1627 32),(R Z6130 u71 71),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2403 48),(R Z7255 u59 59),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3375⟩,⟨⟨Z1122,Z5178,Z1122,Z1122⟩,⟨Z1924,(R (R Z6402 u19 19) u83 83),Z1924,Z1924⟩,⟨(R u113 Z2714 113),(R (R Z7571 u19 19) u83 83),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3617⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3886,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1355,Z5363,Z1355,Z1355⟩,⟨Z2154,(R Z6796 u68 68),Z2154,Z2154⟩,Z2990⟩,⟨⟨(R (R Z612 u68 68) u75 75),Z4943,(R (R Z612 u68 68) u75 75),(R (R Z612 u68 68) u75 75)⟩,⟨Z1513,Z5787,Z1513,Z1513⟩,⟨Z2314,(R (R (R Z7082 u19 19) u71 71) u83 83),Z2314,Z2314⟩,Z3206⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5069,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1650 96),Z6192,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2436 112),(R (R (R Z7325 u19 19) u75 75) u83 83),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3434⟩,⟨⟨Z1142,Z5205,Z1142,Z1142⟩,⟨Z1956,(R (R (R Z6441 u19 19) u59 59) u83 83),Z1956,Z1956⟩,⟨Z2764,(R (R (R Z7595 u19 19) u59 59) u83 83),Z2764,Z2764⟩,Z3675⟩⟩,⟨⟨⟨Z353,Z4769,Z353,Z353⟩,⟨Z1413,Z5405,Z1413,Z1413⟩,⟨Z2178,(R Z6843 u68 68),Z2178,Z2178⟩,(R Z3047 u115 115)⟩,⟨⟨Z660,Z4966,Z660,Z660⟩,⟨(R u32 Z1535 32),(R Z5990 u68 68),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2339,(R Z7176 u75 75),Z2339,Z2339⟩,Z3264⟩,⟨⟨Z989,Z5093,Z989,Z989⟩,⟨Z1750,(R Z6246 u75 75),Z1750,Z1750⟩,⟨(R u112 Z2476 112),(R (R Z7412 u19 19) u83 83),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3465⟩,⟨⟨(R u32 Z1218 32),Z5259,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1977,Z6506,Z1977,Z1977⟩,⟨Z2783,(R (R (R Z7632 u19 19) u59 59) u83 83),Z2783,Z2783⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3847,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5293,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2067 112),(R (R (R Z6718 u19 19) u68 68) u83 83),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z480 u9 9),Z4910,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1472,Z5549,Z1472,Z1472⟩,⟨(R Z2238 u75 75),(R Z6922 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3133⟩,⟨⟨Z714,Z5007,Z714,Z714⟩,⟨(R u32 Z1581 32),Z6082,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2375 112),(R (R Z7220 u19 19) u83 83),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3328⟩,⟨⟨Z1095,Z5143,Z1095,Z1095⟩,⟨Z1873,(R (R Z6349 u19 19) u83 83),Z1873,Z1873⟩,⟨(R u52 (R u51 Z2633 51) 52),(R (R (R Z7499 u19 19) u59 59) u83 83),(R u52 (R u51 Z2633 51) 52),(R u52 (R u51 Z2633 51) 52)⟩,Z3555⟩⟩,⟨⟨⟨Z247,Z3873,Z247,Z247⟩,⟨Z1337,Z5345,Z1337,Z1337⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6761 u68 68),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨Z531,Z4931,Z531,Z531⟩,⟨Z1501,Z5712,Z1501,Z1501⟩,⟨(R u112 Z2285 112),(R (R Z6963 u19 19) u83 83),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3158⟩,⟨⟨Z749,Z5057,Z749,Z749⟩,⟨(R u32 Z1632 32),(R Z6158 u71 71),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2407 48),Z7277,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3392⟩,⟨⟨Z1127,Z5186,Z1127,Z1127⟩,⟨Z1931,(R (R Z6407 u19 19) u83 83),Z1931,Z1931⟩,⟨(R u113 Z2724 113),(R (R Z7577 u19 19) u83 83),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4739,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1359,Z5368,Z1359,Z1359⟩,⟨Z2161,(R (R (R Z6806 u19 19) u68 68) u83 83),Z2161,Z2161⟩,Z2995⟩,⟨⟨Z618,Z4947,Z618,Z618⟩,⟨Z1517,Z5907,Z1517,Z1517⟩,⟨Z2326,(R (R (R Z7099 u19 19) u71 71) u83 83),Z2326,Z2326⟩,Z3211⟩,⟨⟨Z900,Z5073,Z900,Z900⟩,⟨(R u96 Z1654 96),Z6204,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2457 48),(R (R (R Z7331 u19 19) u75 75) u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3443⟩,⟨⟨Z1146,Z5217,Z1146,Z1146⟩,⟨Z1960,(R (R Z6446 u19 19) u83 83),Z1960,Z1960⟩,⟨Z2771,(R (R Z7609 u19 19) u83 83),Z2771,Z2771⟩,Z3684⟩⟩,⟨⟨⟨Z366,Z4778,Z366,Z366⟩,⟨(R u32 Z1424 32),Z5454,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2183,(R (R Z6867 u59 59) u68 68),Z2183,Z2183⟩,Z3052⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4971,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1549 96),(R Z6018 u68 68),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2343,(R Z7185 u75 75),Z2343,Z2343⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R (R Z1038 u68 68) u83 83) u116 116),Z5104,(R (R (R Z1038 u68 68) u83 83) u116 116),(R (R (R Z1038 u68 68) u83 83) u116 116)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6282 u75 75),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2481 112),(R (R Z7418 u19 19) u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3495⟩,⟨⟨(R u96 Z1235 96),Z5263,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2002 u35 35) u55 55),Z6550,(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨(R u119 Z2823 119),(R Z7752 u59 59),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨Z152,Z3859,Z152,Z152⟩,⟨(R (R Z1306 u73 73) u81 81),Z5305,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2074 112),(R (R Z6729 u59 59) u68 68),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u113 Z2934 113)⟩,⟨⟨Z497,Z4915,Z497,Z497⟩,⟨Z1480,Z5603,Z1480,Z1480⟩,⟨(R u48 Z2249 48),Z6936,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3143⟩,⟨⟨Z721,Z5016,Z721,Z721⟩,⟨(R u96 Z1601 96),(R Z6102 u71 71),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2385 112),(R (R Z7226 u19 19) u83 83),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3337⟩,⟨⟨Z1103,Z5147,Z1103,Z1103⟩,⟨Z1899,Z6358,Z1899,Z1899⟩,⟨(R u52 (R u51 Z2637 51) 52),Z7511,(R u52 (R u51 Z2637 51) 52),(R u52 (R u51 Z2637 51) 52)⟩,Z3561⟩⟩,⟨⟨⟨Z262,Z3877,Z262,Z262⟩,⟨Z1342,Z5351,Z1342,Z1342⟩,⟨Z2136,(R (R Z6769 u68 68) u75 75),Z2136,Z2136⟩,Z2982⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4935,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1505,Z5733,Z1505,Z1505⟩,⟨Z2300,(R (R (R Z6969 u19 19) u59 59) u83 83),Z2300,Z2300⟩,Z3167⟩,⟨⟨(R Z774 u71 71),Z5061,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u32 Z1642 32),Z6176,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2428 112),(R (R (R Z7294 u19 19) u75 75) u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3399⟩,⟨⟨Z1131,Z5196,Z1131,Z1131⟩,⟨Z1942,(R (R Z6418 u19 19) u83 83),Z1942,Z1942⟩,⟨Z2748,(R (R Z7583 u19 19) u83 83),Z2748,Z2748⟩,Z3641⟩⟩,⟨⟨⟨Z308,Z4746,Z308,Z308⟩,⟨Z1390,Z5376,Z1390,Z1390⟩,⟨Z2166,(R (R (R Z6811 u19 19) u68 68) u83 83),Z2166,Z2166⟩,Z3026⟩,⟨⟨Z634,Z4952,Z634,Z634⟩,⟨(R u32 Z1521 32),(R (R Z5958 u68 68) u71 71),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2330,(R (R (R (R Z7105 u19 19) u59 59) u71 71) u83 83),Z2330,Z2330⟩,(R (R Z3236 u55 55) u59 59)⟩,⟨⟨Z920,Z5077,Z920,Z920⟩,⟨Z1712,Z6216,Z1712,Z1712⟩,⟨(R u48 Z2463 48),(R (R Z7360 u59 59) u75 75),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3449⟩,⟨⟨(R (R Z1173 u19 19) u55 55),Z5235,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨Z1967,Z6462,Z1967,Z1967⟩,⟨Z2775,(R (R Z7615 u19 19) u83 83),Z2775,Z2775⟩,Z3703⟩⟩,⟨⟨⟨Z378,Z4804,Z378,Z378⟩,⟨(R u32 Z1432 32),Z5467,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2187,(R Z6901 u75 75),Z2187,Z2187⟩,Z3101⟩,⟨⟨Z677,Z4978,Z677,Z677⟩,⟨(R u96 Z1559 96),Z6036,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2347,(R (R Z7202 u19 19) u83 83),Z2347,Z2347⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z1042,Z5110,Z1042,Z1042⟩,⟨(R u99 (R u67 Z1798 67) 99),(R (R Z6298 u19 19) u83 83),(R u99 (R u67 Z1798 67) 99),(R u99 (R u67 Z1798 67) 99)⟩,⟨(R u112 Z2487 112),Z7446,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3521⟩,⟨⟨(R u96 Z1242 96),Z5267,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u99 Z2014 99),Z6602,(R u99 Z2014 99),(R u99 Z2014 99)⟩,(R u119 (R Z2834 u115 115) 119),Z3762⟩⟩⟩,⟨⟨⟨⟨Z158,Z3864,Z158,Z158⟩,⟨Z1316,Z5327,Z1316,Z1316⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6738 u68 68) u71 71),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z2942⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4923,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1485,Z5653,Z1485,Z1485⟩,⟨(R u48 Z2261 48),Z6949,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3150⟩,⟨⟨Z736,Z5020,Z736,Z736⟩,⟨(R u96 Z1605 96),(R (R (R Z6118 u19 19) u71 71) u83 83),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2389 112),Z7240,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3352⟩,⟨⟨Z1115,Z5157,Z1115,Z1115⟩,⟨(R (R Z1919 u69 69) u97 97),Z6374,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u52 Z2648 52),(R Z7566 u59 59),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3613⟩⟩,⟨⟨⟨Z267,Z3881,Z267,Z267⟩,⟨Z1349,Z5357,Z1349,Z1349⟩,⟨Z2144,(R Z6786 u68 68),Z2144,Z2144⟩,Z2986⟩,⟨⟨Z588,Z4939,Z588,Z588⟩,⟨Z1509,Z5745,Z1509,Z1509⟩,⟨Z2310,(R Z7039 u71 71),Z2310,Z2310⟩,Z3182⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5065,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1646 96),(R (R Z6184 u19 19) u83 83),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z7320 u19 19) u75 75) u83 83),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3424⟩,⟨⟨Z1138,Z5200,Z1138,Z1138⟩,⟨Z1951,(R (R Z6431 u19 19) u83 83),Z1951,Z1951⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z7589 u19 19) u83 83),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3666⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4760,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1409 u75 75),Z5390,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2171,(R (R (R Z6817 u19 19) u68 68) u83 83),Z2171,Z2171⟩,Z3035⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4957,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1531 32),(R Z5974 u68 68),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2335,(R (R Z7135 u59 59) u71 71),Z2335,Z2335⟩,Z3253⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5087,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6238 u75 75),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2472 112),(R Z7389 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3455⟩,⟨⟨(R u32 Z1203 32),Z5242,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1971,(R Z6486 u59 59),Z1971,Z1971⟩,⟨Z2779,(R (R (R Z7625 u19 19) u59 59) u83 83),Z2779,Z2779⟩,Z3710⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4854,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u96 Z1446 96),Z5511,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2202,Z6905,Z2202,Z2202⟩,Z3108⟩,⟨⟨Z692,Z4985,Z692,Z692⟩,⟨(R u32 Z1573 32),(R (R Z6050 u19 19) u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2351 48),Z7208,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3320⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5128,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1818,Z6312,Z1818,Z1818⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z7486 u59 59),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3527⟩,⟨⟨Z1254,Z5271,Z1254,Z1254⟩,⟨(R u48 Z2032 48),Z6626,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u119 (R Z2839 u115 115) 119),Z3813⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32803 ok32803)
