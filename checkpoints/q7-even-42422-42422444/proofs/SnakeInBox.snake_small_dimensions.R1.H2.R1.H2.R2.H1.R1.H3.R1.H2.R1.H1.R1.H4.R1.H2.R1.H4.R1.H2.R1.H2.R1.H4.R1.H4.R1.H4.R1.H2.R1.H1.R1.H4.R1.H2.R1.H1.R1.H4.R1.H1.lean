import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s35682 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424585) (lf 8560235117180634153034) (lf 57349)) (node (lf 8560118009301034123428) (lf 9298077839840896450600) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027399367) (lf 725164212468531222) (lf 14027399367) (lf 14027399367)) (node (lf 66527500509225) (lf 8781596016378737475604) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112161730035856) (lf 878304192522305566) (lf 112161730035856) (lf 112161730035856)) (node (lf 131404458745999) (lf 9371864819434403758126) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781587041621250719886) (lf 891803996489564198) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507191861423) (lf 6125057707475405668378) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 100615582834823) (lf 9371765728147973521432) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416639129) (lf 9150666026733141884986) (lf 12416639129) (lf 12416639129)) (node (lf 999917328870719638) (lf 1157555960211685458) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 69827377979451) (lf 882795694837497892) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 87421577519247) (lf 8855220868584682405918) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564849) (lf 9298239994716249522262) (lf 1564849) (lf 1564849)) (node (lf 6375989279) (lf 8707754993589701623822) (lf 6375989279) (lf 6375989279)) (node (lf 3211543) (lf 1044926381203193894) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1171591) (lf 3440993) (lf 1044950570190569554) (lf 1171591)) (node (lf 1053944579064422538) (lf 7600842279266732589100) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 120410416439435) (lf 1157554856673509398) (lf 120410416439435) (lf 120410416439435)) (node (lf 9150666052578913616040) (lf 6272631657866327261206) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113810124955783) (lf 1144046259834699888) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879702697) (lf 9372026949020989390894) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 891806195512819754) (lf 16174948557) (lf 16174948557)) (node (lf 62129722695761) (lf 7305676349792728727578) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12416393367) (lf 8855148809891132719132) (lf 12416393367) (lf 12416393367)) (node (lf 4094124085) (lf 9371909869724328706120) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 141303217078382) (lf 16711884953) (lf 16711884953)) (node (lf 16980484285) (lf 945846089620799524) (lf 16980484285) (lf 16980484285))) (node (node (lf 1351717) (lf 9150422816960100646942) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 141303216980001) (lf 1663171) (lf 1663171)) (node (lf 729169) (lf 1044913187063660558) (lf 729169) (lf 729169)) (node (lf 3490077) (lf 909820591136653354) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11342651537) (lf 3441009) (lf 11342651537) (lf 11342651537)) (node (lf 11879686309) (lf 8855355984270085161004) (lf 11879686309) (lf 11879686309)) (node (lf 13758980293) (lf 1157533966220705818) (lf 13758980293) (lf 13758980293)) (node (lf 1639378441399271468) (lf 747680009703178262) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 11879456911) (lf 8855148803294062952464) (lf 11879456911) (lf 11879456911)) (node (lf 12416622757) (lf 9150512902146787754038) (lf 12416622757) (lf 12416622757)) (node (lf 12544200349672429617172) (lf 1157533969039278148) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1007735) (lf 909811795312066586) (lf 1007735) (lf 1007735))) (node (node (lf 102814874558603) (lf 7822257242551085383708) (lf 102814874558603) (lf 102814874558603)) (node (lf 16980091061) (lf 9298140910026889052236) (lf 16980091061) (lf 16980091061)) (node (lf 999920078253867210) (lf 693632416128122894) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2105599) (lf 8560054953404329705510) (lf 2105599) (lf 2105599))) (node (node (lf 1368103) (lf 8043735266125826129950) (lf 1368103) (lf 1368103)) (node (lf 1026937276696404162) (lf 1157533965415399438) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1777825) (lf 7453223277486374420500) (lf 1777825) (lf 1777825)) (node (lf 3506473) (lf 7748542345840383574084) (lf 3506473) (lf 3506473)))) (node (node (node (lf 11476885643) (lf 3391869) (lf 11476885643) (lf 11476885643)) (node (lf 61026049777679) (lf 7896026214343152943150) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197523471) (lf 1157533966891794468) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007368015970476) (lf 7748542320551616135190) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 98966516727957) (lf 9371864802941729341456) (lf 98966516727957) (lf 98966516727957)) (node (lf 12416639143) (lf 8855355991966666555450) (lf 12416639143) (lf 12416639143)) (node (lf 65426781003847) (lf 1157555959406379078) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827109511223) (lf 7453232293481722200100) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10537361557) (lf 9372026939125384740892) (lf 10537361557) (lf 10537361557)) (node (lf 12819325087) (lf 9371927887421373104206) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 8781397854696597929998) (lf 14832853197) (lf 14832853197)) (node (lf 3416479) (lf 8781541983078813581350) (lf 3416479) (lf 3416479))) (node (node (lf 57727112241189) (lf 9371729708147047514152) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466157489772093634) (lf 747686058761961492) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906676933) (lf 7453367392674450538516) (lf 15906676933) (lf 15906676933)) (node (lf 3440961) (lf 107760327770180) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597579) (lf 3195211) (lf 945866980610162762) (lf 1597579)) (node (lf 163830319906859) (lf 9150512894450206359592) (lf 163830319906859) (lf 163830319906859)) (node (lf 14027399365) (lf 1157516373765963798) (lf 14027399365) (lf 14027399365)) (node (lf 128108608430249) (lf 1044916485598543892) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 43433863553039) (lf 981891933230809140) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959783715651726) (lf 9150512897748741242926) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7583965263) (lf 945847192018108454) (lf 7583965263) (lf 7583965263)) (node (lf 131407143362735) (lf 7748371185964799000602) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 118209782210711) (lf 9372026936926361485336) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622837) (lf 7600977402648716738632) (lf 16711622837) (lf 16711622837)) (node (lf 8120901705) (lf 141301338030162) (lf 8120901705) (lf 8120901705)) (node (lf 8523833435) (lf 8781541981979301953572) (lf 8523833435) (lf 8523833435))) (node (node (lf 8191210140627843104918) (lf 6862999530218191224862) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548465) (lf 9150666044325327929434) (lf 1548465) (lf 1548465)) (node (lf 17114587355) (lf 7748542316153569624078) (lf 17114587355) (lf 17114587355)) (node (lf 3375385) (lf 1071947978699030566) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134610055) (lf 3539297) (lf 1062964968968519762) (lf 10134610055)) (node (lf 59926403964965) (lf 7896026213243641315372) (lf 59926403964965) (lf 59926403964965)) (node (lf 8634058123378647646346) (lf 141297311465494) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943819) (lf 8560027923010472411158) (lf 16040943819) (lf 16040943819))) (node (node (lf 7600770206283894702214) (lf 5829873768000938803216) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879686289) (lf 9371765743541136310324) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 945849391041364010) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991730552880) (lf 765696606967513114) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7969822190145161576596) (lf 8043537106642709839900) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4094074925) (lf 9298276015816687157320) (lf 4094074925) (lf 4094074925)) (node (lf 51133398212635) (lf 7231790287708884205582) (lf 51133398212635) (lf 51133398212635)) (node (lf 115457138711704186634747998) (lf 1044925281423130660) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1315075283132653572) (lf 8043681222930297585694) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 42336097181701) (lf 725162012908371982) (lf 42336097181701) (lf 42336097181701)) (node (lf 106390194915959185433296928) (lf 1071934784827932686) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195173) (lf 945849388424118314) (lf 3195173) (lf 3195173)))) (node (node (node (lf 92369178460294) (lf 3252619) (lf 92369178460294) (lf 92369178460294)) (node (lf 130304812884133) (lf 9298086849239174463532) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 1157554856941944858) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639725) (lf 765694407944257558) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14027202705) (lf 9150341744470226436112) (lf 14027202705) (lf 14027202705)) (node (lf 12685058197) (lf 8855401025763917086774) (lf 12685058197) (lf 12685058197)) (node (lf 121510330785989) (lf 1157552660737228868) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980582581) (lf 8707908122574102265882) (lf 16980582581) (lf 16980582581))) (node (node (lf 120409073868939) (lf 9297996768450533867548) (lf 120409073868939) (lf 120409073868939)) (node (lf 4228341815) (lf 9372026965513663807564) (lf 4228341815) (lf 4228341815)) (node (lf 990912328639266970) (lf 7453223274187839537166) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162371) (lf 765703204305715238) (lf 3162371) (lf 3162371))) (node (node (lf 1324087980348203014) (lf 9298140884738121613342) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1468220762757857351) (lf 1157540562485264398) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1892581) (lf 738671710936793108) (lf 1892581) (lf 1892581)) (node (lf 3260715) (lf 8560235113882099269700) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11611021451) (lf 3506557) (lf 11611021451) (lf 11611021451)) (node (lf 131403519221931) (lf 7600896323561772761134) (lf 131403519221931) (lf 131403519221931)) (node (lf 131405666967751) (lf 1157552658589745188) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826572574799) (lf 8707809041183276679190) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 116560313417877) (lf 9150512881256066826256) (lf 116560313417877) (lf 116560313417877)) (node (lf 12819292311) (lf 8043708259921224646714) (lf 12819292311) (lf 12819292311)) (node (lf 65426780905495) (lf 141300532723782) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986667575) (lf 7231889378995314442276) (lf 7986667575) (lf 7986667575))) (node (node (lf 8117414157133615939732) (lf 9150341752166807830558) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 17114325175) (lf 9298276019115222040654) (lf 17114325175) (lf 17114325175)) (node (lf 16980353237) (lf 7748398200965493506062) (lf 16980353237) (lf 16980353237)) (node (lf 3547567) (lf 8707773021182350671910) (lf 3547567) (lf 3547567))) (node (node (lf 97318121824421) (lf 9150404808059149271080) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466157489704943750) (lf 882794047583322132) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369543845) (lf 8781532965983954173972) (lf 15369543845) (lf 15369543845)) (node (lf 3547567) (lf 945864781318471750) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 4630814725) (lf 3342667) (lf 1044946172412493898) (lf 4630814725)) (node (lf 129205167038635) (lf 9371909852132142661672) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 891801246972297238) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 1071938083362816020) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9961593097067841052678) (lf 1144026468625399884) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 7583703087) (lf 8855401021365870575662) (lf 7583703087) (lf 7583703087)) (node (lf 7583965257) (lf 1071947981584711718) (lf 7583965257) (lf 7583965257)) (node (lf 8855513644349823500462) (lf 738675009471676442) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 963870386419859607) (lf 6641539521041959993372) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 11584834534455803985946) (lf 9371864833728054919240) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14564384969) (lf 127554154348648) (lf 14564384969) (lf 14564384969)) (node (lf 13946306041455445753914) (lf 8560199067492894195748) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 270367) (lf 9150404802561591132190) (lf 270367) (lf 270367)) (node (lf 1515681) (lf 9298276037806919712880) (lf 1515681) (lf 1515681)) (node (lf 14967038111) (lf 909805198242299918) (lf 14967038111) (lf 14967038111)) (node (lf 3490073) (lf 8781532978078582079530) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 1062977063327989864) (lf 13355901063)) (node (lf 97318390292645) (lf 9371783753541599313964) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162629) (lf 1157515274522755098) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 738672810448420886) (lf 1941613) (lf 1941613))) (node (node (lf 7600842271574514024582) (lf 8043483056850111528976) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16174686353) (lf 9298239976024551850036) (lf 16174686353) (lf 16174686353)) (node (lf 120410953392339) (lf 1157554858015686698) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192074449) (lf 882790197279359002) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 50031738724379) (lf 7600842270470639566876) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107757) (lf 9298086866831360507980) (lf 8389107757) (lf 8389107757)) (node (lf 50033349713947) (lf 6051207674188580175886) (lf 50033349713947) (lf 50033349713947)) (node (lf 140754603065534) (lf 1062939680201080868) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 125905692598437) (lf 9298077834343338311710) (lf 125905692598437) (lf 125905692598437)) (node (lf 1459212463857246212) (lf 738678859104550926) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 2105567) (lf 675621315885056020) (lf 2105567) (lf 2105567)) (node (lf 3162407) (lf 1062942978467528746) (lf 3162407) (lf 3162407)))) (node (node (node (lf 109962438312080) (lf 3449251) (lf 109962438312080) (lf 109962438312080)) (node (lf 1433647) (lf 9298140892434703007788) (lf 1433647) (lf 1433647)) (node (lf 15906611405) (lf 88521021800474) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091565) (lf 8781532967083465801750) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46731190542357) (lf 8855220860888101011472) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482901) (lf 9371927874227233570870) (lf 1482901) (lf 1482901)) (node (lf 14295916693) (lf 107762945048644) (lf 14295916693) (lf 14295916693)) (node (lf 138555109966036) (lf 1062934182374506522) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 981886983818403978) (lf 9371864809538799108124) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4228309039) (lf 8043744299713359953998) (lf 4228309039) (lf 4228309039)) (node (lf 8389369947) (lf 8781388847497343172622) (lf 8389369947) (lf 8389369947)) (node (lf 3227907) (lf 8707745999584586399782) (lf 3227907) (lf 3227907))) (node (node (lf 127004935774343) (lf 9372026940224896368670) (lf 127004935774343) (lf 127004935774343)) (node (lf 118211393167559) (lf 1157555955648282638) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892547) (lf 8707610881700160389140) (lf 1892547) (lf 1892547)) (node (lf 3457325) (lf 8781695121958818873412) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13758734475) (lf 3408255) (lf 13758734475) (lf 13758734475)) (node (lf 105015105904807) (lf 9371783754641110941742) (lf 105015105904807) (lf 105015105904807)) (node (lf 131406606491851) (lf 90170758971428) (lf 131406606491851) (lf 131406606491851)) (node (lf 1648386740367253582) (lf 8707908120375079010326) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 47830836387863) (lf 5829873772398985314328) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655833) (lf 8043735281518988918842) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631495) (lf 1157554860163170378) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872528070709319761976) (lf 8707628904894762926116) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 52228882915351) (lf 8855211861385427648542) (lf 52228882915351) (lf 52228882915351)) (node (lf 516145) (lf 9372026969911710318676) (lf 516145) (lf 516145)) (node (lf 16980353181) (lf 7453367389375915655182) (lf 16980353181) (lf 16980353181)) (node (lf 3293455) (lf 8560235097389424853030) (lf 3293455) (lf 3293455))) (node (node (lf 128104984289447) (lf 8855274917277769089064) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259987013) (lf 909815645347594260) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 8781541973183208931348) (lf 16040911047) (lf 16040911047)) (node (lf 3293509) (lf 1044943973120802886) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 4764852231) (lf 3391829) (lf 1071967770176766026) (lf 4764852231)) (node (lf 129205167022219) (lf 9298275998224501112872) (lf 129205167022219) (lf 129205167022219)) (node (lf 181425459019851) (lf 1157540563022135318) (lf 181425459019851) (lf 181425459019851)) (node (lf 9150666052579048063144) (lf 7305604289999667413014) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 113809185431687) (lf 981902379597906006) (lf 113809185431687) (lf 113809185431687)) (node (lf 3288670225) (lf 9298140893534214635566) (lf 3288670225) (lf 3288670225)) (node (lf 14027448521) (lf 91270270631974) (lf 14027448521) (lf 14027448521)) (node (lf 1974385) (lf 8707610884998695272474) (lf 1974385) (lf 1974385))) (node (node (lf 84628054252200188107210772) (lf 7600770212876601507868) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325099) (lf 8043744296414825070664) (lf 12819325099) (lf 12819325099)) (node (lf 16711885013) (lf 129753177604204) (lf 16711885013) (lf 16711885013)) (node (lf 14020102025499227422780) (lf 909817292870205476) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1319071) (lf 7600896314765679738910) (lf 1319071) (lf 1319071)) (node (lf 2105505) (lf 91270270689318) (lf 2105505) (lf 2105505)) (node (lf 778333) (lf 945833994992893966) (lf 778333) (lf 778333)) (node (lf 3277083) (lf 7748524317148222898218) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13490069639) (lf 3285391) (lf 127551537070184) (lf 13490069639)) (node (lf 130303739125925) (lf 9298059827641410191404) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082885) (lf 1157518573057687578) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 7453232285785140805654) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1225023082331373585) (lf 6862900443329807499280) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 1523892) (lf 9150485880549023481910) (lf 1523892) (lf 1523892)) (node (lf 1744981) (lf 141298653642794) (lf 1744981) (lf 1744981)) (node (lf 9445818464107210014896) (lf 8781541976481743814682) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1270064576834273307) (lf 8043591149838238384156) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12685107357) (lf 9298122895628379537484) (lf 12685107357) (lf 12685107357)) (node (lf 121510733439131) (lf 675618017618608142) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056895) (lf 7231889380094826070054) (lf 1056895) (lf 1056895))) (node (node (lf 1026919682631073957) (lf 8855364983772758523934) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125908377247941) (lf 1157518572252381198) (lf 125908377247941) (lf 125908377247941)) (node (lf 2105565) (lf 693635714394570772) (lf 2105565) (lf 2105565)) (node (lf 3309863) (lf 93466676609066) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1663115) (lf 3187075) (lf 1663115) (lf 1663115)) (node (lf 25841409253391) (lf 9298276000423524368428) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197556295) (lf 765702107411333156) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127393965) (lf 8560181045397803286550) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516339658901) (lf 9150404794865009737744) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148056213) (lf 9372080996614564446262) (lf 12148056213) (lf 12148056213)) (node (lf 1761367) (lf 1157540566243360838) (lf 1761367) (lf 1761367)) (node (lf 138553767657652) (lf 84670583586842) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 51129237069845) (lf 8855419025868775440412) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341871) (lf 9371909873022863589454) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 7305658328797149446158) (lf 8389369933) (lf 8389369933)) (node (lf 3293443) (lf 7453376409769309945894) (lf 3293443) (lf 3293443))) (node (node (lf 1035927981128999046) (lf 7600842277067709333544) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 118210990497927) (lf 141296774627342) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908965) (lf 7748398204264028389396) (lf 1908965) (lf 1908965)) (node (lf 3359035) (lf 1062957272118689860) (lf 3359035) (lf 3359035)))) (node (node (node (lf 94568470151306) (lf 3539327) (lf 94568470151306) (lf 94568470151306)) (node (lf 131404458746027) (lf 9150485876150976970798) (lf 131404458746027) (lf 131404458746027)) (node (lf 131405532684431) (lf 765703206922960934) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192058063) (lf 1062931983619686422) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10256777031044749778950) (lf 6862900447727854010392) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8120639529) (lf 8855419042361449857082) (lf 8120639529) (lf 8120639529)) (node (lf 8191327264458147414166) (lf 111061479931978) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136904835801273) (lf 7305793448880598712356) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 34636696838159) (lf 7379481342685233922078) (lf 34636696838159) (lf 34636696838159)) (node (lf 1056825) (lf 9150566962934502342742) (lf 1056825) (lf 1056825)) (node (lf 6376087583) (lf 8781532962685419290638) (lf 6376087583) (lf 6376087583)) (node (lf 3457297) (lf 945847189400862758) (lf 3457297) (lf 3457297))) (node (node (lf 12416524453) (lf 7896107275837910876200) (lf 12416524453) (lf 12416524453)) (node (lf 119310502125765) (lf 1157554856539291668) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908841) (lf 909808496508747796) (lf 1908841) (lf 1908841)) (node (lf 3227975) (lf 1062958371898753094) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 17314136068) (lf 3457353) (lf 8707809069770579001418) (lf 17314136068)) (node (lf 1400875) (lf 9371864816135868874792) (lf 1400875) (lf 1400875)) (node (lf 128107668906183) (lf 1157509776696098838) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621361844068098088) (lf 945837293527777300) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 1171471) (lf 981891931754414110) (lf 1171471) (lf 1171471)) (node (lf 7010555477762724118670) (lf 7896134300734210031662) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781650092566125297806) (lf 1157533967026012198) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773485263) (lf 6272631660065350516762) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 118209782161559) (lf 8043618169236979400728) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622839) (lf 9298239979323086733370) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 115459526410322) (lf 8120901719) (lf 8120901719)) (node (lf 8389615707) (lf 882795695105933348) (lf 8389615707) (lf 8389615707))) (node (node (lf 105014032031887) (lf 9150368773764572102686) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564833) (lf 9372026971011221946454) (lf 1564833) (lf 1564833)) (node (lf 8523603999) (lf 8781541969884674048014) (lf 8523603999) (lf 8523603999)) (node (lf 3227927) (lf 8781713119864653971494) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1237127) (lf 3473761) (lf 1044950570459005010) (lf 1237127)) (node (lf 1417261) (lf 8855220876281263800364) (lf 1417261) (lf 1417261)) (node (lf 129207314768011) (lf 1071945232067444758) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040960235) (lf 7231862349700968775702) (lf 16040960235) (lf 16040960235))) (node (node (lf 113811198697607) (lf 1135043458626453624) (lf 113811198697607) (lf 113811198697607)) (node (lf 11879702673) (lf 9298276001523035996206) (lf 11879702673) (lf 11879702673)) (node (lf 16174948553) (lf 1157533967294447658) (lf 16174948553) (lf 16174948553)) (node (lf 62129722695729) (lf 7748398207562563272730) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14563877015) (lf 9150296715071022415900) (lf 14563877015) (lf 14563877015)) (node (lf 4094124077) (lf 9150666034429723279432) (lf 4094124077) (lf 4094124077)) (node (lf 9150562459341049888920) (lf 10805526646) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1153060608667254972) (lf 945846089889234980) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 29140078370853) (lf 9297996769550045495326) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 10805583994) (lf 1728707) (lf 1728707)) (node (lf 1056857) (lf 1062927585304739854) (lf 1056857) (lf 1056857)) (node (lf 3359007) (lf 909820591405088810) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13490135185) (lf 3457393) (lf 13490135185) (lf 13490135185)) (node (lf 130304007577765) (lf 9150503889449974857772) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629963) (lf 1157536165243994138) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057873101) (lf 7453250300183650320406) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14026940559) (lf 9150296708473952649232) (lf 14026940559) (lf 14026940559)) (node (lf 12416622741) (lf 9371873831031705026614) (lf 12416622741) (lf 12416622741)) (node (lf 119311307530437) (lf 909834887673495620) (lf 119311307530437) (lf 119311307530437)) (node (lf 974931) (lf 8781596019677272358938) (lf 974931) (lf 974931))) (node (node (lf 120407060603019) (lf 8043618171436002656284) (lf 120407060603019) (lf 120407060603019)) (node (lf 12684992669) (lf 9371927886321861476428) (lf 12684992669) (lf 12684992669)) (node (lf 8191345281055680184474) (lf 6125057700878335901710) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105597) (lf 8707628905994274553894) (lf 2105597) (lf 2105597))) (node (node (lf 30239724216359) (lf 8043744273325080887326) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026937276964839618) (lf 909815644944941070) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2105553) (lf 7748371182666264117268) (lf 2105553) (lf 2105553)) (node (lf 3162411) (lf 8781560013969997512772) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13624369291) (lf 3416479) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 9150404811357684154414) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61029271330831) (lf 909817295487451172) (lf 61029271330831) (lf 61029271330831)) (node (lf 9298226494919463764140) (lf 909809596020375574) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 116558702772373) (lf 7896134284241535614992) (lf 116558702772373) (lf 116558702772373)) (node (lf 12416639127) (lf 9298077849736501100602) (lf 12416639127) (lf 12416639127)) (node (lf 47834326425623) (lf 108862456643654) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440148023) (lf 7748380198661611896868) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12684861595) (lf 9372080982320913285148) (lf 12684861595) (lf 12684861595)) (node (lf 17114325179) (lf 9150666037728258162766) (lf 17114325179) (lf 17114325179)) (node (lf 16980353243) (lf 747675611388231694) (lf 16980353243) (lf 16980353243)) (node (lf 3449251) (lf 891803993603883046) (lf 3449251) (lf 3449251))) (node (node (lf 10920724719606218145828) (lf 7379517376979811090472) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 7896134315035445444742) (lf 1157516373631746068) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906676901) (lf 7748515297854340235284) (lf 15906676901) (lf 15906676901)) (node (lf 3473729) (lf 7748542346939895201862) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 13020250246) (lf 3244363) (lf 8707908148962381332554) (lf 13020250246)) (node (lf 163831125213227) (lf 9371873823335123632168) (lf 163831125213227) (lf 163831125213227)) (node (lf 14564270277) (lf 765700457405693974) (lf 14564270277) (lf 14564270277)) (node (lf 132506789388489) (lf 1062930883839623188) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 43432789794823) (lf 1144021519950659638) (lf 43432789794823) (lf 43432789794823)) (node (lf 8781505959783715618958) (lf 9298086850338686091310) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465169) (lf 1157540564095877158) (lf 5436465169) (lf 5436465169)) (node (lf 140203773255855) (lf 8560027925209495666714) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 118209782145159) (lf 9372080980121890029592) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416524441) (lf 8855355999663247949896) (lf 12416524441) (lf 12416524441)) (node (lf 5973286937) (lf 1157554862176436328) (lf 5973286937) (lf 5973286937)) (node (lf 8523833403) (lf 891802894092255268) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140627843104910) (lf 7600869293167915466782) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548449) (lf 9298239996915272777818) (lf 1548449) (lf 1548449)) (node (lf 14967070879) (lf 8560199055398266290190) (lf 14967070879) (lf 14967070879)) (node (lf 3408153) (lf 1071947978967466022) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 1071972167954841682) (lf 11208351879)) (node (lf 11068316686594672508964) (lf 9371765739143089799212) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 8634058124478159274122) (lf 88520753365014) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 8707601875600417259542) (lf 16040943787) (lf 16040943787))) (node (node (lf 7600842263877932630150) (lf 6420169578360718196752) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16174686381) (lf 8043618184630142189620) (lf 16174686381) (lf 16174686381)) (node (lf 5839167571) (lf 1157540564364312618) (lf 5839167571) (lf 5839167571)) (node (lf 111225898279994892218925104) (lf 765696607235948570) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1269787) (lf 6862963500321660567580) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 9372062992111659581512) (lf 4094074909) (lf 4094074909)) (node (lf 67626206978075) (lf 7748299121773691174926) (lf 67626206978075) (lf 67626206978075)) (node (lf 115457138711704186634616894) (lf 1044925281691566116) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1315079681179164676) (lf 9150485867354883948574) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1459212463857270853) (lf 1157507577135939598) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827037) (lf 78073513820174) (lf 1827037) (lf 1827037)) (node (lf 3227941) (lf 8707908131370195288106) (lf 3227941) (lf 3227941)))) (node (node (node (lf 109961364504710) (lf 3375481) (lf 109961364504710) (lf 109961364504710)) (node (lf 15906218149) (lf 9371873825534146887724) (lf 15906218149) (lf 15906218149)) (node (lf 15906513101) (lf 1157555956453589018) (lf 15906513101) (lf 15906513101)) (node (lf 130307900154029) (lf 765694408212693014) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1220629) (lf 7600842263873569800208) (lf 1220629) (lf 1220629)) (node (lf 1548469) (lf 9150548930943806783542) (lf 1548469) (lf 1548469)) (node (lf 14832804051) (lf 1157554859760517188) (lf 14832804051) (lf 14832804051)) (node (lf 16711852213) (lf 1044919783864991770) (lf 16711852213) (lf 16711852213))) (node (node (lf 837756402579759242) (lf 9371783744745506291740) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4228341807) (lf 9298276018015710412876) (lf 4228341807) (lf 4228341807)) (node (lf 999919527894007962) (lf 7748371179367729233934) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3187075) (lf 7305793449980110340134) (lf 3187075) (lf 3187075))) (node (node (lf 100617059377319) (lf 9371927861033094037534) (lf 100617059377319) (lf 100617059377319)) (node (lf 1468216364308684806) (lf 1157552657113350158) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1925349) (lf 7231871355800711905300) (lf 1925349) (lf 1925349)) (node (lf 3309867) (lf 945863681806843972) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13758505099) (lf 3539325) (lf 13758505099) (lf 13758505099)) (node (lf 97318524477583) (lf 8043618181331607306286) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967695) (lf 1157554857613033508) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574767) (lf 8781596017478249103382) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1237015) (lf 9371873810140984098832) (lf 1237015) (lf 1237015)) (node (lf 12282290327) (lf 8855364999165921312826) (lf 12282290327) (lf 12282290327)) (node (lf 119311441748167) (lf 945866983227408458) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826975031351) (lf 7453250307880231714852) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1302559) (lf 6862963501421172195358) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 9372062995410194464846) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 765690009897746446) (lf 14832803997) (lf 14832803997)) (node (lf 3383707) (lf 8781559997477323096102) (lf 3383707) (lf 3383707))) (node (node (lf 11342766245) (lf 9371765736944066543656) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 1157532866306408468) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 882786898744475668) (lf 16040927463) (lf 16040927463)) (node (lf 3178821) (lf 945864781586907206) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1105927) (lf 3391821) (lf 1062960570653573194) (lf 1105927)) (node (lf 102816082649227) (lf 9150666016837537234984) (lf 102816082649227) (lf 102816082649227)) (node (lf 1486237360290627659) (lf 1157533965952270358) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 132506789159081) (lf 81372048703508) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9961593105863934074886) (lf 963883583041880142) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3288703017) (lf 9150548926545760272430) (lf 3288703017) (lf 3288703017)) (node (lf 5436416017) (lf 1157555957258895398) (lf 5436416017) (lf 5436416017)) (node (lf 9372026984762365821102) (lf 7231871359099246788634) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 963870386017198214) (lf 6862900449926877265948) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12685107371) (lf 8855365006862502707272) (lf 12685107371) (lf 12685107371)) (node (lf 16711885015) (lf 141302814425192) (lf 16711885015) (lf 16711885015)) (node (lf 2072701) (lf 8707773020082839044132) (lf 2072701) (lf 2072701))) (node (node (lf 270365) (lf 9371765731446508404766) (lf 270365) (lf 270365)) (node (lf 2105529) (lf 9372063014101892137072) (lf 2105529) (lf 2105529)) (node (lf 17114587343) (lf 8560235084195285319694) (lf 17114587343) (lf 17114587343)) (node (lf 3522841) (lf 882798993372381226) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13356032135) (lf 3309933) (lf 1062977063596425320) (lf 13356032135)) (node (lf 11879686315) (lf 7527172396562072010796) (lf 11879686315) (lf 11879686315)) (node (lf 59929625468997) (lf 747686059164614682) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930637) (lf 6272640665065582018582) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1187857) (lf 6420178585559972954128) (lf 1187857) (lf 1187857)) (node (lf 12550856885) (lf 9372026952319524274228) (lf 12550856885) (lf 12550856885)) (node (lf 117661972979906) (lf 1071950180607967274) (lf 117661972979906) (lf 117661972979906)) (node (lf 132507192074417) (lf 882790197547794458) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 50031738740763) (lf 8043564128240474112028) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107741) (lf 9371873843126332932172) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694811) (lf 7305586271203111387150) (lf 67626072694811) (lf 67626072694811)) (node (lf 140754602934462) (lf 1071946879187402788) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 125906229469349) (lf 9371864810638310735902) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111747322053) (lf 747686058359308302) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826977) (lf 675621316153491476) (lf 1826977) (lf 1826977)) (node (lf 3211559) (lf 1062942978735964202) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1171595) (lf 3473785) (lf 1171595) (lf 1171595)) (node (lf 26941189349391) (lf 9150666019036560490540) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898132676) (lf 141297579933722) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057627309) (lf 882787998256103446) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 29138736029701) (lf 9150368766067990708240) (lf 29138736029701) (lf 29138736029701)) (node (lf 12416622757) (lf 9150666024534118629430) (lf 12416622757) (lf 12416622757)) (node (lf 14564368533) (lf 141300398506052) (lf 14564368533) (lf 14564368533)) (node (lf 138555109966004) (lf 1062934182642941978) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 981886983952621706) (lf 8043708243428550230044) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228309023) (lf 8855401038958056620110) (lf 4228309023) (lf 4228309023)) (node (lf 6241869853) (lf 738668412133474318) (lf 6241869853) (lf 6241869853)) (node (lf 3252619) (lf 8781532975879558823974) (lf 3252619) (lf 3252619))) (node (node (lf 819750800968704134) (lf 9372062969021915398174) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 127007486189767) (lf 88520216461326) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925315) (lf 747678909923115028) (lf 1925315) (lf 1925315)) (node (lf 3359023) (lf 1044942873609175108) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11611119761) (lf 3441023) (lf 11611119761) (lf 11611119761)) (node (lf 96218744414351) (lf 7600959373956556062766) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439694991) (lf 141298250989604) (lf 122609439694991) (lf 122609439694991)) (node (lf 1648386740367253550) (lf 1044917584841736214) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 47832447000599) (lf 6862891440528599253016) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639449) (lf 8043744288718243676218) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631447) (lf 1071967772794011722) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712016089) (lf 8781415881189735350308) (lf 16712016089) (lf 16712016089))) (node (node (lf 34636696870927) (lf 9297933719155262193694) (lf 34636696870927) (lf 34636696870927)) (node (lf 499769) (lf 9298276022413756923988) (lf 499769) (lf 499769)) (node (lf 1826911) (lf 7748515294555805351950) (lf 1826911) (lf 1826911)) (node (lf 3375377) (lf 8707809049979369701414) (lf 3375377) (lf 3375377))) (node (node (lf 12416524455) (lf 9150422822457658785832) (lf 12416524455) (lf 12416524455)) (node (lf 12101532535098593321030) (lf 945844442366623764) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16040911015) (lf 891794097999233044) (lf 16040911015) (lf 16040911015)) (node (lf 3342661) (lf 1044943973389238342) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 2617434119) (lf 3318163) (lf 111058862653514) (lf 2617434119)) (node (lf 837765199746654346) (lf 9372062974519473537064) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 120410416455883) (lf 1044923634303172630) (lf 120410416455883) (lf 120410416455883)) (node (lf 8855486620552901755048) (lf 8707556839604143472662) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113811198713999) (lf 1144031966183538774) (lf 113811198713999) (lf 113811198713999)) (node (lf 7583703081) (lf 9371927869829187059758) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 141298385240102) (lf 16174948559) (lf 16174948559)) (node (lf 62129856946281) (lf 747682208457998362) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330573028833030774806) (lf 7822131141761518780444) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819325083) (lf 8855401035659521736776) (lf 12819325083) (lf 12819325083)) (node (lf 14564368537) (lf 141303082860652) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672121417788) (lf 8560235096289913225252) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319069) (lf 7822257243650597011486) (lf 1319069) (lf 1319069)) (node (lf 9445588753034933305504) (lf 141300800765985) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778321) (lf 945833995261329422) (lf 778321) (lf 778321)) (node (lf 3293467) (lf 891806192627138602) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11342651527) (lf 3309935) (lf 129750560325740) (lf 11342651527)) (node (lf 12684992683) (lf 9371846803936382615596) (lf 12684992683) (lf 12684992683)) (node (lf 130306155323595) (lf 882794047985975322) (lf 130306155323595) (lf 130306155323595)) (node (lf 1639378441600868428) (lf 7748380190965030502422) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 1187983) (lf 7600770206279531741200) (lf 1187983) (lf 1187983)) (node (lf 1523894) (lf 9371846809433940754486) (lf 1523894) (lf 1523894)) (node (lf 46734814781461) (lf 93469293887530) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445818464107209818288) (lf 891797396534116378) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1270064576834289691) (lf 8043600157037493141532) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16980091067) (lf 9371909871923351961676) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066955) (lf 6051225688587089690638) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056893) (lf 7305676356389798494246) (lf 1056893) (lf 1056893))) (node (node (lf 125355869667493) (lf 9150512888952648220702) (lf 125355869667493) (lf 125355869667493)) (node (lf 8412670172896167502018) (lf 882794047180668942) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1810593) (lf 6125057704176870785044) (lf 1810593) (lf 1810593)) (node (lf 3326247) (lf 8781541999571487998020) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10403045515) (lf 3219847) (lf 10403045515) (lf 10403045515)) (node (lf 61026049810471) (lf 9372062976718496792620) (lf 61026049810471) (lf 61026049810471)) (node (lf 43435743043599) (lf 882795697723179044) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298240007368016167116) (lf 8781541974282720559126) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117108525703317) (lf 9371765723749927010320) (lf 117108525703317) (lf 117108525703317)) (node (lf 1499191) (lf 8855337977568157040698) (lf 1499191) (lf 1499191)) (node (lf 48934106587159) (lf 1157552660871446598) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523817079) (lf 6272640672762163413028) (lf 8523817079) (lf 8523817079))) (node (node (lf 10478020867438799962132) (lf 9150566931048665137180) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8523341855) (lf 8855419053356566134862) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 7453232281387094294542) (lf 6241755165) (lf 6241755165)) (node (lf 3318163) (lf 7748524314949199642662) (lf 3318163) (lf 3318163))) (node (node (lf 1035927981531652230) (lf 7895990182247599030312) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127007083520135) (lf 725162013311025172) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638241477) (lf 765693308432629780) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 1062957272387125316) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112160656195722) (lf 954870333050617872) (lf 112160656195722) (lf 112160656195722)) (node (lf 131403384971407) (lf 9371846805035894243374) (lf 131403384971407) (lf 131403384971407)) (node (lf 131406606491791) (lf 1157518573862993958) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507192058031) (lf 1071939182606008342) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10256777044239291965446) (lf 7600770210677578252312) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8120639513) (lf 9150566947541339553850) (lf 8120639513) (lf 8120639513)) (node (lf 999917878962176150) (lf 141300801159242) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1153058409375531192) (lf 7453367401470543560740) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 52228882882575) (lf 7600842271570151194654) (lf 52228882882575) (lf 52228882882575)) (node (lf 96718788214909369626001440) (lf 9298140915524447191126) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604055) (lf 882783600209592334) (lf 8523604055) (lf 8523604055)) (node (lf 3490065) (lf 8707908129171172032550) (lf 3490065) (lf 3490065))) (node (node (lf 15637749925) (lf 9298059825442386935848) (lf 15637749925) (lf 15637749925)) (node (lf 128106595147973) (lf 1157555956050935828) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 909808496777183252) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260743) (lf 1071965570885075014) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 1138823) (lf 3490121) (lf 8781596046065551425610) (lf 1138823)) (node (lf 32438747504683) (lf 7896134297435675148328) (lf 32438747504683) (lf 32438747504683)) (node (lf 15638012103) (lf 738678859641421846) (lf 15638012103) (lf 15638012103)) (node (lf 1621357445551554600) (lf 945837293796212756) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 25840603766799) (lf 981891932425502760) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959783715651750) (lf 8043708253324154880046) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125265038) (lf 909818394999078950) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131407411798191) (lf 7231862351899992031258) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 100615985488007) (lf 9371864807339775852568) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416622761) (lf 9372026955618059157562) (lf 12416622761) (lf 12416622761)) (node (lf 8120901717) (lf 141301337997394) (lf 8120901717) (lf 8120901717)) (node (lf 8389615675) (lf 7453376408669798318116) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606218076303) (lf 9297942726354516951070) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105535) (lf 9372062999808240975958) (lf 2105535) (lf 2105535)) (node (lf 14967070935) (lf 891790799464349710) (lf 14967070935) (lf 14967070935)) (node (lf 3277079) (lf 1062940779444273190) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1368199) (lf 3490145) (lf 8781713144053909782610) (lf 1368199)) (node (lf 26941055131685) (lf 9297942734051098345516) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043708269824413548682) (lf 1157555956185153558) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726091) (lf 7453223278585886048278) (lf 15906726091) (lf 15906726091))) (node (node (lf 113811198828687) (lf 1144052856904466556) (lf 113811198828687) (lf 113811198828687)) (node (lf 16174686383) (lf 9372062977818008420398) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 909820594022334506) (lf 14027399313) (lf 14027399313)) (node (lf 111225898279995991999184944) (lf 8707628899397204787226) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 12416393365) (lf 9297870667660967264284) (lf 12416393365) (lf 12416393365)) (node (lf 4094124061) (lf 9298239987019668127816) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 17247977590) (lf 1794139) (lf 1794139)) (node (lf 69827243729007) (lf 8707908128071660404772) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 10773132750418941878276) (lf 9371783745845017919518) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1613893) (lf 725160913396727822) (lf 1613893) (lf 1613893)) (node (lf 729121) (lf 1062927585573175310) (lf 729121) (lf 729121)) (node (lf 3473695) (lf 8781596028473365381162) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13490266257) (lf 3482023) (lf 13490266257) (lf 13490266257)) (node (lf 15906250925) (lf 9371864818334892130348) (lf 15906250925) (lf 15906250925)) (node (lf 14832738507) (lf 1157540563290570778) (lf 14832738507) (lf 14832738507)) (node (lf 132507057873069) (lf 7748398205363540017174) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1450129) (lf 9297870661063897497616) (lf 1450129) (lf 1450129)) (node (lf 1515701) (lf 9371900852629469298742) (lf 1515701) (lf 1515701)) (node (lf 14564368595) (lf 1157536168062566468) (lf 14564368595) (lf 14564368595)) (node (lf 1007699) (lf 945840592062660634) (lf 1007699) (lf 1007699))) (node (node (lf 102815008776331) (lf 8855274910680699322396) (lf 102815008776331) (lf 102815008776331)) (node (lf 16980091053) (lf 9150666036628746534988) (lf 16980091053) (lf 16980091053)) (node (lf 999920078253867162) (lf 6272631653468280750094) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2105593) (lf 8781415882289246978086) (lf 2105593) (lf 2105593))) (node (node (lf 1324083581899038726) (lf 8855419026968287068190) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1630279) (lf 1157536164438687758) (lf 1630279) (lf 1630279)) (node (lf 1712289) (lf 8781388850795878055956) (lf 1712289) (lf 1712289)) (node (lf 3195179) (lf 909834884787814468) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13624500363) (lf 3441021) (lf 13624500363) (lf 13624500363)) (node (lf 97318524510375) (lf 9371765740242601426990) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405666967755) (lf 1157536165915082788) (lf 131405666967755) (lf 131405666967755)) (node (lf 9298240007367613317292) (lf 909809596288811030) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954862087519273109) (lf 8043708236831480463376) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 101717107859607) (lf 9371864826031473524794) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003799) (lf 141300532691014) (lf 65426781003799) (lf 65426781003799)) (node (lf 8523800663) (lf 747687706016137252) (lf 8523800663) (lf 8523800663))) (node (node (lf 14832345243) (lf 6862945487022662680606) (lf 14832345243) (lf 14832345243)) (node (lf 12819292335) (lf 9298239990318203011150) (lf 12819292335) (lf 12819292335)) (node (lf 14832853149) (lf 747675611656667150) (lf 14832853149) (lf 14832853149)) (node (lf 3482023) (lf 891803993872318502) (lf 3482023) (lf 3482023))) (node (node (lf 10920940896786848227366) (lf 7896026211044618059816) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 8486430125394151096454) (lf 765700457271476244) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876165) (lf 8560172037099036901396) (lf 1876165) (lf 1876165)) (node (lf 3506497) (lf 909835984299442246) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 2483200005) (lf 3260747) (lf 8781695125257353756746) (lf 2483200005)) (node (lf 163831125229611) (lf 8855401018067335692328) (lf 163831125229611) (lf 163831125229611)) (node (lf 15638012101) (lf 1157518572789252118) (lf 15638012101) (lf 15638012101)) (node (lf 128108474212521) (lf 1062930884108058644) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 43433863536647) (lf 981891933633462330) (lf 43433863536647) (lf 43433863536647)) (node (lf 8781505959233624260750) (lf 9371873826633658515502) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965261) (lf 1157552658723962918) (lf 7583965261) (lf 7583965261)) (node (lf 9372026984762366017742) (lf 8781388854094412939290) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 819742003801809030) (lf 6346391615862070296604) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1531963) (lf 9150503904843137646664) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 1157555961688080488) (lf 8120901657) (lf 8120901657)) (node (lf 69827243499579) (lf 891802894360690724) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8191210140627843072142) (lf 8043591150937750011934) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105533) (lf 9372026973210245202010) (lf 2105533) (lf 2105533)) (node (lf 14967038159) (lf 8707773007988211138574) (lf 14967038159) (lf 14967038159)) (node (lf 3424537) (lf 91267653353510) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 1071972168223277138) (lf 13355835527)) (node (lf 11068532865974057410602) (lf 7527109346167288709164) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1679437) (lf 141297311498262) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 8781388851895389683734) (lf 15772246187) (lf 15772246187))) (node (node (lf 7600842271574581174410) (lf 6862891436130552741904) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11879653521) (lf 8855355988668131672116) (lf 11879653521) (lf 11879653521)) (node (lf 6107619411) (lf 1157552658992398378) (lf 6107619411) (lf 6107619411)) (node (lf 132507192107241) (lf 7305793443383040573466) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 32437673631771) (lf 8043555121041219354652) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107765) (lf 9372081006510169096264) (lf 8389107765) (lf 8389107765)) (node (lf 52232909840411) (lf 666610818095415310) (lf 52232909840411) (lf 52232909840411)) (node (lf 115457138711704186097745982) (lf 8781713118765142343716) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1315079681447600132) (lf 8043699237328807100446) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1459208065542299652) (lf 725164211931660302) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1827033) (lf 6051207677487115059220) (lf 1827033) (lf 1827033)) (node (lf 3309861) (lf 1044928579958013994) (lf 3309861) (lf 3309861)))) (node (node (node (lf 109962438246534) (lf 3408249) (lf 109962438246534) (lf 109962438246534)) (node (lf 15906349229) (lf 8043744281021662281772) (lf 15906349229) (lf 15906349229)) (node (lf 14832738501) (lf 88521021767706) (lf 14832738501) (lf 14832738501)) (node (lf 132507057823917) (lf 7453367393773962166294) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 15944596496389) (lf 7895990169053459496976) (lf 15944596496389) (lf 15944596496389)) (node (lf 12148056213) (lf 9298122883533751631926) (lf 12148056213) (lf 12148056213)) (node (lf 14295916741) (lf 1157555959272161348) (lf 14295916741) (lf 14295916741)) (node (lf 16980287669) (lf 1044919784133427226) (lf 16980287669) (lf 16980287669))) (node (node (lf 981871590655615114) (lf 9150485866255372320796) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4228341791) (lf 9372062994310682837068) (lf 4228341791) (lf 4228341791)) (node (lf 6241869909) (lf 8560027918612425900046) (lf 6241869909) (lf 6241869909)) (node (lf 3195139) (lf 7748515307749944885286) (lf 3195139) (lf 3195139))) (node (node (lf 96218610196615) (lf 9150666011339979096094) (lf 96218610196615) (lf 96218610196615)) (node (lf 1468220762355195910) (lf 1157554856136638478) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1876163) (lf 7748380189865518874644) (lf 1876163) (lf 1876163)) (node (lf 3326251) (lf 945863682075279428) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11611119755) (lf 3359103) (lf 11611119755) (lf 11611119755)) (node (lf 131403519221927) (lf 8855274920576303972398) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405532717255) (lf 1071946882073083940) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856700463) (lf 945838393039405078) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 17044108140551) (lf 9372026932528314974224) (lf 17044108140551) (lf 17044108140551)) (node (lf 105015642742935) (lf 9298086856935755857978) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748119) (lf 1157540566511796298) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872528070710259417144) (lf 7748398213060121411620) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 17044242358287) (lf 7527046288075924013086) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325167) (lf 9372081009808703979598) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 765690010166181902) (lf 16980353229) (lf 16980353229)) (node (lf 3211535) (lf 909818392113397798) (lf 3211535) (lf 3211535))) (node (node (lf 128104447402149) (lf 7379535391378320605224) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120453701) (lf 891801246838079508) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 882786899012911124) (lf 15638257863) (lf 15638257863)) (node (lf 3195205) (lf 8707908146763358076998) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1543626759) (lf 3457357) (lf 1062960570922008650) (lf 1543626759)) (node (lf 129205167055019) (lf 9298239969427482083368) (lf 129205167055019) (lf 129205167055019)) (node (lf 181424653697099) (lf 909815645481811990) (lf 181424653697099) (lf 181424653697099)) (node (lf 136904835670185) (lf 6051225692985136201750) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9961593105864873598982) (lf 981897981551394894) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 3288702993) (lf 9371909855430677545006) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 91270270599206) (lf 7583965201) (lf 7583965201)) (node (lf 9372026984762097385646) (lf 7453232287984164061210) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 963870386419851398) (lf 7379409283991684235292) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12685107355) (lf 9150512912042392404040) (lf 12685107355) (lf 12685107355)) (node (lf 14564384921) (lf 1157555961956515948) (lf 14564384921) (lf 14564384921)) (node (lf 14020102025499227553884) (lf 8781559996377811468324) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 270361) (lf 7379535385880762466334) (lf 270361) (lf 270361)) (node (lf 1450145) (lf 9372081028500401651824) (lf 1450145) (lf 1450145)) (node (lf 14966972575) (lf 8707809036785230168078) (lf 14966972575) (lf 14966972575)) (node (lf 3195163) (lf 882798993640816682) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10268844167) (lf 3211631) (lf 1071984262582747240) (lf 10268844167)) (node (lf 130304007577771) (lf 8855337969871575646252) (lf 130304007577771) (lf 130304007577771)) (node (lf 12249124504285802504266) (lf 1157516374034399258) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 68727060930605) (lf 7231871356900223533078) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10035389090458612408334) (lf 6641539514444890226704) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12483739828) (lf 9372080995515052818484) (lf 12483739828) (lf 12483739828)) (node (lf 119860996235458) (lf 1157555957527330858) (lf 119860996235458) (lf 119860996235458)) (node (lf 132507057856689) (lf 7748524308352129875994) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1270046982769180699) (lf 9371729701549977747484) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12685107381) (lf 8855392030659290234956) (lf 12685107381) (lf 12685107381)) (node (lf 67626072629275) (lf 7748308128972945932302) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153061708313116862) (lf 1071946879455838244) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 125906229502117) (lf 7896134291938117009438) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 1157516373229092878) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810649) (lf 6051225691885624573972) (lf 1810649) (lf 1810649)) (node (lf 3227943) (lf 1071950177722286122) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1269899) (lf 3506553) (lf 1269899) (lf 1269899)) (node (lf 61026184060971) (lf 9298239971626505338924) (lf 61026184060971) (lf 61026184060971)) (node (lf 1695823) (lf 747687708901818404) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 882787998524538902) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46732801155093) (lf 9371729694952907980816) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622741) (lf 9372026953419035902006) (lf 12416622741) (lf 12416622741)) (node (lf 14295802005) (lf 909835987185123398) (lf 14295802005) (lf 14295802005)) (node (lf 138555109834932) (lf 1071941381629263898) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 1286173) (lf 8043735265026314502172) (lf 1286173) (lf 1286173)) (node (lf 8523341879) (lf 9150548944137946316878) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 738668412401909774) (lf 8389369941) (lf 8389369941)) (node (lf 3260675) (lf 882796794349125670) (lf 3260675) (lf 3260675))) (node (node (lf 1035927981531660455) (lf 9372080983420424912926) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 113812943986823) (lf 141296774594574) (lf 113812943986823) (lf 113812943986823)) (node (lf 128658297356482) (lf 747678910191550484) (lf 128658297356482) (lf 128658297356482)) (node (lf 3424565) (lf 1044942873877610564) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13758734481) (lf 3473791) (lf 13758734481) (lf 13758734481)) (node (lf 131403384971431) (lf 7896107279136445759534) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405532717199) (lf 90170759004196) (lf 131405532717199) (lf 131405532717199)) (node (lf 1648379043718479918) (lf 1044917585110171670) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 47832447049751) (lf 8043483061248158040088) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639541) (lf 9298122885732774887482) (lf 8120639541) (lf 8120639541)) (node (lf 118211661586583) (lf 1157555959674814538) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712016057) (lf 765702104525652004) (lf 16712016057) (lf 16712016057))) (node (node (lf 52228882915343) (lf 9371720695450234617886) (lf 52228882915343) (lf 52228882915343)) (node (lf 499761) (lf 9372081013107238862932) (lf 499761) (lf 499761)) (node (lf 6376087631) (lf 8560172033800502018062) (lf 6376087631) (lf 6376087631)) (node (lf 3408145) (lf 8781596026274342125606) (lf 3408145) (lf 3408145))) (node (node (lf 15637749927) (lf 7527172394363048755240) (lf 15637749927) (lf 15637749927)) (node (lf 12101532535098593321028) (lf 1157540562887917588) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 15503777959) (lf 891794098267668500) (lf 15503777959) (lf 15503777959)) (node (lf 3162439) (lf 8781713137456840015942) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 4764917767) (lf 3375457) (lf 8707908153360427843666) (lf 4764917767)) (node (lf 1053937981860438154) (lf 9372080988917983051816) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 113813212455051) (lf 1157552657650221078) (lf 113813212455051) (lf 113813212455051)) (node (lf 9150634525732254580904) (lf 693636813906198550) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113811198697611) (lf 1144034165206794330) (lf 113811198697611) (lf 113811198697611)) (node (lf 7583703057) (lf 9150666020136072118318) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 882798996258062378) (lf 14027448465) (lf 14027448465)) (node (lf 62129856946257) (lf 747682208726433818) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10330573028833030774804) (lf 7895918118056491204636) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12550758555) (lf 9150548940839411433544) (lf 12550758555) (lf 12550758555)) (node (lf 16711885001) (lf 141303217045614) (lf 16711885001) (lf 16711885001)) (node (lf 14020102025498287898684) (lf 8707809048879858073636) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1319065) (lf 8043618172535514284062) (lf 1319065) (lf 1319065)) (node (lf 1614019) (lf 141302814277665) (lf 1614019) (lf 1614019)) (node (lf 761945) (lf 8707908115977032499214) (lf 761945) (lf 761945)) (node (lf 3375389) (lf 891806192895574058) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13490135175) (lf 3342703) (lf 130850071953518) (lf 13490135175)) (node (lf 130304812884139) (lf 7600977387255553949740) (lf 130304812884139) (lf 130304812884139)) (node (lf 14027432139) (lf 1157532866709061658) (lf 14027432139) (lf 14027432139)) (node (lf 1639378441600868396) (lf 8707610882799672016918) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 11879456911) (lf 7895918111459421437968) (lf 11879456911) (lf 11879456911)) (node (lf 1482805) (lf 9371864823832450269238) (lf 1482805) (lf 1482805)) (node (lf 51132995510293) (lf 141298653675562) (lf 51132995510293) (lf 51132995510293)) (node (lf 9445818464106941382832) (lf 891797396802551834) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 102815008792731) (lf 9371765730346996776988) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685058221) (lf 8855419052257054507084) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066907) (lf 8707556835206096961550) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056889) (lf 7453250308979743342630) (lf 1056889) (lf 1056889))) (node (node (lf 125356406538405) (lf 9298086841542593069086) (lf 125356406538405) (lf 125356406538405)) (node (lf 954875284611965122) (lf 1157532865903755278) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1777873) (lf 6272631656766815633428) (lf 1777873) (lf 1777873)) (node (lf 3408169) (lf 891820486278299716) (lf 3408169) (lf 3408169)))) (node (node (node (lf 11476787339) (lf 3244411) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810447) (lf 9372080991117006307372) (lf 61026049810447) (lf 61026049810447)) (node (lf 61029271330891) (lf 1157532867380150308) (lf 61029271330891) (lf 61029271330891)) (node (lf 9298240007368016167084) (lf 891795197510860822) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117110136316053) (lf 8043618164838932889616) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424633159703) (lf 9150485882748046737466) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 1157554859894734918) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 7231871364596804927524) (lf 8121147447) (lf 8121147447))) (node (node (lf 10478164998020239958042) (lf 9298140883638609985564) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819325111) (lf 9150566958536455831630) (lf 12819325111) (lf 12819325111)) (node (lf 8389369885) (lf 7748380186566983991310) (lf 8389369885) (lf 8389369885)) (node (lf 3326211) (lf 8560181054193896308774) (lf 3326211) (lf 3326211))) (node (node (lf 1384489) (lf 8855220874082240544808) (lf 1384489) (lf 1384489)) (node (lf 118211393151111) (lf 725164212334313492) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638241445) (lf 765693308701065236) (lf 15638241445) (lf 15638241445)) (node (lf 3375425) (lf 1071964471373447236) (lf 3375425) (lf 3375425)))) (node (node (node (lf 112161729937546) (lf 981891930814890000) (lf 112161729937546) (lf 112161729937546)) (node (lf 131404458746023) (lf 7600977388355065577518) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092566125297862) (lf 882796797234806822) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735759) (lf 1071939182874443798) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 87421443301511) (lf 8043492068447412797464) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416639157) (lf 9298140900131284402234) (lf 12416639157) (lf 12416639157)) (node (lf 972895731106496662) (lf 1157552661676752978) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8523849851) (lf 7748515306650433257508) (lf 8523849851) (lf 8523849851))) (node (node (lf 52231030431767) (lf 7895990176750040891422) (lf 52231030431767) (lf 52231030431767)) (node (lf 1564861) (lf 9371927891819419615318) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 882783600478027790) (lf 6376054815) (lf 6376054815)) (node (lf 3522833) (lf 8781695105466144456742) (lf 3522833) (lf 3522833))) (node (node (lf 15637815465) (lf 9371846801737359360040) (lf 15637815465) (lf 15637815465)) (node (lf 13490512069) (lf 141297177247764) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642281) (lf 8560235087493820203028) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293511) (lf 1071965571153510470) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 1597575) (lf 3162443) (lf 945866980341727306) (lf 1597575)) (node (lf 1342104577880981547) (lf 8855364989270316662824) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 128107132035269) (lf 747686058896179222) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915977) (lf 1044916485330108436) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 43432789811215) (lf 981891932693938220) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781442908838841073806) (lf 8855364992568851546158) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092016033906830) (lf 1157536166049300518) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773452495) (lf 7305649328194964455450) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 118208171532423) (lf 8043744270026546003992) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416622745) (lf 9372062984415078187066) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 115459526443090) (lf 5973385241) (lf 5973385241)) (node (lf 68727731871803) (lf 7748524313849688014884) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7010483411371519295630) (lf 9371729702649489375262) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548473) (lf 9372081014206750490710) (lf 1548473) (lf 1548473)) (node (lf 14967070927) (lf 891790799732785166) (lf 14967070927) (lf 14967070927)) (node (lf 3326231) (lf 1062940779712708646) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1630343) (lf 3514795) (lf 1062964968700084306) (lf 1630343)) (node (lf 33538124898341) (lf 9371729710346070769708) (lf 33538124898341) (lf 33538124898341)) (node (lf 8634004080183119200394) (lf 88520753332246) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726059) (lf 7748371183765775745046) (lf 15906726059) (lf 15906726059))) (node (node (lf 6420178585566483398790) (lf 7600743184681767469072) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879686313) (lf 9372080992216517935150) (lf 11879686313) (lf 11879686313)) (node (lf 16174948497) (lf 1157536166317735978) (lf 16174948497) (lf 16174948497)) (node (lf 111225898279995991998988336) (lf 8781415875692177211418) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14564139161) (lf 9371657643955939688476) (lf 14564139161) (lf 14564139161)) (node (lf 8389107771) (lf 9372026963314640552008) (lf 8389107771) (lf 8389107771)) (node (lf 51133398278171) (lf 6051198666989325418510) (lf 51133398278171) (lf 51133398278171)) (node (lf 69826975227999) (lf 8781695104366632828964) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1315079681447624741) (lf 7600959365160463040542) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 46734412161093) (lf 1157506477624295438) (lf 46734412161093) (lf 46734412161093)) (node (lf 1056849) (lf 1071934784559497230) (lf 1056849) (lf 1056849)) (node (lf 3178789) (lf 945849388155682858) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13490266265) (lf 3506545) (lf 13490266265) (lf 13490266265)) (node (lf 12684992677) (lf 8855364991469339918380) (lf 12684992677) (lf 12684992677)) (node (lf 15906480331) (lf 1157552657918656538) (lf 15906480331) (lf 15906480331)) (node (lf 139104127639757) (lf 8781415873493153955862) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1712273) (lf 9371657637358869921808) (lf 1712273) (lf 1712273)) (node (lf 12685058213) (lf 8043744286519220420662) (lf 12685058213) (lf 12685058213)) (node (lf 119311307530389) (lf 945863684692525124) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980582613) (lf 945840592331096090) (lf 16980582613) (lf 16980582613))) (node (node (lf 120409073901723) (lf 9150422815860589019164) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091037) (lf 9298239989218691383372) (lf 16980091037) (lf 16980091037)) (node (lf 999920078253801626) (lf 7231862345302922264590) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 2105585) (lf 765703204037279782) (lf 2105585) (lf 2105585))) (node (node (lf 1324087979945549830) (lf 9150566932148176764958) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 47834058006599) (lf 945844441963970574) (lf 47834058006599) (lf 47834058006599)) (node (lf 9445732885817342951584) (lf 738671710668357652) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3244331) (lf 909834885056249924) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10537279627) (lf 3473789) (lf 10537279627) (lf 10537279627)) (node (lf 97318524510351) (lf 7527109347266800336942) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858300559) (lf 1157540563961659428) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 8560235088593331830806) (lf 1957999) (lf 1957999))) (node (node (lf 116560313385109) (lf 8855364976076177129488) (lf 116560313385109) (lf 116560313385109)) (node (lf 12819292327) (lf 7896134307331279798330) (lf 12819292327) (lf 12819292327)) (node (lf 65427317907479) (lf 108862456676422) (lf 65427317907479) (lf 65427317907479)) (node (lf 8523800631) (lf 747687706284572708) (lf 8523800631) (lf 8523800631))) (node (node (lf 12684861589) (lf 8043537107742221467678) (lf 12684861589) (lf 12684861589)) (node (lf 12819292319) (lf 9372026966613175435342) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 7231889366900686536718) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 7748542329347709157414) (lf 3514795) (lf 3514795))) (node (node (lf 10920940896786848227364) (lf 8855256902879259574312) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 8486466154191170060422) (lf 1157518572655034388) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876133) (lf 8707745989688981749780) (lf 1876133) (lf 1876133)) (node (lf 3522881) (lf 909835984567877702) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 4630683653) (lf 3293515) (lf 1044946172144058442) (lf 4630683653)) (node (lf 102816082665643) (lf 9150548923247225389096) (lf 102816082665643) (lf 102816082665643)) (node (lf 8560262142083443769540) (lf 882794047717539862) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803273) (lf 1071938083094380564) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 43433863667727) (lf 981894683016511560) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288719377) (lf 8043744282121173909550) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 1157554857747251238) (lf 5436448785) (lf 5436448785)) (node (lf 9372026984762366017710) (lf 738675009203240986) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 963857191877664902) (lf 6420178592157042720796) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 67623924883483) (lf 9298077857433082495048) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564384981) (lf 141302814392424) (lf 14564384981) (lf 14564384981)) (node (lf 8255135803) (lf 7748542328248197529636) (lf 8255135803) (lf 8255135803))) (node (node (lf 1318945) (lf 7896026205547059920926) (lf 1318945) (lf 1318945)) (node (lf 1515697) (lf 9298276025712291807322) (lf 1515697) (lf 1515697)) (node (lf 17114587351) (lf 909805197973864462) (lf 17114587351) (lf 17114587351)) (node (lf 3473689) (lf 7453367404769078444074) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208417415) (lf 3178861) (lf 115456909164626) (lf 11208417415)) (node (lf 11068532865974057410596) (lf 8043618180232095678508) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 59928551710789) (lf 738678859909857306) (lf 59928551710789) (lf 59928551710789)) (node (lf 1071986469458493610) (lf 738672810179985430) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7600842271574581174406) (lf 7600761199080276983824) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16174686377) (lf 8043744285419708792884) (lf 16174686377) (lf 16174686377)) (node (lf 1522266157846528083) (lf 1062942981353209898) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 132507192107185) (lf 8781532969282489057306) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 50029859676187) (lf 9297933718055750565916) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094009373) (lf 8855365009061525962828) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694859) (lf 666610818363850766) (lf 67626072694859) (lf 67626072694859)) (node (lf 140754603065566) (lf 1062939679932645412) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 99517413531813) (lf 8855355976573503766558) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459212463588810756) (lf 1157509776159227918) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1827025) (lf 7231799298206673846292) (lf 1827025) (lf 1827025)) (node (lf 3326245) (lf 1044928580226449450) (lf 3326245) (lf 3326245)))) (node (node (node (lf 109962438312070) (lf 3424633) (lf 109962438312070) (lf 109962438312070)) (node (lf 8707709976289488486564) (lf 8855419034664868462636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906480325) (lf 141297579900954) (lf 15906480325) (lf 15906480325)) (node (lf 139104396091597) (lf 8560172038198548529174) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 29139004497941) (lf 8043564121643404345360) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482917) (lf 9371909859828724056118) (lf 1482917) (lf 1482917)) (node (lf 117112149942421) (lf 141300398473284) (lf 117112149942421) (lf 117112149942421)) (node (lf 15369674933) (lf 8781713113267584204826) (lf 15369674933) (lf 15369674933))) (node (node (lf 981886983952629915) (lf 8043699236229295472668) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341883) (lf 9372081008709192351820) (lf 8523341883) (lf 8523341883)) (node (lf 6241869901) (lf 8707601871202370748430) (lf 6241869901) (lf 6241869901)) (node (lf 3219847) (lf 8560172046994641551398) (lf 3219847) (lf 3219847))) (node (node (lf 127005875314855) (lf 9298239963929923944478) (lf 127005875314855) (lf 127005875314855)) (node (lf 1468220762757849094) (lf 1071945231530573838) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1925351) (lf 8560036929110215540756) (lf 1925351) (lf 1925351)) (node (lf 3391789) (lf 8707908145663846449220) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13758603403) (lf 3383707) (lf 13758603403) (lf 13758603403)) (node (lf 131403519221903) (lf 9297996778346138517550) (lf 131403519221903) (lf 131403519221903)) (node (lf 113813078204559) (lf 1157555957124677668) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826438094895) (lf 945838393307840534) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 30238650343447) (lf 9372080975723843518480) (lf 30238650343447) (lf 30238650343447)) (node (lf 855785096552431766) (lf 9371873833230728282170) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 119311441649815) (lf 1157552661139882058) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872528070710259286072) (lf 8560054952304818077732) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 34636696870935) (lf 8043555122140730982430) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325151) (lf 9298239993616737894484) (lf 17114325151) (lf 17114325151)) (node (lf 14832738461) (lf 7305793436785970806798) (lf 14832738461) (lf 14832738461)) (node (lf 3244303) (lf 909818392381833254) (lf 3244303) (lf 3244303))) (node (node (lf 11879653543) (lf 8043618178033072422952) (lf 11879653543) (lf 11879653543)) (node (lf 48933166964805) (lf 1157533965818052628) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 7748524305053594992660) (lf 15638257831) (lf 15638257831)) (node (lf 3227973) (lf 8781695123058330501190) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 2617368583) (lf 3277139) (lf 1071967769908330570) (lf 2617368583)) (node (lf 129204361715851) (lf 9372026945722454507560) (lf 129204361715851) (lf 129204361715851)) (node (lf 181425459003467) (lf 945844442500841494) (lf 181425459003467) (lf 181425459003467)) (node (lf 9150666052579048063176) (lf 6272586621870053474326) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 87420906365063) (lf 1080980471888609364) (lf 87420906365063) (lf 87420906365063)) (node (lf 7583703085) (lf 8855419035764380090414) (lf 7583703085) (lf 7583703085)) (node (lf 14027448525) (lf 141298385207334) (lf 14027448525) (lf 14027448525)) (node (lf 9372022478413690945710) (lf 7748380193164053757978) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1253401) (lf 7526983236581629083676) (lf 1253401) (lf 1253401)) (node (lf 103916399583387) (lf 9371873840927309676616) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564368585) (lf 141303082827884) (lf 14564368585) (lf 14564368585)) (node (lf 14020102025499227553852) (lf 909817292601770020) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 270353) (lf 7527109338470707314718) (lf 270353) (lf 270353)) (node (lf 2105521) (lf 9372081032898448162936) (lf 2105521) (lf 2105521)) (node (lf 17114587295) (lf 8781596013080202592270) (lf 17114587295) (lf 17114587295)) (node (lf 3244315) (lf 7453376411968333201450) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11342585991) (lf 3244399) (lf 1071984262851182696) (lf 11342585991)) (node (lf 11611234469) (lf 9150485875051465343020) (lf 11611234469) (lf 11611234469)) (node (lf 12249124504285802504260) (lf 765700457674129434) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 62129722466349) (lf 7305658333195195957270) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10035389090458612408334) (lf 6715326490739862650896) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1491124) (lf 8855337975369133785142) (lf 1491124) (lf 1491124)) (node (lf 119861130453186) (lf 93469293854762) (lf 119861130453186) (lf 119861130453186)) (node (lf 9445818464107210014928) (lf 8707755000186771390490) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1270064574955225115) (lf 6862999529118679597084) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12685107373) (lf 8855401037858544992332) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439179) (lf 675618017350172686) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105473) (lf 90168141725732) (lf 2105473) (lf 2105473))) (node (node (lf 98967590600869) (lf 8043708244528061857822) (lf 98967590600869) (lf 98967590600869)) (node (lf 125908377215173) (lf 765700456868823054) (lf 125908377215173) (lf 125908377215173)) (node (lf 1810641) (lf 7231817312605183361044) (lf 1810641) (lf 1810641)) (node (lf 3260711) (lf 1071950177990721578) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1400971) (lf 3539321) (lf 1400971) (lf 1400971)) (node (lf 26941189316623) (lf 9372026947921477763116) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523106831) (lf 1157516374705487908) (lf 44535523106831) (lf 44535523106831)) (node (lf 130307497500845) (lf 7748524306153106620438) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10182981059645284720644) (lf 7896026197850478526480) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12685058213) (lf 9372062982216054931510) (lf 12685058213) (lf 12685058213)) (node (lf 8117540287063797563540) (lf 1157536168196784198) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136354744402100) (lf 1071941381897699354) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 33537051025429) (lf 8043744272225569259548) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228243487) (lf 9298122896727891165262) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 7231871352502177021966) (lf 6241820701) (lf 6241820701)) (node (lf 3285391) (lf 882796794617561126) (lf 3285391) (lf 3285391))) (node (node (lf 1035923583082487942) (lf 7379481348182792060968) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023060679) (lf 88520216494094) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906709733) (lf 7231889370199221420052) (lf 15906709733) (lf 15906709733)) (node (lf 3522871) (lf 8781713136357328388164) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13758734493) (lf 3506559) (lf 13758734493) (lf 13758734493)) (node (lf 105015105904783) (lf 8855337970971087274030) (lf 105015105904783) (lf 105015105904783)) (node (lf 131406606491847) (lf 141298251022372) (lf 131406606491847) (lf 131406606491847)) (node (lf 1648386740299874350) (lf 1062931983351250966) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 10256632915856673923078) (lf 6420178589958019465240) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 3825541145) (lf 9371909862027747311674) (lf 3825541145) (lf 3825541145)) (node (lf 999917878962176198) (lf 141300801126474) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 16711884985) (lf 765702104794087460) (lf 16711884985) (lf 16711884985))) (node (node (lf 52231030431771) (lf 6862972508620426952734) (lf 52231030431771) (lf 52231030431771)) (node (lf 466993) (lf 8855419057754612645974) (lf 466993) (lf 466993)) (node (lf 8523604059) (lf 8707745986390446866446) (lf 8523604059) (lf 8523604059)) (node (lf 3440913) (lf 945847189132427302) (lf 3440913) (lf 3440913))) (node (node (lf 11879653541) (lf 7600959370658021179432) (lf 11879653541) (lf 11879653541)) (node (lf 114912455614661) (lf 1157552657516003348) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071984270166769830) (lf 7748542319452104507412) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3211591) (lf 1062958371630317638) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 4765048839) (lf 3408225) (lf 8781695129655400267858) (lf 4765048839)) (node (lf 1053944578930204810) (lf 6862972516317008347180) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 129207314800843) (lf 1062938032812687382) (lf 129207314800843) (lf 129207314800843)) (node (lf 9150666052579047833768) (lf 693636814174634006) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 96217938911367) (lf 1135039060579942512) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879702701) (lf 9298239972726016966702) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 1157532867782803498) (lf 14027432137) (lf 14027432137)) (node (lf 62129856913457) (lf 7231889373497756303386) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10268893333) (lf 8043492070646436053020) (lf 10268893333) (lf 10268893333)) (node (lf 855787295844155546) (lf 9298122893429356281928) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14564270233) (lf 130852689231982) (lf 14564270233) (lf 14564270233)) (node (lf 16980484317) (lf 8781596025174830497828) (lf 16980484317) (lf 16980484317))) (node (node (lf 1319057) (lf 8855274911780210950174) (lf 1319057) (lf 1319057)) (node (lf 1630403) (lf 141303082745889) (lf 1630403) (lf 1630403)) (node (lf 761937) (lf 1044913186795225102) (lf 761937) (lf 761937)) (node (lf 3391773) (lf 7748542331546732412970) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13490266247) (lf 3408241) (lf 13490266247) (lf 13490266247)) (node (lf 15906218155) (lf 8043699245025388494892) (lf 15906218155) (lf 15906218155)) (node (lf 130305886871749) (lf 891801247240732698) (lf 130305886871749) (lf 130305886871749)) (node (lf 1639371844329504812) (lf 747680009434742806) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 14026940559) (lf 8043492064049366286352) (lf 14026940559) (lf 14026940559)) (node (lf 1387141674337476628) (lf 7896134305132256542774) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 12544200349672429731860) (lf 891820489163980868) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 9445818463007429755056) (lf 909811795043631130) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 120407194837147) (lf 7527109337371195686940) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685058205) (lf 9150566957436944203852) (lf 12685058205) (lf 12685058205)) (node (lf 120410684874907) (lf 693632415859687438) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056881) (lf 7748398214159633039398) (lf 1056881) (lf 1056881))) (node (node (lf 125356406571173) (lf 9371873817837565493278) (lf 125356406571173) (lf 125356406571173)) (node (lf 1026932878649893058) (lf 891801246435426318) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 2105561) (lf 7305649324896429572116) (lf 2105561) (lf 2105561)) (node (lf 3424553) (lf 891820486546735172) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13624270987) (lf 3375485) (lf 13624270987) (lf 13624270987)) (node (lf 34637770711055) (lf 7600878309163263246382) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028197556239) (lf 891802896977936420) (lf 61028197556239) (lf 61028197556239)) (node (lf 8855504637150434525356) (lf 891795197779296278) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117110136348821) (lf 9150485859658302554128) (lf 117110136348821) (lf 117110136348821)) (node (lf 11437512784544570728470) (lf 8043699252721969889338) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 52232641470487) (lf 1071965573770756166) (lf 52232641470487) (lf 52232641470487)) (node (lf 69827109511255) (lf 7305658340891777351716) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10478164998020239958036) (lf 9371927859933582409756) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 12819325103) (lf 9298140911126400680014) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 8707610878401625505806) (lf 14832853205) (lf 14832853205)) (node (lf 3350935) (lf 8707755006783841157158) (lf 3350935) (lf 3350935))) (node (node (lf 31338833174565) (lf 9150368779262130241576) (lf 31338833174565) (lf 31338833174565)) (node (lf 127007486173319) (lf 1157509776561881108) (lf 127007486173319) (lf 127007486173319)) (node (lf 1941733) (lf 7305793440084505690132) (lf 1941733) (lf 1941733)) (node (lf 3408193) (lf 1071964471641882692) (lf 3408193) (lf 3408193)))) (node (node (node (lf 112161730035850) (lf 981891931620196380) (lf 112161730035850) (lf 112161730035850)) (node (lf 131403384938639) (lf 8855355985369596788782) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191291231262545068174) (lf 1157532867514368038) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735727) (lf 82471560331286) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 100615985504407) (lf 7600842268271616311320) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639145) (lf 9371927876426256826426) (lf 12416639145) (lf 12416639145)) (node (lf 999917878962077846) (lf 1157554860700041298) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 69827377979483) (lf 8781532974780047196196) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 86441664369572614550798358) (lf 8043564129339985739806) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564857) (lf 9150666042126304673878) (lf 1564857) (lf 1564857)) (node (lf 8523604047) (lf 7748524301755060109326) (lf 8523604047) (lf 8523604047)) (node (lf 3178773) (lf 1044926380934758438) (lf 3178773) (lf 3178773))) (node (node (lf 15637881001) (lf 8855355982071061905448) (lf 15637881001) (lf 15637881001)) (node (lf 128107132035271) (lf 88520619147284) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129453998121) (lf 8707809040083765051412) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342663) (lf 108859839397958) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p35682 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fbc5f0801f034e43c687881c68f4f0e5c1c9838d070a31cc3608c748e9700340d287a70f5a1d2c3ad87b10fe20ec463f90bf19811ebe6348cc917ee00343d781a4a3631eb4877c81b0fe11ebe3d790ef076146be53287410e8a2b5c3a38ad511161d0c2e185bf0bf217f42fd89eb1576177c32e865b0da246bc1d9840e8f271da43c951af8e8a1d0c1cb83930baa1b4c2fa81af040129963a0874515ae1d1c56a839707260e142e786270c462e2453285f90bfa17ec4f58abb040200fc0ed91ada0de0a22532c5cb0e8a189c2e786250c461d1c53286190c2e1d04445838d070a0aec18f8055007e002a532cd0d20de29928d5c13123531c1c62951a7863e0aea34ac3b30da11a4e34a85cf0d2529963a0874715aa170c2d88397070a199c144848314ca19b456151a5863a0aea8d1c5bf07320e4c0118128a34332c468a825b191d467e67484591a412e262f39078967f1d1c3a28b3f0c662e228cec05b02a5466e3a387430c46196a8ccd19919fd205e001881710721d528ccc6c31a2d465e2f883e8a1bf1eec86f83cca32b0e5c1c28033005a0a0a83fc3a320fd464e1cb8385005e00a4141519189ea0fa28c7c05b001546363628d00a3170d840a2818a925f462c1938323125d462e4958331129146265f187e087d30e7c1f451598b621d048ac5187870a16c40c541418282002a8c2c06d0015460e17f8305056d460618382b6a2ff015403e517d8b521cac436881ca2e7066c8b9517b83960bba8b9c56522e545e60cd833906ba0e6a8bbc30706020ada8bac089010e23da8b9c5870b8d45c612c81c5209e43e28adc39d0932161c8b5915b0b8e106c28b83c28d7f1d1c25186bea2df182430685d4a2db1d1c35f516b8abe15841e15169883611fa47dc8fb010a23fa8b3c7df06f545961af916386ca0aea8b0c69b0ce9456e24c915b0b8d457e1ce83c08fbb1f741bd515d82ca171a8adc3f908fd456623f84850c521a3a8abc05500f145563b4882897c71d8c427415b97c6056a8a9c8630f9d454631485d49033218c40c48258ece20942d4514f8a6a1d5a8a6cf0b09c63c823eec7dd10db21bc436478190b61e0228ec51d0df5317662e8c5b0735452e2ed83c0a29309c411051478bea17528a2c5e7037d450e16381bea2830cdc15c4c7598ea31dc1cd513f8c2a1b423eac8510fa944f619d86d8a2770cf4153839a97c71e841bd87670fc92f865f08be3073544e663c8c7b073544de1d184cd09691f263cc88390f9144d616882b8a2670b340704be797ca2f9c1cd5097882a425c1055131859e0ada897c35f063d061e0cc8361030d1db63b6885b101144b604a912ba2421fe2894d04d1011449e2f885d4a24b18ac2ea51178666445a891c0950f6a4486424876ea23f0bf4177511d874218b421544df85b60aea26dc4df09b616a288dc4d109691d3e3fb874f101210523ecc86f0fb1443e1d1910e87c30e7c1f0511985b6440a88bc73b0aba0dec0af87df222b218c3cf51138e7e1aa4888c37b108621143f1510f899e12d23abc13b0f321d5c406841890bb212442e510d80ae08dc03c482f90b220ba885d097082d442685187c4a20f428c3e28208a20b0b640df5103861a0aea3dbc7b70f0b20e43c251018e8e1d0c3a08b6d0cd62d924f8c25b04c22ee24f6c7470e8a27cc4f685fb13e1435686a83caa1ff206c3fe50fda152106287dd0ed04191d463a88002a1f3096410650f780a6434287ac021015143ce0d590f1a15e1ec23cbd0a70f2d433e3a38745219d1f36106875f8ebe1f32877c75f0fe543b63e590eb80061d663ad8758a1d31064873d0970419439684483caa1c71d7c3dd50e18f760f3c86fc75f0ffd1e560b6813b012a1e5486ec85b0ed9436e27a8031022943660ee81e1037631ca86bc01f0e8e1d1430b861907d607741e581c521ab1ff440d87b8a1a70fac1f883bf199d43461d1906a95a71d1c3a285ff0c022b4a867c5ff0c022dfa405c84910151f1e00881ac8ea71f1c0d487530f5543363af87aea19717942ea50bb8e8e1d0c85d50c9874211041e150c7835a42bc3e150c18e8e1d0c86050c5844641c600190710359430e011800aa18308e432e50bf803e071a85ec25b041142ee21f865aa173005c13081c8a16f347422c8ce4a16b0fc41e550b3802e007c5e050b1899a1b42857c8590f4d42b63a2874309a21b42855c4172153000c40590a790921d42852c0bb0042014c05550a3a09a0712850c6eb1549427e375909d8dc62daa84dc011035142460299090a0f31d143a182cf0da541de3a3874320f241da84cd0850759425e3e590959036203a849c42f082d4246016800a94271d1c3a287411436284c33589dea11f1164846c41921170f3c844d05d1011421e20b83b1210b201c841c8590fd5420600783b0a0ff13341e1507d8446082283dc4b10da141e63a387430c6e18e454f5077944a18cc51150758052002a839c1ab000641c63d388590e9141be2e9906d80a641ae010800aa0d3014c0055067885e0ec2832c1c920c7413c10650618e8a1d0c369505f85661b4a82ec85b0fed416e42487c6a0b3007c828505796c219ac5ad505589ea12da829c6370c722e2a828c1c9209f1f14826c85b0f65412e22c83cea093309412d8c0ca08f1d1c3a082750d1d411612d820ca087007c0e450418b8616fc81fc3d1081d) (ReplayFast.packedGroup 6 0x2e402b805900aa1dd4310876110c21c5a49ec5e703792406315904691b717743a387450bde07b430c45038a061bc2445c3ad10a746c40d448438e8a1d0c2ef86d28ccb1d0c3a3861f047e18c43a08b490e6e170c2d88397070a177c32d919b0c4a19944a8807311c2065c14e8495017241bc3bd828909061d9c5408b33108e19b4353483f8f3e218c3c5480380aa1882332c7410e862d3c39b85b90b620e341c281930aba0ccc38e88690ece1e840ae812b063e151c5728131168519863b288428c431d043a18b4f0b7216c41c68385063e151c57287071685187e33285cb0cc112fe0058435035e01a40264435872e0e3402b824e878318842e4861e83cf1bc41fa8853108a200a0a1c037001503761e087410e8e2b543a28ad702fa2aec2fd850909221d0c56c888b0e6e16fc2dc839907260e3421a85d90da6037451582970c6a0cc4355883f10821d843b18861109e1c74378855d0aa20bec49e8ad11202037c0b481290286430a06ec4350bb21d143a1874702fa1b4c31083c1097e1d044458397071a06bc127805703ce240406e87ae83cf1d043a38ad50e8a2b5c0be8abb0bf61424248873705f61bc4427876303ce06543bb893d00e6236c14e80b883cf1d043a38ad50e8a2b5c0be8abb0bf614243a18ad90e6e2fac0f3863311b601d455e47afa346002a21ac3c109721d043a38ad50e8a2b5c0be8abb0bf6142425f874315b2342c31a863314562af421a807500ee236c49e81e705f20bec17a89eb12022aa40d780dd0f5d10d63a0874715aa1d0c56c84bf0e8a2b5c0be8abb0bf6342c3198abd0c6a28ac1e08509111616fc1cc839309aa01d403b807111b624f40f382fb23990f063a0817d111610d42f283c0886b1d0456284890b72170c25f87410e862b643a38ad502fa2aec4c98abd08a601643a28ad70bf6222c6858635145601d403b88db127a10d417c82fb13d6240401d800a932718cc1d38cca90271d8440984368d4b176430c44898bb211763a287430da1079e3a1874115b20ccc2ae874715aa125414e81970e8a2b5c39b839903cd10d63a1874115b20ccc2ae874715aa125414e81970e8a2b5c39b83990a0a079e378884d109e1d843b1879f0eee20840ae80b50b5204ac0ba8083230e264a0bec7410e8e2b543a28ad703ce17f44f585f9097e1d0c56c87372386471402380451202236c0ca850d092a05f455e85590c6602e43ba87770ef21dec3b087630eca1d9c409878d1046211c21b8435023616a435383a508ba2b0c8208acf09ce345a0bec7410e8e2b543a28ad703ce17f44f5804511b6011c480803f238a470c3a0874715aa12543a28ad70a1a065444580b90eea1ddc3bc87610ec61d943cf878d0fc6208c08d817d127a01bc005417d81d61d0c3a08ad90e6e16c41cc83850aba0ccc2d4815d06f605f409581891325079e25f87410e8a2b5c3a38ad50e862b6444585c30b7e16e41cc839303ce18d43198a2b157a299435291c108a6016403a807711b624f40cb829d0aba0ccc24487750ec21e7c0ae815f019646fc28691cd9202430c0944a658e821d148e28ad68d4b1d043a28ad7158a14143a18ad90e6e1bc442787630eee1d1c56a81e70c662af431a8a2b2386122603a88db032e29920f3c4bf0e821d1456b874715aa1cdc6858405238612244208763109e47140f38ac50a0a1bc20f3c7410e8a2b5c25f91c51a161014206874715aa470c24488410ec61efc6658cdd07d612e435285030a1a240402389eb03ca079c00f801123970f348e4c3af238f420c3fa51c585f20bec4f5804712011a9625f8d0b080a1d043a38ad5238612244208763109e1d1456b87370de112263a0874715aa1cdc2e185b10d561a9424484950cce2b0c46d80bb0909470e14d829d13d6011446d51c1897e1d043a38ad50e862b641d98abd0c66103468551bf82561d043a28ad70e8e2b543a18ad90e6e16e41cc838d019605a449e86f117d6213c31a86330ec628ac55e877700ea236c8d7c29d14cb125405c44bf8bbe29943a0874515ae1d1c3a185bf0b72196c25f91af0a0a14242868ac5157624041d984d701ba1b4a8dec53519d946ee38e88690ece1e840af51b9853a125435551af8e8e1d0c532865b0cba1d048d78077127946be8d786310e821d1456b874715aa1d0c56c87370aba0ccc38e8beb10c20ddc17c82fb0ec227ac480883f0d56011c2488aba97d70ccc2ae86f10e3a1d2e42685a190c6218225fc7470e86299432d865d235e18c43a0874515ae2b5439b874b13d60be414d84bf23721bc225fc4bf01961d1c3a18a650cb619743a0874515ae222c2868901234601c400544bf8e821d1456b874b13d60be48d7873723761bc439b87430e822b643a28ad7235e12a43a589eb05f212fc5f5874715aa0a6c31885a10d5621043b187bf03cd46ee3a0874715aa0a6c3a18a650cb619748d786310e6e46e6427876310821aac24a807511b512fe28285550de212fc40c884c97d71d2c3a3874314ca196c32e8223235e1d045628beb09a22fda8dbc0110f4e0ec25f5c741158a1d1421687430e8e18841f583b317d646d615e86d297d746cc8568beaa3670eac00887a78fe643340d6474b8e8e1d0c532865b085a197411191af0e82222c3a2839707260e341c281dd0da21b4c2ea90ad0972133415e81af0f5e17bc2f687a70e96)) (q (ReplayFast.packedGroup 6 0x1d1c5c98023004e009401c803707de0f040818c1c84571d043a38745072e0e14476857d0042008c0138025007e08ac3b58aa1051617ac2ec86168ed71d043a385b1070a0e640c689d100761dac484422b8e821d1c476857d007e2c9c24985b100420e141cc8023031a27440128027007624241cb8393040208ac1418aa10ed702140818baa845706843a08747007624240ca8743172a080c11b8a5706620a5411580b90f9e218c3ba47678e8e1d042e191590d251a963a38741072e0e140e68283051618ac346457d8e821d1c4768a17053200ec484874517260bec28681950042008c013802500a215f405c87770ec61e34081811a8afb1d043a387450b8616fc2d8848f0916056c5b3847f090a110420785eb0d490a4e0ca811d017205e63c688510eed040e3a387410b7e16c41c9838509fe0bbc5c180f301b903f62e185b9108642b42ef803d8bca114a01dc03b004600ec07587470e8222842dc85b10732002c02b805300aa016401e918712c2274406d80dd02062e0c2be80fd02f1078e12e8c9282f31d0c3a08747172a0ccc2ae8193071a0e140ae879d0ed61e8c0bf834d063e2c1206dc7430e821d1c5ca83330aba064c2dc85b106a605e40ae879d0ed61e8c0bf857901b505e63a087470b7216c407ec12f01b7151c5c6403d8b720e641c6805500de210c0b4403b8e8e1d043a18b9511421d145c985bf07320e4c09480cb01b6002c01d803d01fa00d40108a1707820fbc4e888ed05f22e7460e8bcb053205e40b69117188e05844b040db87320e4c2df812901961d043a385b1070a014c0c689d103c6036c4b041e38322014c02b87430e821d1c5ca874517261cdc1cb83850aba0ccc55d879f0ec21ef43ef876714ae1e8450b82f905260dec1ab8353069a2a8406e8b050506070415981e303462aca3d0c7410e8e011c0208b2711da0a5457247678e861d043a38b950aba064455d87a10ece21a43cf87610eea0ccc02980570e6e0e5c1c6838500d201c4476815b091e02e414782991542285c14181eb049e18c438e4ae58926064c3ba80b895af209c3c84ad585221aaa568cc831946096c6704acf80be2af2562c55d0b512b0e66d8cef08b2343255ec02b00152aee199815e92a3185c01f861887df1d1c3a083ef0bf625421f7c7470e820fbc5934aa98b521e3442888208ecb1d943bc40fd8b620e641c280fd00420632540c39d0bc20f0a421c8430e861d1416886d494cb047441f815e948b1d1c3a1874113aa18cc4e84843908617343f84a2b83d624f2421c4d10cca056c5c482d11086264c1a89198940701548c349eb823e044a448ccdd19fe138468b43518e8e1d0c3a0835111222e523f8c7450e860b44369475b88ba12e41d787f10eb61eb44d9d1b50355069600881a523620eba4c9c435001525463008a16920b333c2178cf687df17f44fe40db8e8a1d0c06d80d90da905ee3a187410b620e141cc818d13aa1d145cb87370b8616fc2078bcb1992336c60e8b2d02f60fbc470c5a90de22f8c41048918c6e29723b4c2d90bce038401d81bc8ccb0e4c1c282d1004a008c244c2ef056d0d463a387410c6618e452b415b8e8e1d143a1874116922d3c44886651712056c3b48635148a10d42ec8351001612241e086d30da200e406f807a891300dc03d85d90e8a1d0c24480df0da50d464c9815b0bf21d143a08b4d0e8e2d2439b89b3234624140ca850d0de2213c3b1877706a200dc8d788e086a326cc0ad85d9171219943a0874716921d0c5a787690c6a291421a838d072e093c3a28393070a18642e785ef0bd61b4c1a882ef056600a4145822086a30e345c4874502b61d0c3a387411692280c14d8b4d0bf2264c39b89b32346241428686f1109e1d8c3f081950cca0e5c5a787690c6a291412785b90732037415d820f063a2a040b4835112a20ccc1bd49b3971219943a0874716921d0c5a787690c6a291421a88910015264e5c486650e821d1c5a48743169e1da431a8a45086a22443a28b4d05f2280c00587450e822d3417d803b1209212e20683be900746c40d547698cca1da43a088910016346c02b805910051f663a387450bde07d430c4769800a056c332874111221d143a185bf0b620e641c28027004600846108bcd031a26cc2ec816d0da61b4462482d10f5e241407780f101ba2cec15984f9069312c40a9431180ba41aa14bc7690ef9056e3a08b890cca0a5c21a88910016008c01087410e862d3c1c68665072e2e2414b824f02b61d145a687471692264c50185fd086a22440058349188e0c7457283270f5e241428682f904061cdc2d88399070a06344d9834d0de20c443ec884a86931d143a08b4d0e8e2d244c98a030bfa16c41cc83850691056e5c487450e822d343a38b491326280c2fe8665052e10d444885b107320e14005815b069304ac011802113d5056e5c48665052e10d43a08891071a0e5c00580cb0e8a2d343a38b491326280c2fe8b9d05360be41278743169e1cdc2d88399070a311c0b0831d12a201ec572814b0666056c1a4809701ba04140c649eb983a06245e5816d1365264e5c48665052e10d41cb874111220e4c1008861804a002a310c16d17950a5e33287410e8a2d343a18b4f0e8e2d2452286351a1617ec2fe8b11140601143a387411692238424a86650e862d3c5228635173e0cc414b873700fa) (q (ReplayFast.packedGroup 6 0x1e3c08d80eb00161e744ea80f101de2e1c56c904105de072c5b681c1154e021c1ab866d04c50d463a187410e8a2e5c06b850d05f6258c0c988a50e6e1bc442a88270f22046c00587430e821e7402a805313aa1884623429b89fe2e1a06bc4db0e861d044b181930cca1d145cb803b0e6e0e642e185bf0726242c09480d7081e010c02388ef143a0a7424a85fd05f202e4273877b09ea209c5c388550a05035e1cc83930cca16fc3a08743121604a426d8a5d156a258c52b8745172e229401d87370b8616e459684910bf614245fb8cc9001e1b4425c80d7143a0a6c17c86f1109e214442086ab0c6212fc1a88b4f08a6156e02c90c281af2fdc3a0874312162294020800b11de015462380590f3a014c06b8cef13aa2f2c3bf812f010e2164403841889cf1d0c3a085bf0b72135c4218b7489b71d043a1896303261d145cb803b0e6e0e9426d8b2d092217ec28481e707ea0ddc17c82fb10022874485885100821ddc05c88ee89b71d043a18963091b1d0c3a08745172e123417c82fb143a011c485448d87fa20fc33287430e821d145cb803b0e6e16fc2d88b051216143424685fd143a0114477829d092a136c37784f7170e139c5a783b316ea03445fa8ab317dd139e0c9855b01721df43bc87e9108a20a43c785a909ce046a26dc03b092a0a740c98ae4891b1d0c3a08745172e2c14485850d07fa20fc0c9866500761cdc2df85b117ee33f437880d1109e21545ba8851104e0ecc4108791169e046c246855b01d6136c27c8b86960b0ff441f81930e861d043a28b9700761cdc021804711de287414e84950bfa33f466d8ab30dda2b9642788510eee02e2559c7430e8216fc2d884e109ee2e1a0f3c4910bf614240f34a5d94ae1d143a191b494af19943a18741114a172c2f385df0bb22acc57286cf156a2c1452e843514ae258c4c987430e821d145cb803b2346242c0678bf70bf617f4596803f1439295e3a18741114a0e642dc838d00e601dc0b488ef0016295c29f8428960b1d043a18ae50d9e2ad42f385d90bca19943a28b97114a0e642e185bf0b720e5c1c9838d160a05a402a800b004e00942078201143a0fbc5934b058bce176411185df0bca170c2dc8b1108a6016403c87430e82258c57286cf156a19943a28b9700762ccc59685fb18d22fdc0d180cf143a01044854ae58e861d045ba8b0515c92cce2f385d90e861d043a28b97007600e40228ae5143a1b3c2fe8ab5164f068c6344b1184461d0c3a08745172e00ec5a780810c6e342c2fd85fd165a011450e4b05804e1d0c3a08745172e19948d1890b05f606542ec85e50076170c2df840f165a12442fd802300422fdc66484bd02f52b963a18741114a002c55987430e82229425a85b90b622aee02c80550a8d2ace2ec85e50cca1d0c3a08745172e00ec2df85b909ae2dd442185fb0bfa2cb450e8047008a242c477803f053a00ec24a87430e821d145cb82fb0a0a199445283990b720e3414980d112c61f840b4484397ee332425d8cfc8ccb1d0c3a088a50b8616e442186650fe217942ef8453154301640054a6599b633f460e84e3170d295e3a187410e8a2e5c01d83990b8616c41cb8393070a009c01280230042080423f818d143a2db44ea85fd010e2f2a501c22918d127462f3910492c30e7c005495f8aba46ea4a5c4f5021d24d61cf83fd077d20fe2f2883e924f12e436849098c5a1752476c2ef03020a2a3c6c78d12be252c09989268f1b1e344d2812f15fd2286625869b188d218e1cf90548f7b04cc62947a38b7216c42a3479fa2221aaa3c6c131025a272a3b1c03b0e821a6c3368c491a3633c429a8b608afb1d042be89348ec30c3c105457d8e861d045538a9b235629c2081c1c3191903f623784fe81b7019400540678dc6037201dc7430e821d1c5ca8745172600ec48481950a1a0bec0338ab301b61e8c2dc8399071a03f42be816881fb1d043a38103114203f22bec7410e8e040c45087e081fb002c037884281b71d1c3a0803b12121ef44e880f1170603ac0338ab3020622842df85b90b620e641c684fb0016014c02a805901b6258407e816881b7055406780e117be05b45d340678e821d1c3de89d102061d145c9803b12120bec2868743172a22842df85b90b620e641c68067001601540b489610aba0ccc50180d116e2036c07580f101de2e0c06e84fb09620acc5c68b05025e46a206dc7410e8e0e3403385b90732040c450857d001601540b4896100b21ef44e880db01ba0bac1598c03025a2c12033c1030e821d143a38b930076242417d850d032a1d0c5ca88a10196218c005811d0f161e343b087630f3e1ddc55d896100da019c0378a5711da056c14a848f0171285e2ec87d89407065453248638e861d043a38b950aba15544b080df16e120fe3a2874321611f8602a800a8fbf0dec08d87e10f9f21443c647bd82061d1c3a088a10f3a002a3d1c9610aba033c55d883f02311e863f0837a8f3b0e640298a028afb040c3a387411142002c3a387430e820e641cb838500ae014c02a879d0506461c55089d1010a23b4035806902b6187c1a88cb10afa323a3cec7430e821d1c5ca85b90b620e341c2805700a6015402c831f0a8e2f64582870717191dae2ed86168afb1d1c3a08397070a020c12c8283154108ae378918906f5040e3a08747045600ec48487410e8a) (ReplayFast.packedGroup 6 0x3743718a9497bf01a42e8800a901f203c40d87cb16ce08325d7c8090cee20d642d8834974f43840e44b9f8bf6283a5cec4b7172b430c27f4b939a0a20fc6674b8d96f61c045be4b87a0ea0bba5c1cb91142a18045924b758d82345a5b8c70d0e0e01025b6c2230b92342c11481bb18d12d9e385870500812d3e3608d0e969b01a42e8906a94bb33a464d801f1a26202442d87f7079629741f88cd296932bb45b08b438e022d7a59ecd1508b2337259dccbd16671b0465c4b2d8cde1d04880870116c12c162e885c9077d2bb63a1874115d22bbc37f8aec95cb2e241274a9b8dfa2bf252ecd2519d2326c00f83cf09c22972533c74302b62b8c37f8ade94a702ec03e4a23885e30f2034c05500d127563a0804115361c1c538406980b201a2468c66911a2021c4c0457d944619a451040698b92173c3a38743160a19741c68057070a0c7c1cb89d501062b941448a5300d2310c51e8cf519f633c412e857d061e41dc0378a66960b27540418057160a016451e4b0580b22c12593cd2116231b0468e4b05871a015c1c2831f072e27540418ae50512294c0348cf500da15f2572c9d50106015c02c88ee94a701544ea808300ae10444778a5300d22b661cb8083070a0a2420885b90b620e3418f854715b22b945348ae904ba2992572c4110b7216c42a383990106461c22f8a65133a023c5354ad9882216e42d885470732020c8c387430e82298c12e845f12c62a345458a850e021ef24eac05313a92b1641f8cec93ab27545628a5380ae10440298a3d8b8616c4477848293ab014c4ea466d8d3600ec36d8a528afb310c67d830f0b7216c42a38a3d0e8200ec2be866d15dd27564ea8ac580b22f1255ac3f10759275602989d4956707ac0dd49d580ae01a420888ef070a01545d785b90b620e3418f854717b22754187853515d12a9e885820a8cdf19bc336803a94cb312c29a8d2094c7312c1878d2094bb20fc6844a5799f61b0467b4a3d8e4a33da467ca1d117e023c4674a1d810e02244bf49d58e820e5c1c28bd1175e2f6422c8535178217d41458bd50e4a00ec3368a9a92c71d1c3a089bf137219ac4bd48e78d8a32aa452c5350e4a2d82437cb41167a18d451f484f914a32f23cec15b0e8e1d0c5978669147a18d4598406990de170c2d8839707260e341c2805900a6329c5dc88ef196a120c144845f12c632c4034869b195a17bc42740698f3a1d1c3a18a8713722d9404288e700d601a45978639148d258e2e785c90e8e1d0c227865a91df173c2e185b111dd21be2e785c30b620164029886f11df210c2f8847e90df014c5dc8059194e21bc6568c9f0e8e1d042e185bf0b620e5c1c28cb509060a2422f88ef1946103c1f8890b94e62c5c3358b1291df0e5c029838505120e4c1c685f5109d22963928cb890df0e5c1c9838d070a17ac2f78285109f44e465c8cb50e82170c2d8805900a6329c2418bb913e2117c54687251979212e0b680150edf025400190a70edd210e3a38741072e0e14349868d0be60a0a420c19301a20bdc08e4821a12a20ea400ca6321422a4a3e9d04f040d1ebe09280e68f2f0e8c0a984b70b2206323c8c3470e451dfe24b91688efb127c2b085c68ef71cfc3544779804604523b9c5db10951dae2f083be8ccb14442c684990b8d188601480a6828b16ec2d58361031206340a2906a82bf064c197815e8a07064c39d8ac4826b000c3cb813489cf0e8c88d44db9a1a096c64644bda1be071a246c27304410d463a387450bda0fec3b5434980ae002a14dc5e321810a462f5861884c711040f3c05900f505ee42380d7904e1dea020c7430e821d145cb803b0e6e199406b85f90082468c485819505f61434378884f10a21ddc0f380378e8e1d1401c8037078102d614e84950169010606b804114ae1f642fc87430e821d145cb88a500761cdc1cb838502f6242c021804711de28740cb829d092a0be405c877b0016209c02b80530f82211c14181e50d5227c4553417b81ae17e43a187410e8a2e5c01d8737032a0bec28686f1109e21443bb817b03cf46bc477417b8e861d043a28b970a1a0bec0ca80d70bf21cdc3788855104e1e4408d80eb008210141cc85bf0b620e1405d818d13aa03c414d404194ae035c3ec85f90cca1d0c3a08745172e00ec3a387370b8616c41cb8385165a0f0430b84910a1217b42f580411216012c17d80bb0de21214145884f16da2a9c428866d0522210435440418e861d04452803b0b8616c41cb83850f5e010402c80570f3a014c477847d050627545b68aa7010a19b45e840d782f60e3433285b90732035c0b480550e861d04452800a82f70e3433285b90732035c0b4805514ae1d0c3a08745172e00ec39b85b1070a468c485819505f6009c0118021031a27541318b2d092217ec0f38bf7183a0e9407880ef20c205ec2738b8715b212f45ba82b30691098e01180270e861d043a28b970076170c2df85b1081e00fc41f8a1d09f217f453240d78e861d043a28b970cca035c8d1890b05f600144b1803b0e6e0e642d88385004e008c010818d13aa098c59685fb03ce2fdc60e8bcb074a0344078816d09ce2dd45c38c4709620532131c5c30b7e123420740d789b61d043a1896303261d145cb88a500760e4c1c280d705f614341a885fb0bfa2cb450e804511de0a7424a80b90ee61de443788450fa6)))) (q (q (ReplayFast.packedGroup 6 0x22404788bc959b16c42dc85450b7e13dc3a387450e8209445658a93237a2d745ad8b610dbe19ac68e4acb94c21eec69049d78e8a275a4fbc7470e8a27da564cac919712a563a3874520a927b63a28add13d92a4e67491e31a492a465658c9694f3336c68784e119f929d66418461192527f61c68385063d25f63a387450e822a0c5488a95152625f433480871a1a23344ed85fb008a29d24efcc1913fa3382081c10313ca34124ebd1a314f2277c2fd89d693cb1b1469247bb8e861d042dc85b116b22d5c58c87010a8a0c7457341038b7e16c427b8b4d010617242e18397070a040c14189e5090a078c40082db18f6446c5648acb21721eec3d987db10b620f43e290f9061a41e45664b438e8e1d0c543863515152b365648b4d041217242e787470e86088c32e8891045216e42d8839707260e341c28acd18ea150460c8b4298f71d143a08a950db62a4a0f1c1e304b2098465a41e383c631ea4f2d0a713c92b3656485cf0b921d1c3a190470cba2244104822918ce13846304acb990613846454ac9995613846514a0d969a336c6468a29174d27e63a28a0d13f128a665682591919279608185bf0b6213dc1c9838505de0aec8e185c9061a41e41cb8385169a020c14188010b9e210c22a88ef0bd617243a387450e860e4c10090470cba45a45148ac9159a2b2c4f286350bfa342a8b4cb4d16f245a400c91d5879e41743e25169a2d231ec62b8c8f0452082a8b4c25905ba3032823c5cf0b921d1c3a18397071a45a412741038b9241e40814c1988be118466b4b7f85ba1b0c60c4b7999060b7460948d791ae02144c741038b622d3404180690b9e17243a287430b720e5c1c2810304a20a2c34491f1043e0c742a2911d20be0e645a68083230e16c41cb83930bd608042df84f70ef2470c5a68b79191a307467782dd19b6116c5d34b798e8a28445bf90470b6216e42a2874523aa1b848de8b78a3e30e4c1c28103041e47be15d91eda14e0bba8f5c701143147a63608d12a3cf041400551e389c234228eacc9b05ba30b2081c0690b9e08840818b9f85662e7a8e2c5b10b86020c2428d2119c233d488d845b1631446e67084e11a012e7e3a185c90e8a1b4a506c745141a433c5cf41038b6216e403485cf04420c742a285bf09ee2d3440081030cce098464191d51935040e03485cf04420c7408185eb223527f622d8cf4820716fc2d884f710022d3404187470e82170c2fb869308fe01a42e885cf0b6216e42a2842923ce0e5c1c982010016040c4f191ba8207040c01191e30e8a0fbc37086eb2389040e3a2874123d20fbc08189fca3cf170c2df840f0766479a8f4c6e10dd62c728f3c5c9219127e65068b1d0bfa27e28f2c72501ba0fbc8f1cc8d05ba30728ded1e3237a31128f1c5330a5e310a850c7470e8600ec5c5870115f12d365a690a0a3831b1467e51a9885e332286ac3cf0cea2d7e41b87f896a346a46744b1f8e121bf45af4a8f8e8e1d048e08c4719fa14cc5478b7d0cd62dda485c7470e82242a58cc7430e822d5c5ac86ff16a12bde3a1874116422c6437f8b1e95eb007c86a904295e71d0c3a08af316e22bdc37f8af496871d0c33b8aed16e22d0a8e9d1d3079d47868df87f8906f212441b51df8a622d428eac74123aa324a5c6c7470e82347467b8d0508b214bc5c651dd8c66056a8edcce90d8233928eccc4719de415e29a8418971b415c5424af38e861d045c68af2a3471d1c3a291a2a3af07243acc0030eb21ee256ec5fd15b92e9e00f8ba6a31300a48c451d5991630d439284e10a662df28e9c7f923a31c948dfc849106e19da66ccd1d09d2309258dcb1b19b2339258dd1bf1635473e3358b6294c31d1c3a08a6115052e163a2874100762e142fd8b20957f2afc8e6c6e116a92dfe3a3874516fe1b8456451c5a19e283a8e1d1bf19b333642728c12a3830fbc4ed866b141946fe27084e9183128363a38a0ca3771b0c67e51b185d604528d7c4e3003a2b4a8d5c6c319152e0e1f786d305661b9c4f14b0188aa09443494adb87de1d1c3a28b2b0e0227b4580860115b52cae3a387450e862e0a58dcd0509c630a2506ca0d219e2c6a50dc5b10b7e13fc5ec8bd117962f545e08bab0e4a13a450843ef8e8a1d0401d83ef143617fc59551a98d8a33624edc7470e8a276a53cc5fd0bfe29e25b6c5cf0b921d1c3a18cdb191a007c1e787f710b61f1410382230cba2db28d1ca9d13ba180453b519b8ba214fc25b518983020452508c7450e8200ec5c285fd142145a6223865aa2371b0c68049db9526276c2fe8a90a22f00742748ad295df19bc3a3874115d619ac577511189be0722885c10b001544162e487450e8641ea569c3cf1573000c3fb885b0e992ade36086c51a09278e3a3874513c62b4c55b85fd1571430669290b18d863422832cb4f1a2527a63608c9693cf344c66d8c47003e0c3c83249e38e8e1d144f389e90bf6278a853c0690ba2430a850cbd90d822f5282acac9208f27942fe8acaa08329b43808a9e94131d0c3a08a8d1516281e38086ff21d127de5038a090bf627da50dc7450e820fbc50d4c3d9a1a2b0c5fbc7250ced20063a28741100129ce3a3874515122a1c2fd8a7297eb13a460e4bef8b6216fc27f87470e8234846928ce9233e30b42748a6196b219ac5a9480190022fbc37086df14c12fbe3a087451002) (ReplayFast.packedGroup 6 0x173c10e85d10b62170c24285b904420c744b48547084e01d41cc91870b7e2e541ed87450e82235c8e68b5892d3040c2e885bf0b622a5425b48ef807217241cb83930bd617cc26fd07904010f6e3a2874107b6427406e43db8dbe1bac560403996aa0f6c01c85ed20c900e601c8103169a020c03485d10b9e170c2d884df090a23bc4b1c8bd108716c42e18b4d010612141cb83850506078c4ef86e319ee34945048cb88dc716c42e18b4d010612143a285c90e861b8c1ef905f108523be5a6803909be078c2d885c3010612141cb838505061d0c3a0838d063e0aec16d87b3151a2a2c53488430e0234923d9cb4d03c629d400b81c90f66216c3e288ef19d2118469048ef92c60e341c2831f11de298c18784611881258e6518461196923be0f18397070a020c14187470e8229b45388669041a32d2421c7430e822a345458a6922361c0464d8ba719d1137e08183db00720e5c1c28b4d01060a0c3a387410bd61a4c4778c8d195a28a422a84df23361364506911916d9137e65689fd09be279a1edc5f9072e0e1401c8b4d01060a0c03485d10b9e258c42181e307b617da4b1c397070a00e45a68083050628f44b185f107a6078c4eb496392c6040c2d885bf152a466a4b1c385007201a42e88393071a0c7c3f5c2bb21860bba033cd0d19b61c940338c3c8ddb338434d8cdc85bf3364274869b1841019e06e883b21fe1faa01ccb55169a020c1c2839700720a2c2f582df191a17c46418689020601a42e885cf0e8a1d0c1cc806719360fbc1eb845b190e109c45e918712d2278c5cf821f15b601d437685ff0bf6258a376cadb07de1d143a186ec92d32d3404185cf0ba201a40818385072e00e4145868905be17c464185eb191a019c1eb845b190e10ac64b83ef0dd644144fc42df8206173c5a68083070a0e5c01c828b05be34942f88ce50bd6343c34480690ba21d143a1839900ce0fbc1eb845b19ee109c45e918712d2083c03a8adb13221bb637689ed0bfa1c044fd4991820612a41f88b9292d30fbc0818d25095217243a190d90dfa2e4c1f889fa92c747ac4f948d99322021c46c42df969a020c1c2839700720a2c2f582df20c91fae3a28741213e0f3a033c393070a429c03382ef23490b7e1c2839305be0c748f742df969a020c1c2839700720a2c2f8868900d2174403382df0fd6258c88582ba92c72d340418385072e00e4145868900ce17243a2874317051fae5a68083070a0e5c01c828b0d12019c3ebc3ef0dca27e2376c9ab010e237a1ebc74713ee0f5c30085fd16250f5e3a3874516c617fc58a42df87de16fc2d88393070a13fc177817d82fa27e2033c1030be217ac03485d10b9e170c2df85b90b62103c85384ff096e12cc2a383b3084d00e60818b4d010601a42e885cf0e8e1d143a08399043a00e403385f10bda325c6878d1d04c2275c1e9916908be33dc21388bd00ea461c468905480cf00e464b85cf169a0f5c01c80690442020c3a387450e821cdc1cc85c30b620c748c38067090a17dc2fc83c10efe339462783eb08c22a3454489d912f62bd41aa82f902da0b7c3eb87e910ae1bb2033c7470e8216fc2d885eb00cd0f5e01c8c9700722d3413083d70eff17ac68e43d7807217dc3a387410b7e16c4033c6931a1e2a54672845502062d3400b84a9010617442e485b1096e12cc3bf84b921a60f2c3fa88590fd62e4c2688b89075e2ff40068c72807300e403383d707260e14177803117bd0f5e2f685f1020620041eb84f513ae34348f28d12919320fc20748bd8a7e10aa371ca5f07bf1d143a08a8d0dc22a22033c03907260e148f685bf0b622a544004039807217b42d885c3169a020c2f5848500d2173c11085d107320c748c38067192629d461a896302da430c6044067969a020c03485cf04420c7408187450e8e00e41e083eb0bda16c42e185eb090a08742e885c90e86005c1308ce100ce13641e687f710b620241ef907b08550f7e4ef8cf514ca1062033cb4d0106040c1f585b10b86121411180690ba2173c2e487450e8616e425b84b30a8e12e4213842d0766333411b8c6f236a46ca01cc0390be22d340338c93191a326c67e872507a60fba033c069007217441c9838500ce0bbc018800a80cf01a42e7821d02060e645a6808304420c748c385f104c234341ef85d10e8a16e42d888bd096e1b8c2a3842700ea232436f8066917b17c408183d709ea278c16e8c248dc70e645a6808300d2173c110831d230e040c2e885b90b6212dc45e84270a8d0f7e03485d107be002a01cc0390d82326a01cd1e907322d3404180690b9e088418e91870b921d143a18a0f20be00e41f7817d8dd6278a01cc5d1169a01a43a2800b0072232436f86e302f9232646481c31322021446c48c992d202144644a0f8b6216fc5078a95a14e13fa507c74507260e1450890a705de2a540e186e1141d45a63a3874513b22a242fe8a86a2371d143a08a8d0dbe2a2282ac03b154a17f44f043db93ae0f6c0054cfd8e8a1d043378261191a325c64d8725191700ec5b585fd1415040e08180690ba231ee013800a983346ec6874b5d8a66270a081c10316ab01a42e8886092fb336c2308d0c917b2d3403485cf043a25f403a88bd11c726d404288e2940b1d1c3a287430e822b9c5a98b5916aa2d5c50285fd0e02344a55fcabf16b12b7688d8d1c917b)) (q (ReplayFast.packedGroup 6 0x47241e547b38b9a430a27cc7b300ce17340e085bf0b6213e23fbc011075d1ece10b806500ce17342e581c104ae0e5c1c983850f660c7411082bb170e0a2a3d9c5bf0b6213dc10b806500ce17342e582570b8616e42a2911d08521154242808918321ecc83a8b1a8f67007c1e78af70ffe438c00f85cb03820e5c1c990cf13f2071410082510362087210bc2170ddb336c12b8ce100ce172c0e085c30b7e0e5c1c98ce50dda1c9414d85e10402103c1f7421780ce1ecc2ef82168f67170c12b85b108fa019c2e685b9063a151c3d984b5096e0bd426c87f713be210c1888bd08fef007c0e083cf0fee1ff442d881b10121ee48ec83d703ba0edc448c1c7111f0b6c15b47b384ae019c2e685b90b62151c8de87b313be0f1c421c45906222f123d9c5b10b86095c23e87430e821d8e58f8b6087bf0e8448440b195da2dc405843c784ae463210ac03b0e8e1d0c1ef40b18e861d045a440678b86095c2d880b10c5a11f431386ed078e019c1d181c10e8e1d143a1831d0efe085c67d8d211a4a344c68d919f042a1a6c5b186df20f62d4a10bc5c304ae16c423e87470e862c4410b8d0f19ee345c22c869b00760f7e575870116c9085e2e185b108fa07043928b4f042b00ec3a28741072e0e4c34d8cf108b22dac2fe81d1141502c61e383a30dc5019e1e383a304ae00e43a385c30b7e16e42d885d50c4e18b423e8547096e13fc03382bb021604240588c5319f634846898d1b233e1a6c5758b5b026626e2058c2570c5a07041cb83850162085c835828a816316e42d885470b86095c23e80b116220f7c39289d515de2dc459640b180ba02c2033c039078e0e8c2ea862d0b86095c2d8847d0c4e07043a387430422019c67d8d211a26346c8cf869b14ba291c5b286390829019e01c83c70746175410a82190b6216fc2dc862d0a8e12dc27f82570c4e1bb400f87450e861dc483a83df20be019a1efc5b90b62151c2e1847d189e2f5467b89df04c214d454240678b8616c423e872501ba0f7c5e5897d04c2019a1efc03b0b7216c42a385c308fa1d8c34d83df167a33c23b8c25716210f1e0e085b90b620f1c2e9862d0a821dc43bfc06107260e1418e82bb02a6479c177477184ae0f1c31387710ddb33846728cdb19d21bb4392803a8ee316e42d883c70c5a150431385bf09ee095c86091bd0ee22bcc8508add14f21a6c4484771878e18b42e987450e86086410a905f0b86095c2d8847d218216e42a08b8d0b7e13dc4008acd13be19bc8358bd0878f07042e185bf0dc60e7420780090742095c2dc85b1072e0e4c1c28541078e0c740a9822111da0aea1e3c5b90b620e842a08741078e33846728ce90e4a46f444e43c78b7216c41d085410b8611f42df84f7218246f44478895078e2262371c0390ba9027e8ce809f0015115e01187e087570fc41d542578b861d0401c87470c561a342d8868f04f611fc0328257063a24041c983850576115c17746a98bb21752304c0111095140e40d877084af00e43a087470c561a3c13d868d0b8616c423f80650742430c01c85c30e821d1c315868d0b621a3c13d847f0742095c2ea89010b7e13e61c9838509fe0bbc25986cf056d137e27483ce876f0e5c1c981b304010bd62e185bf076e103a12bc03912021d043a3862b0d1a11543478251073209ec8c382f504ae170c2d8847f00ca115e1d090c282fb05f41f742578b7e16c427b85b90a8a2c6c12b8d051a4a30a4627816d16b90bd65e486c317a9095e58d8393070a0bbc2df85b109f20bd412b91aa85eb31046098b7902da263a12bcb7f174d07465c482008113170c2df83b5081d01a60d786d2807300e403485d1011207440054103994632b41f88c9e811301a42e88c7b11de040c5a6808300d217442e785c30b621214044825713be22f44fe82bb05b61eca12bcb4d11de02242d885c30106121408180690ba2173c4b18b4d11de02240f185b10b86020c2428743070a0e5c1458a8b0e822a342e785c90e8e0e3418f8a6904ae1c0432e8a211686346a12bc38d01120e14477831f057200e442181af208d022647785b10b862d340418485070a0e5c14580690ba2173c1cc821d04420c748c3808904ae277c213807500ee0bd422b877f08c2339222bc069169a020c4778385072e0a2c2e7821d00720e4c11b820085eb1d145a68083070a0e5c14582f50072173c2e885b10b86121403489df0856040c2e487430e8217dc2fc860908ae021c46a86df20f6233222bc74505ea1d1c3a187410e6e22cc4c38981130a25e44878495053a15fc46885090a061aa4330882285eb260c04388d284af02245a6808311de0e141cb828b0b62170c24287430e822a34545825704bf1bf4692425781122d3404188ef070a0e5c14586e281130e645a6808300d2173c4778385072e0a2c110831d230e08742d885c3090a00e42e885c90e8e1d143a187410726238c4ef8a750112023c337842704be095c5d08ce100ea01dc22b88c51152230446388c306660bd43bf84de85eb1b842fb88b70bf20acc88982f51169238e5a688ef11c6325c1308d1c91c70e645a6808300d2173c4778385072e0a2c110831d230e08742d885c3090a17443a287410b720e4c4b48547084e01d44c882ef11d226ac36f910b11c526ae4df808511d523a64dd808511d126460348b4d010623bc1c283970516) (q (ReplayFast.packedGroup 6 0xe43a0868c8fcf0e74834417f832205fa05bc197016d14763a2851c8f231d0c3c8476b873a1daa05ac19701691f5e39f91b88f7f00c48c8476780721d9a3d9c39d22d51dfe0cc918a8ee70e748a547718cde44020b4c19b02d10efe1ce83be884f0e84213418d833206320c4c19903111af63a386bc8d771d1c35d46b98e8e1ae235bc7470d6d0ef61ce83bc87870e741e144b3874612ca1ddc39d07750f9e1cf83e687c70e7c1f143e5873e0f9225ac3a3096912de1d184b688570e842154129833a04a2212c3a1084910a61d084288df71d1437d418b8332062a39ac7410e691cce3a087328e631d04398472f8e821cba391c7430e451d8e02b88c48eab0e743b944bd80ca4472246c0671945121e2f989008903008c4f543db90a21efa1ebc37b0b5245543f343c786f61fa43f343b7830202a217ac5f108f200b41f4428d80a6294a143c1812339095e00081a8842f121c2d78480813f0a1c1c0828c80cf019c04f82170b961f6204fc09f0746019c12b80390e82170c2d88397070a0edc6708ce919ca320c39285d90baa18b417a847d17820a2c4ef826115190ede1db862d042d0ee614d866f10010ede04f83a30b7216c41c98385076e151c18e82bb08ae0bba1dbc21705ea027c01c874500ce1d1c2e5861903ba185c1f585c304ae16c423e83a30e8212dc3bf84d9076e0b6c0e88c971936324c6438c35176a29d445243b7842e16c404f83a30b7e12dc27f82bb0432430a17ac09f074616e42d88393070a017417a8547063a1faa17ac05d013e0e8c2df85b117390b7e3928cfa842f027c1d183da813f027c5a841d1803e12f204fc09f00ce172c3ec85bf0b6213dc2dc809f0c5a15042e1825708fa174c2e5877f03a20ee417a8755078e116416f409f842e16c42e18257013e12141cc85b9070a0edc1d08065084e10ac2a2831d043e01dc0a5800b005e06321dbc5b10b86095c24285bf09ee0e642dc83850a820f5c1db88c11a4a0ee414d8061063a0bac0c6815287af16e42d885410b7e13dc68e91c517a1085e04f8257070a0e5c14585b10b8612142dc83d707420194215821704410f5e04f8257070a0e5c14585b10b8612142df84f707ae348454988c114c10f5e1eb81d0813f027c1d083db80ce00e4354409f8b7216c42a085c304ae11f402e85bf09ee07441eb8a9319f60ee48cf831d1596224c04f43d78b7216c42a085c304ae11f42df84f70e861d0417a83c708b202c418e91bd0ec50f1e67b84e119d90b7e2e182570b6211f40338039159a435a0e8c257078e3482033c06723b5022602e848c80cf0b7c31680650742074403382570072170c2df85b11a4a34846898c9b0baa2af42428bd9084e118404483d709fe0bac15d802f0072210a1ebc29b0e8e1d141eb88b70396298453986df239d0ee62e185b108fa33ec8cf83da85bf019c0e88c9b0b86095c2d8847d0b7e349467d82df233e227415d82eb09fe30b45f784e91506072c50242df83a2349416f80671936170c12b85b108fa16fc27b83b911822a4c56583db0536072c18e8a0487b716c42dc85430b7e13dc67d8d091526477c62943b98b7e16c427b85c304ae11f41398cfb1526467c56542df83a2095c690429b87b61d143a08abe83a31dc416f829b0c5a01940e883a304ae00e42e185bf0b62175455e8485084e22f41dc87b309fd0ee62d883850732062c04483a309660ee43eb88c3805e46c23ebc7410fae231c2308bd5177a230c39283f116411f5e6878c1d0e4a13a43eb48c78b620e141cc818b116e1c945ea8c4f1852333c0b683f1134d22de3a2874100762dac2fd8b16853718b403385c30b7e0e5c1c98c8d192e1c9401d869b191e0a6c10083ef081e178485d48b58032423216fc06703a21dc42e182570b6211f445a83a30b7e16e444e82bb05d613fc25b854700c22af44608215116e231416f8bf51a1d0b7e34d82df1a2d2316313823f043d230e5ea84e9175523064ef8459178922de3a1874116ae2b9c3808b58916b1d143a085c30b7e323464b8c870e4a116401d8b6b0bf6232458b489d874600e42df85b90b620c742a384b709fe00bc175884383b6084c00547d78e82170c2df803b16b211845e58b850d36103c04490bb17991eee84484188eab16e42d885410b7e13dc5488c8708b22c62376c75500050746376862d0f760edc0e847bb8b7216c431685410c4e16fc27b82570e8e1d0c6808add1a2a33d4579852f04222ddc5bd863514991bb61e381d1076e0e8403286ed16361ece017800a8ddb00e41e381d1076e0e842ea80650b7e16c427b82570b861bb41108273057612140e582eb0f76118450d46ed80ca0e8412b85c30b7216c418e8545223a10a4242808904e600ac547821d0362195c4c9448984e600ac0ed43b78b7e16c427b825700720e642e1847d05ea2c6c01782eb03b6045413991a5230d0bd62dc85b10a821d0458c8af308b20c7467b91bd0e4a2df20e8c5bf0b6213dc03383970726323464b8a910e4a07445084217863a1512033c0670b7e16c4376884300ca085c3d984fe842f070403386ed042e34944218065076e344c2e684b305ea1f5a1dbc393070a0edc3d984889087085c68982570382170c2df85b1072e0e4c23e8cfb233e20fc5c4840f04020f5a376d0c1042f085c37644f98bca103a10bc4f900ce085c03287b28ffb) (ReplayFast.packedGroup 6 0x467c2a3831f0a6a0c3c535421583d629da023c0470206170c5c185b1170e11f41fa839d00ce00e43a2874104aa32b465e849114ee078c5dc8021042a322a248ccbd121600e43a085b1070a00fc02282150922020c0f189ab03b60bac0c64491a14a2ee210ac7710e8e0e341c2866b0dfe08543ad8b5a84ab011c12d85c3170616c45c3847d0ee20fd4485810300721d143a0825514ee136c64d86fd1915095612e82550b862e0c2d88b8708fa1dc41d280670c621d040228a9d0dfa00ec4758495089e02dc0ad87750ab2204a023c1030b862e0c2d88b8708fa0fd4485839d00ce18c43a387450e861d0439b8a8d150e2a2c544849122d21a7c01f8045008e232c47f819705f6206c5b58a69064e0d3c1e3886b0e2d2dae1ce88b7871a0e143f0831e90371d0c5458741151a0e341c287010dfe29a4542875b863e052400544918b862e0c2d88b8708fa019c24843f5970e170c5c185b108fa019c1f5875b08b20fd45398491995a282468943f58eb6116408183a50b862e0c2d88b8708fa22dc5d586310e8a1d04248866b10362dac42385090fb60fd25d5cd1300762a963928d0e916f170c5c185b1170e11f43b8875b08b20fac03388b70dfa2a7665e825d214a2f623adc3eb0b862e0c2d88b8708fa336c3ad88b719d21c94672475b8e8e1d0c337875b0bf600ec54f86fd19d11d6e33787470e8a1d0454e86691549040e2e18b830b622e1c23e85bf081e1d6c4858103174333bc66b83f11989040e2df85c3081e2e0c2d88b8708fa1d6c4858103172b33a466983f11a25040e2df85c3081e2e0c2d88b8708fa1d6c4858103172a2e845de8a0908be2eaa5dec5bf0b86103c5c185b1170e11f43ad890b020609745d5d0a517812e862df85c3081e2e0c2d88b8708fa1d6c485810308b20fc4504825d214a2f2a5cac5bf0b86103c6608cc908b229cc45b86fd0ee11d6e5c38b83199a33d46708d0d07e21d6c6378b9517420eb40078bfb049627425d0c7ef1016105c6908b9f8e061c240204b958e8e1d0c216824b0c3d1d6e5c18ccd19c20fc43a287430022177c5ca875a93671d143a189b2972b00e40f081dd14ee324a5c6ca4b0afa289a525c66f0e8e1d04523866b149529ee3128059088e109a53bc02503ad242e3a38741121619bc53b866914f52e1e2ef83a10c4a1b8a5c2c5e30ba92e0e01c87470e82188c3474b7f8c461a325bec625084d2dee434871c96f30c0c37d4b778abe151a5b6c05f00152d9615286ba96c300cc0ed4b5d86d6062a5accbbb177a171a5abcab907952d561f5861a96a3116420a4ac195821fe25a6cc1d18360e6a5a4c7190b42459a596c42f07622c8620b84b90a4a12d258fd0ed04152c6e16682b89633136458bc4b909652c562f585d496270e8c3f04af78746463a09bc6ed0f3204da576c33d053e0e6a575c5f107c92b9e8768208894312848b64add89ee043a56dcbe30de1230600c88c095b3006c0e34ad589360f923eec7dd0e590b4e169893c942328444084ad1882a18dc33a4acd8ebe20f23b9c40d0ee52b2e3a88a7510162312564c46907fe0f920d3c2bd034d230622d88c09583416c10548c191820f2a55fc5db07f60efa55ec4b9134f269c1d84a958bca41fa462c3eb11892a4e29284d9096d2a460068dca951f17941df4a839e9a09646b94a79899a12ca05ec0bd00f129d64d383ac94cb43fc1e74a6189421aea52ec49b0d75294e34d8604949b17bc1368a3d83e2075a44ec30d113928ae0a6819b22b928a628187ca93d700cc4f54a21a132105250dc2dd00360722508c75f0411283e1fe915e941b0fdc1f24a0b8bda0fec1f24a0584ba08224f5c5ed13d50f2622c83c893fb149420c49f784b2005c0e449f3a0a208224f6c01f079927ae1fd83e693cf08a447d49d9873a176c2ea49b9a10a10524d3d0830005264612c8208931f006422d908b08290b5e51581eb05ae075c0ec83650735260e0c086208a431484073497d861a082a426c84d12f3168438c496986ce06324b1c01d0799257e24d895e918b23141f2495f855e45b2484c42f09764202480c4d908aa0fa247dc7510006416c85788ef841606b4476c30d10b523a613f81d691c70bac15d48d58412077412881d691a70154468c39d001523361ce90ca9193047c07148c7904a21da462c45508291d3e00c845b0e9e0f32460c415117b0fac21683be914b1d3482e83cc90a30064428489d80aa05840a84859873e2162449c3fd004e012a42dc2bd0571216601887e090a3116c1e7484984062b620c9c19312bd211639d8bea9087199c46044df803a137a420d17511f520e601c9158906300e486b410380ce040a416c063117920ae0338ac89053141c420482780ce2b4240dc73f15a91a9601c86a4900b0c1489d46f18e7a1bc20aec19302b91cae39c872a8e5b1ce439647298e721ca2377c73d0ddd1c5e39d87168173065c05c46ab8e7e1aaa08ec195023904660ca81188237065408d47198e761c6238ec73b0e391c5639d87148e371cec38d46a78e7e1a9a3edc82710091d763ed875c8f0f1f6c3c3479b90361e6a40ac84510291f4642287d08f3320e43cc4823909220c240fc85b1059207642c882a8b5320a42d447eb904616a23f2c81f0b511f8e40e85a886f71f941bd47498fc60dea001c74900051d763ae80028e9b1d3400147e98e8e))))) (q (q (q (ReplayFast.packedGroup 6 0x2ef440390af073e00e45e085d51a4a011c3a28743072e0e4c1c683850c5e1a144f18b8903ba31d44bc81a70da52f163498d20978308448604bbd882a33ea5dac45316892e860238d1b085a0efc50c4b9780660f9a4fcc2370375278e01c8393070a0fbc37386e513c627e41ee84f503ae0bba5c7c1e317a12dd6023919896e7016c8354b3f885a24d450c4b2b808e346a583c6db0e5525e6023839707260e341c28d1b18ea08a465e47e592f21f92581c39f06212c062e185b1090e09cc241409d8b8616c4342809d09052a2636d8d2494b717ec01d86db04223492511c039113d286667d842f19a5227e01383e48423084401d86fd113d228e5118c42913f08443a387430b7216c444f85411145227e3a187470422227c01c85d507d6286431580670072170c2d8802707ca41bc2414a198e861d1c108889f007217541f58b2b008e0e341c2862f16ce2c0c18f89d50b8616c48378b130ece11fc35248a3973e2e2a25fc6fd0075084602385fb097e08445ba85fb0c6a011c3a28741072e0e3437e8ae514b5084601c87450e82019c1cf8a590c6a2d9c37e85d5160e084452d44bf897e17ec1f58a191146296431b85c30b72011c3a18745151129660238b7491471d143a18741172e17e40238a591146345c3928d15008e1d143a18397071a2c04034824e91471d143a180470b8616e434d88a315132d2c5448452914710b421783bf11463332534ca6915892c061cb8393046e121c1004ac58e8e1d041048b010831228e3a1874514b2228c0238039072e0e342ea86d30c56276e0d7824e897f17ec1f585f9008e00e43a287430b8616e45628ba1198a114c1cf802707ce12fc5a583a716e6276c5cf8b8e897f011c67887450e8618d43198a4302b61bfc59f89db097e1b52562c6c515892eae8738414971b07840e24b8785d6043250cc3eb0e8a1d0c59585ff0bf628625c1c44f0ed5222e008888a962311545d349db8b7216c42588540808f011c58886c31a49011e5888047072e0e1468489db0c46189c8d649db8746276a5bfc3a313652dae16d82bd056d2d6e31185d49423284420a4b1196220e7c0238039072e0e142ef8b5b0baa188c8d6484f909e32d25adc5df00722cce31385d496231b040338b87008e094467b8cb916222d9c5cf90e896232e1c67b80390e8e1d0422a8b7f216d1a7e34f86a695ff34341f88ce095e700e43a38741072e0e14142828308ea1a3256cc16d01291e9e3d383ac954b077484d4a9f80721d1c3a0846d0d191b8e1cb8385005a00cc14540478bbe011a058c1e115b1011e0588625008e0e7c3714a1384c2005c0e24a09804e0f9a058c047073e00e405889e18c4e26ca4b0c03312c12776313823f00ae08724edc0391367177c2ea40b1808e00e43a387450162175c4f840b1971202c463b8cbd1412011c3a38741072e0e4c68989b31936080412d81e113ae277450989e10cd245a41e889db0dbe34924d9c5df153a2e2401c80470066075c0ee80b119a631dc65e8a09073e1d1c3a185d5136610b430f822321361eac82d820904ba41bc5ec49b381622a746698b8918ee004454f87f3219a26ca54fcc7700221d143a18927076128260588b831a4102c60588b83162127a684a84168163011c4ea80b08f471d1c3a19040816302c43a38743071a0e1418f87a313d22dc437f8b030cd629ba4f4c743214219ac5048a6a8163011c0588385071a0c7c4eac39f00aa31ea272c5a10fc902c615d8b33008e0e7c5c180390b8616fc2d889e900660bac05884fb07d2120c8c785b90b6215042df84fb15e61d048de8aff061e313c62284e5180502c64f4804700660e7c5c185c30b622a7c3d189d50cde02c48348482953f011c0198b1282f705ec05a49e99666011c5c180390b8616e42d88393070a0bbc01889e904b627542a385410f7e2bdc2414a098cd6282254eca891533349441f90b095130e94539c6c10d8a2e4a538c669153d29a65b8820a94131c0454c484394d21d1c3a0884314e127c6202861691d70c7411048438cd229b2248caa51a2509563ac81c6808f12445c18b87008e175c6708843192623445e885c30b620952468c06713be234243ac45f08b22f02409c067072e0e4c1c68385102621d45dc913911a3078c4184875909228244188c9a9093097412d8bb4902712344138a0919d112463a287470072011c2eb861903ba185c5c385c3170616c423e806703f64294206881313e242cc0e284910f62330463090af002226ca409c8430b862e0c2d88b8708fa42944098067072e0e4c1c68385190644e422c8bb504ba282464d4843808e175c3ec481b997a21245ec48138b862e0c2d88b8708fa019c653881304ba42945e24813970e011c66b85d70b862e0c2d8847d09221f64643475b80561f9a248c831214a210a1fac7470e822e32081c1fb0c31011e5c18b8700ce040c0238cf5194e335c67785e1073a170c2d8847d089e0efc67d90a5178a210c12e9169007e206a023cb83008e019c65a8103073a170c2d88b8708fa0fd4002849117a21f84424449187ea00143f3810287eb011c1fa802109211a7e330887489232e0c68685c30b622e1c23e806717a2277c01281e314e600fc8b443f591a2040a12ac47d2149011e081839d008e117c337845917820084005848d170e019c5c185b90b620e341c2805b1882) (ReplayFast.packedGroup 6 0x1a6c2ec8d1291bf0e6403380db08de1e5c0858609185a0504629816d008e346c2d88385031a1d0401d8041148a18d40ad8975083601dc46f878c8c132964360860893af140c04a46098732019c06d846f0f2e042c6148141189e05b42d88385031a1d1c3a185d913ae343c34d89ce8283172c0a0860893af0e642ec86c11a1e12fe34d84be8f2f011c5e68bd917aa1c9401d869b0bb22f2a1ccc0db073210842e5879713ae276c57949e5849e06d415c49db8b9a21824ebc5cb00721d1c3a0868f164d1e5600a87948f2f172c0338a9f164d0e662e583990e530164214460980c614fc214439981b6042c2df85b10836182425b80fd0283036c20d84b7083a042c2e683990b7e16c41c2818d0f2e05340a083dd09fd1826304810b0b62036c20d85bf09fe12da304c10b0b620e140c480db083a106c2e585cd071a2a7c2378c2518962f440b6860913ae1ca418f49d79a421d0c3a086a3196a298c4ce89a313271bfc4d246098b962a7c06d846f17a2312c0858c25083611540238397071a237c304894d8bce093a304c5cb0fe208dc1288c6f0882182466648df8b9a011c1c68385063e08dc25b83dd1325036e2e585cd008e0e341c2882d01b60c7c033806511be08dc013899291bf019c2e587e90b9a1ca610e86e30015036e2f280da8d47019410f40db8b961fa439486a31086019c3f886e301b5210e5b38cbc907f011c6588cb5109e00ec2ec869b19591a8e394810b070a172c2e6882d0fd2011c01c839707260e341018a6305720aec35182ef006620fc144821511bd20fe2e68b6c8d47172c2e6882d0d4620fc2e587e914c6080c0238397071a0e14010802505122124485884311bf093c41c83f4908717740d98b9513ae0c3c62348398406011c41c483f8b961fa45318203008e170c2df8397071a0e1420785dd0042093c14483f5107325e41878c49045230c2394c3850b9617343f4839710721ca441f8203050a2b3c144483f90721ca408585b1070a172c2e6882d03121fa41cb883f00ce0a14144802b00be02ec054483f8b961fa441c87290dc62cec06dc5cd01b520e62e587e9164d1fc603282208e532bbc421410b8e5200e43df806702151d3e02c8441084d1ca63f8874f0e5120ae31b863515c51fc62e684b70842002c3a7c5cb0e8e170c0188695005e019c57988388e531ca42e686cf096a1084005472989ea019c2e6838d070a0ae418f80630015042e08586a38b9a2a82085c5cb070a0e342e6882d063e0aec15c810b0d9e12ca350c24f00f11a5603385bf0b620e4c1c68385005600a417784ff096e14fc8d341e38b8616e40238453085a1054403882f03c61a6c31f85e50d29078e2e185b9008e114c1cb8385051216c4241838d03c6176c2f48cad18d2093c11483f483c7170c2dc804708a610b41cb8385051216c424180390e8e1d140f18b4304ba32b41a88617091a0fac12f41e38b8616e40238453085a0e5c1c282890b62120c1c9838d07ea093c0f18a11195a0d4446d848d11a244e20f1c1e304ba236c656445d8b8616e40238453085a32d45e88a1103c6117468685db0fb111762e185b9008e114c2d8848308ba17940d2445d94460ecc1da845c8d2b170c2d88483034a288c02387450e8616e4350869508a51a861cb83850512170c2d884831686088c3508cb50f3a18e43b846a184ba08a45c48c6e84bf116c00c8211a1ca10520d2c1a5042220fc5ba4211808e069410885f90e8a1d0c2e185bf1996103c12f90ad0da22fe425c800f075e1fcc8668b890e8a1d0c36982bd215a011c01c85bf072631ac0d581dd03c2323c01281d9009e0bac094425f8e8a1d0c2df85b90da21fc426b41a5834a019c10885f9008e1d1c3a287430b8616fc2dc8397071a097c35086a308a6327c207842f16162c3451985fd049e01a44fa46a380ce1a8a350c25f0bf21d143a185c30b7e16c4350840f107e1b441d984f710561ca431a863716711ca63a3874310562e0431c8b368d43097c0d2806704221a84351c83f19561b0c4f246a1808e170c2dc8453193e10bc351425f842217e402387470e86170c2df85b904be1a8441f8453081e1a8c31b863916491a8e3a38743161618d458746a184be08a45c48c730d86319a12fc5f90b8616fc12f8a9d081d0fbe0238039072e0e341288a4b049e0854852884884bf097c3a2821100ce1d0c36983ef146a339212fc21100ce1d143a186d307de28d40d287470d421a8c12f8b248d47084403387450e861b4c1f78047072e0e342fe86a31472276c4fd46a3946a097a350c7470e8a1d0c5918a3716521a8434d86a30dfa18cc586807700ea253446f855d06661c6442f886710da1d9439480b70af61d3a51ac0470e8e1d143a185c30b7e16e42d886e50db62c745918b2909ee18cc41f845316190fbe0238741072e0e341f789db1475069603382110bf2011c3a387450e86170c2df8397071a33c46538cf70d8633b441f8b890da61b44662840f049e319415e84b90452069451a85fd146d278e01087e68423069c52d821107d617e45ca8ba1073a019c65e8ce919f6011c68d80390e8e1d143a185c30b621754837862f08fe1d9c5ec825108b628445b1863516d1069e1f58a2304220e7c01c8bc10baa0fac5d080471a36296c3a387450b8616e40d3862b1a421a6c41f8bb4834f08441f58ba108aa)) (q (ReplayFast.packedGroup 6 0xfba219c5e70bca31a46648431802210c21f7c041072e0e4c2f382010b86036c2dc80470bca114c07e83310e8e16c41c68385007610cc2178c5d193e08a4146848305120fbc2be44318bce170c06d85b9008e1794229842f0e8a1d0c21886d5057a2c9c0ad804103ba06ac3d687ab212a208c248869b0cd2104c5cf8d12892310cc111863e886301041cb83930bce08040ee84b901fa0cc42188c6f196a0044114885320cd10c62f285e701fa12e421785c301b616e40238453086210ca07ec397008e0e3407e824e886701041cb83930402036c3a385c30b620e14198828d09060a243ce866f14fd10c62e180db0b72011c2f28453085e056c2f3869b0cd231a400889b920cd0fce3a28743169618d452143b5808e170c2d883f119ba288c14684828663036c2e585c30b62019c51182df89062c0402e821c81fb01041cb83930402019c04dc05712c1010607e843300822c9c34d82df085e17642f28cc880832c9c1988041086603f434d8431097e1d143a1809b05f22cc45a583d116721b7c2ec8d0e85f3036c02385c30b720ed4229409b8662010459384330cd610c425f80db0e8a1d0c2e185b105f22da455184830dc6026c02642f98662036c02387430b8616e417c803d161d0be659380fd08661a6c198869d097e0f1428483f30fb621542f280db008e1d0c2e185b908a6280417c86f08867170c06d87430e8e0cc402080fd164e011c2dc85e508a62d1c482872514310cc62e180db0b72011c2f2845301fa2c9c2ec83310d3618cc248815a866300ec2ec85c301b616e402385e508a603f42f38b270e8e1d1424886fd19a6286463b8011168a27fc198860107590b7e07e8b2701b633dc2ec8cef0d360b7c01d44318bca2c9c06d80470e8e1d0c2e185b908a610c40ad84330cd22d1a218c5c30b722c9c218845f097e03f42e685bf0b6210bc8488b5888672c9c07e85c301b616e402384530d2a00ec2f385d90862117c3378455097e00e43a3874513fe2d1453f86e307ca0fac21985550db631ca2aac5c301b616e402384530e8e1d145a2803b0b7e16c41cb838d03c20cc42828b5918fe09cc1278c9f04522902282c01107590cc617c87ef104618fc37e86db0662068c55686cf166a155428287190e961bba219c5c301b616e402384530e8e1d145a2803b0db6343a218cb270cde115425f80fd0bce036c01c87470e862e6c6328609008206cc334857f0dc628541f283eb07fa33143a387430b86036c2dc804708a62d1c218843300221d145c882f90e6e12e436783af15621fbc0d188230c791cde3a187450e8e2e44020873716de141441288550db61bba304c5e501fa2c9c06d80470b8616e422986090d2b19a48ee46098076036c37e8cfa897f036c52b85e7071a0e5c0238067049e03f459387470e86182422c919f091a318411484bf008219a452a44bf81b603f459385d9097e2b0a304c5e7071a0e5c0238067049e036c2e185b108fa03f459385b90c12292c3b88639007a1e72304c5e7071a0e5c0238067049e036c2e185b108fa03f43a387430c1225e465e8a49148e18cc508460980ce2e7c5b390e9107d03f602380fc884301540b0807e883b10b40404399808e280c68541b59a2e08a463941b380821d1c3a18a711515042e0b080e881b7042c06d8ab6828300ec31980408217430406dc04701b603f652c8d1a81b7036c08585bf0b6203f41cc81410c12042c0d981b5083a19ac34d85e70bca17646568cc9183a31a466d820d00220074876441d8c1205040d98385071a0c7c0238741072e010431a894d146106d60d983850c120e3418f81410732011c33380db0e860e5c237883f05121e5c12e8a6f0c6a2b9450f41b3870a18241c6831f036a0e6433380db0216011c01c87430e820e5c1c9884305720aec20e846f05de0a243cb803303ae09740d9824f1072289c5128701185a05b4629441d8732199c06d85c30b62121402f8694828306d40a080db083a10841c28609071a0c7c15d87a30d2b0e642d885c301b6199c24285cd0d2a002a3d1c385021617341c982ef0066002a20ec41d070a18241c68141063e00ec1cc866701b61d1c1cb846f109e0a243cb825d0f4629b43de8a96883b12dc08585bf0b6213fa0dac0db021616c41c281b5083a22844ba860901b6042c2df85b101fa1d1c3a189cf071a0e1418f8c530e02267a450c1b50732199c0a085d91141050606d810b0b7e16c407ec53f028203f425b441d836a18241cc866701b6042c2d8838500760104319815b0836107446f8975831a06240508af691bf00ec020863302b618d40238741072e0e344ba824f00ee17740a688a0836b182408580470e8216c41cb838d070a04ac0c4831f036a00ec020863513ca25d20dac3850c120e34095831f021616c40c4839901b6115402387470e860e5c46f89cd139e267c3808843057233a461689db040a25c40da824e93b7007486a84e91a4927361c2838d02560c7c2d881890e8619ac34d89cd13b6176465649db861e1bf44d149cd99d230b465e8d13003a176c2ee8cd312f231dc104801121d9237e1c28609071a04ac18f810b0b6206241cc866701b61d1c1cb846f109e0a243cb825d12ee260418789da8c130e6406d810b0e8e1d142d8838500ce11bc0c68797028218246168d2518a605b446f89db0db627324edc0471a36) (q (ReplayFast.packedGroup 6 0x1a601e81a500d2323404c817d014206ca0e6cd0d008e342c6568397070a2f2c144825d0a1106ce023803d034a342c0338cad14ae1d1c2e185bf0b72114c2078cc9085e056c5088b2f161209443358aff214a1d9a050c17d0132011c01e81a51a16019c656803714ae1d1c3a18397071a02841278a49148e18cc508825114961f9c3b38d0c82fb00f40d28cdb14ae1d1c3a08ac308b61a4c13f8bca81430e7401e81a519b6019c656803714ae00e410a82510fce1f845e58c4708b610c46894099807a06940338cad17120e62034c06714ae0e5c1c9838d070a285c89c8b89007f011c647803d0e8e00e43a2861707d618640ee8c57045210342198c7e806f295c01e804700721d1c3a2839707260e341c28005007e01a40138067034a12346589139195a00ac30c88db006e2ee40e6824f08b61d9c65a81e300f901a601f8a57007a011c01c87470e8a1d042e185b90132186430b80a1006200b41a883d507b200dc35284530d2601a45ea8d171a3a2414130845f14f901a61c9838503820bbc3a387410d2616c40c6829b10020ee46128bd105ba01a446b40a1807a1d1c01c87450132185c1f5861903ba00fc033848d014200a46068cb901bb13a416e81d0814300fc24680670e8a1d1c01c803d013218640e085c30b6211fc3528bb90ece234204cc03f007a009c03381a5195901a606e874508be236436f8cb91a3a18ac3f4403f804e009401f8223002600f401c87470e8a06940be80290132094410487c5209a01a46418cdb0c3207740e24069844608243e2904d072e0e4c1c6838500d232345a6904305ba343a034c203071a0e5c023824f007a00e43a387450e8601a204cc17d005200f40d2802504060e341cb8047007e093c111801300721d1c3a287430e8212fc0d98693014202641f987f90aaa336c034c0690c311556009803d00721d1c3a285550c2e0fac1e54555872e0e4c1c6838509f32d3426f8d0e87e70e3401f822314ae001401e85b920b6202c1058ac5082a0c342928b71085a46741f983c300f605a406f82b8836712fc52b803d034a06cc01c87470e8a170c2d8847d0a12136c41386190c2e07741f584f907961fe482d880b041610645b88c9a89f3080c824825b09f114263a3874307de2a2a25fc03d034a295c01c87470e8a1d0422a86931586186430b81dd07d612fc6418827220d12fe22c85088367011c3a387411a1633740d984550d262cf20d9c03d0e8e00e43a2861707d6011c647820310620f2c8d087f920b6202c5348d1a82fb009401f822314ae080c009803d008e00e43a387450b8616c41cb8385050611fc3b3857d04121f143e5905d209a42540be86190c2e07741f584bf036621d41f783cb19b90fbe5088633150d05f601e81a514ae011c66d8bcb1a162b0c46091a9082900fe01e80470b8616c41f78021007e00cc0d2847f0c0206ec46d81cd1796342c3b389df1a1a09745a1403f80420fbc101803d00721d1c3a28741072e0e4c1c282830aaa1364304803f0c320e640d2803105de06d4400817d0afa0f5434941b5808e06d201fc03d00721d1c3a28397072600fc1004609804e00f40dd8555034a0e5c1c9838d070a008c0fd8b4d19b613a468745558aaa18061f7803d00721d1c3a28027034a25441cc403f807e185a2bec20310922e3a2aac027007a06ec1018021072e0e141418a57008e06943b381fb1796342c66d84db20ee263a284cc93184a13e666c81d105ba347225fc1c5192511763a08a270e86289402387470d2611545088a0720ee346a1f7c021004e295c101803d00721d1c3a2839707260e341c281a507de1d9c1288283039a464c1048619169a1f145e58cdb1a1e417422d84de87df00f40d2800514ae0fbc5e88d0d13be00dc22e807c876f016c1db449195fa04b44ae40db80c2054a01ec03d01b6295a16fc2ef057500f601e805700ce01062e68c7a807b00f42e5874100721d1c020868d08aa1a3c12885e705be284420a880f12f10b7e06d82df0bca0fca16fc03d05be172c3a387410072010434782510d1a115406d84310bca12fc24888a2897f1d042e580390e8e010434684550d1e094401e843105be011c62484918b9a1f82218c535061e43a21f9c0471432346a17cc3f3168900f601e805507ea0b7e2e587470e8200e4020868f0d1a036c2e185b1232a028c23f403d85be011c06d85c30b7216c41c68385187232f42a3831f0a6a00f43a1815b16821c0453342df808e32c421785e5193d03f63a3874310dd01062f382df008218342e185bf09f20e341cb804701fa093c16f8041008a0be48bf8430886710bc44544318b7216c406d8547070a03f41c6804105be18340238393072e093c0228201007e0be401c85c30b7e0a340408483051205a41f481db09ce0bac27d40fd85be010402282f901fa0cc21fac5cd00150cc602b807c85bf010416f81b101fb176407e42df8662019c06d80410b9600e42e185b10bce0fd401382df07c90fd61cb83930bb20802198c5e701b60cc4653804719e233d42e185b918ca08a41f7803d05190fbe2e185b1072e0e14241828907e90cc62ec8330876b42543d6433181b6010402385c30b720e5c1c985e50bce114c10080fd06620fbc66580471a1634542e185b1072e0e1414683b509060a2448543ef8bce17941f78c6f086233321f7c4330d36) (ReplayFast.packedGroup 6 0xbfc336469d844219b410e410986ce04242c8818c8d2b117c2dcc4190eda0252172c62b04ea17cc34e85b906c21dfc0c6821d005e076c0eb82e50cd916e631582750be61a742dc822106ce1a5234ec5950b2e1a5a34ac061031519be31686a28cdb0a9c19b80a08c0300ac3004633833e067401286328ccb06640ce8b868c7306640cd831d029518ce0f580488c1b067c0cc86008c13066c0ce91328c0309cc05345c789760ec22e1c49b0d020a9435e45bf8bea0f922dcc2750be6088400281da8b63128c35b45a581f60f3c2bec7870ffd15562e585cf004e0ff449a915f07ce0f9422684970a13143c27cc58d01f9136e347869712be075a25fc42f082912361b0858b028e0622243c05301760a3403d845d868605a221ac5130df510ce27d84d10251107e2f586a887e70cf48a0422d8b3a168c2d28701069e2d220aec55d0b4244548a9871b02ba0c3c11643ef81fe04a21ecc58f06d30da439943d5887e2df21dcc3450cb21c8a1cdc5910efd0d061a08722873317442e68618872f015c10e835f043d0e362f586ad0d210e162b0856709690d46356865e85f3005486e8781012a240407d4037806e2bb216bc03705ad0a6e01b8a2a846b00dc3be4207806e19920f1c03722b5073601b9172834b00dc402415b806e45e207ec0370b8d028601b839a80db1af435b82a500cf08d410e404780320f2a01fc42d08aa109a01ec491139100e60978948806f00fc5b386c5173e1b0401b83a1007a011c01c87450e860e5c1c68d1717262adc85680a10da22e242ea8bfd057a12e463986290c5a003468e8cb9049e08a40d687ad0f5643bc82d83b1040e10b4525841f01f900fe01b83a1007a011c01c87470e8a0e5c1c68d1b007e344c6928b890baa18a43168d2112f2093c336403f9532056c0338cbd19d200f43a380390e8a185c1f5861903ba00fc3ec87a919364174826801f00da11541e5415b807a1d1c01c87450c2e0fac30c81dd0e862e241a886d10da631dc66984b9057a0506008810390060eba036c7470e82071412d8251178900fe669803d00721d1c3a2861903ba07ec63b8979213500ee2208754806f170c2dc8047006e114c01d8a98806f00fc01d8037034a056a01bc03702b600ec5448140806f00ec0f18cd300da30b40ad8037008e00e43a387450e860e5c1c68b4b168a0734081863507d60a6c17c8d130d363484243824f03d60bac0ec42f9807600f401c87470e8a186446d81dd111631da14dc10302b61d0c3a28b4b0e8e2d1431a803b03c600fc14d84051a250a6e01d8c9b07d6334c5c48c7703c2222a0f1c03f007a24d20e6c7470e8a0be20d3c58306b645f20d2c03d167d05f61ad872c820700ec01f803d00721d1c3a28617161a069c689406d80da05f204ec94f135a04b456f406f90562b82036c06d034a00ec01e87470e8216e42d88397070a0154029805700de040c629854717b200540b681cd013a1a4c141829b07262acc4bc409d807632f42dc85b10a8e314c04e81e30537011c5c4843483c7056c0f1829b072724344b7813112d50a6e3a38743040a267c31a89a283c7056c52b87470e8611744c286351301073652b815b007600fc01e80390e8e1d0434787e904a2115404a90dd10122cfc20a406f80ae014c02a85c30b62120c01d881b14ad01b6037806d02f901be0e6803b18a606940ad874303c60a6c0be805300de2f640b689730c6e26c214dc1e3039a00ec62981a502b618cc31a817d00a601bc5ec816d12d9078e0e6803b18a606940ad87470e8605f4029806f17b205b44e789af0c7225c20e6c05502f906d60438085142106ce05d804a834b03ac2d883850312063402d817d807e0e7c01b800a82b700ec59541418282056a07ec7470e8603f451f8a510c66293a07ec2230e8e1d0c82980fc807700fc01d803d0e8e00e43a289f0814300f4830403b94b2028401f803b169e011c01e84a914ae0e7c01c87470e86170c2dc86c119722e4c1d2842f0baa114c0ad862b1a3a1a6c37e8b468077470401d80a111ce1b1401f839f007a00e48928d0080772e7c2dc85b10a82011c3a387430d8a33fc34d803b0dfa2e2a050cb9f0141040e01f839f006e22da050c0a114ae105c408875f0d822d9c1058b890369028652b81e314b100fe01e81a5007e419204cc30f041900fe01f8099007a1d1c01c8745020501a629a87ba807f00fc0e0806714ae00f43a387410b8616c41cb838508fe0a0c3498069014205f44098cb48133019c1c68397008e093c01e80390e8e1d142e185b903660734033803d034a1d1c3a08cad0732026422a86931585026601e81a51a26019c6568a5716ce026484b41e3885e29ca0e6c06704a200f40d28a57039a32b41cc8d13013208243e58b9f13d10736033838d072e011c127803d00721d1c3a285c30b7206ce30b840d08a60a320bec06703820e5c1c28283007a011c3a387430afa20c45438a8b19ba18d41f740a194ae21d44ef8bd080d3019c01f81c1072e0e1414185c30b6211fc01e81a514ae011c6568d0b1586136c5a181cc807f00f43a380390e8a01a430c806714ae0e5c1c9838d070a285c89c81fb007d01a6034803d034a323401e81a50b8616c423e847f006e00e413f81db14ae336c22a839707260e341c28099082a202482e82eb09f102660238d0b006e295c21787e71991)))) (q (q (ReplayFast.packedGroup 6 0xcac1998aab0d9212420b8c19d1206066c4a18199133a063c1bd916715ae16842d18af10aae141c06883d702e204624aec0d712b9168e36384910aba1c622bfc19f11ba0a6414e89ef146e2be2115ca33033e06640c788fd045604b419288bf0afe168c2ce85070a1614344e089a9138e256c5238a55078e0a6414e8967148a271252ac19905e61b2c4c64a47833221ac3638a4692b706640cd8a548aff0664115812d1466066c2bf896712b6294251cc2f705320dec06b80b892b723f417b819f033204b445f8299064a063c2e283950e720d3c1e3837b10f2035c05c859b092a1cb44e286670d7515fe0cc822b025a23f4519895b0afe0bec17989c7131a28dc4e287278332066c0968a410f1a067c45f8495064a17041c8818f0d921bec51c89c90bf2348c38c886710d2198441287270a0115fe0cc819b0afe29561a78a5194821e32527c5b307061cd2524c38b0b761c8a463c5c5072a19fc35d457f845604b44ad819f033222fc519818f03360e2c2e285bb072a2924147829d12fe271435d8a450cce1a0433f89a9136e1e34249857f0e461cb451c88c6949308ac0968199149e263447e818f12b60c943d087cf078e21ac52486cd14962702527c18f045604b44ad83250f421f3c47e80cf0239292e068811c949308ac192812d1466066451c8a478e322722522c5c5072a184c8b6495d892602e24adc1990e7e1cf44e28a37138d08ae2dd838b033608ac391895c8ecb1d9405c422b8332066c48f834d11fa0c9c522895b05f6143439d819b033e22c40cc891f146616cc0c785c5072a0e0c68c87330f1a160c11585f922da256414e869b0fb908ae0cd873b033e22c40c78a4712b20a741154a478332066c48f85830b8a0e5435d86670e5a2b6c4394a458b820e4437d8a330336066448f8a43833e06745218a450c2a0122522c19f033a012a521c02100462f5c0b68c2a948316cc1c18732946716cc1c18733146528fe0cf819911720a744cf49478332066c4d0812f128d00e60cc819b007123ce0cc819b033a23cc09788f89477256c09689c6947304b42ae89c891fb06640cd819d11fa04b447a4a378b8a0e54308916c946706640cd8a330f1928d605b87650e9128ce2dd838b0e4628c437f8a9a946306640cd870d0e0200f237fc19903361bfc01cc039134528ae0cf819b07160e54127805700f5289e4fd801f0ffe0f2a350c3950716066c0cf86a0944b15940b448e991d236b222ec56508b9288e18a82b8943f0c4c15c4a1984e6075a50bc62b0d21285612e86749413004421b477f8c5a1dfa501c43f08512806315827b044127fe8cb823515d527ee00f875c8b73117c13085b893f30f9c24c83e893eb431c10549f18852125c21546798cf2126c35e49e987fa28224f2c8110831165e2cb873293bf14fc25b49db84ee099c05049d785720bf415d493d88821092402c6270bc62012351c35d037e1a8c49e406988b201a48254509892e0e1425b85090969273e314842a939b00b405449b98b8a16ec22989ae936317042d98199033a2b724d7c19f033601ea4c2c6c519a126060cf819d12a2012a4bcc19f03320e541c180ad015200ac14249758d862f4a4b9c029015125c60cf819921e925be0cf8199005a11bc054496d978e14fc5d64951804e17040cf85c5033a103c4a8805092d70fac025496198a2257e3608c4c8e0b1c14320494b833206744a547a780221e9a4a8c391072a0094100494d86661c624a4c6c517fd24361118080921717042d985f509fd241622a80a8820703440678102815f0c1417e81d8815b02b400280ae92030c54050489f880a227a474cd2702da36d2473c5d71629237e00c845b15a5236e23090b48ddf001c00482ad054202aa1ccc2a1054a0e62280c29d092a1dea0bcc2fb0a1a046c0bc80b689fb14042d684fc83170bec377418791be0aec0c38361031613cc46d48df86ce04240c588db8b1612da46cc4411609235e2e788d183b6076415b82bb06be0a8418282cb014122de28b850f07cd09262fa80330a92151c2c384f107d1091e2d585b70905090e12482430141090612082470141228e02f846f084d1a4e1f483d90d251afe35f8ad522d9228601585f311d121d62f7861a90df18a423a842685db00bc17681da90a710a424e884f8b0e1212424c447049601f2421c9d7107520fe3fc83ca9073158c391456d843a00142b681d689b717cc26d456d8b9206ea1dcc56d077120c6316836506ba1fc21dcc3b90e460cec10f43698b260da2415c68d0d2e0a948b642358b0a08d2401c59116b91fa611b89f90fd2200c0df482780c2087a40dc25104392016002821f043a06ec0df8801066a2012401c3351005204e315821c901f18b4337821d100b0d7c401c2a1014120060df830503751fa611b89f9060a06fa3edc50f09fd1f662c8818a8b7f00cc2df44a389461af23cec1eb0f391ef601585f304fe076a3d1c56701f91e760dd833d03791e5e0f681ba8f0f00cc1f4477f80ca109a3becab303d617240ec4771892e120a3b6c02503e6074a3b3c5f516c11d2e2c387478b1a12da35bc05d04e600ac31585f30d6e02223a2c221066e08723a1c265055e0aac0eb800504391d060fa8a768e6f18ac2f98696846b144411a46e388be1062367c5f50066075c3528220866308fc19846b783ae1a9610e835d0d47) (ReplayFast.packedGroup 6 0x2bc438e86c715f9064e0ab819d1206028c318837905f60bcc2d48aab0d921b2c01e8af101a2064a0abc59b01460dcc1ba832f0656055c1998a2f15562bf43288af9033e237424a819d12060a4c283850d15e21b2c2d444e58e3a123c2724687853a12543cf46838336067c45889430b36028c14a829d125a194433d422b8c9e1bfa072c1990336166c051868301aa04bc479819d0d8e1b24072899b01a21a1a06ac59b0d0623cc05186310332066c0ce8a410f1a08ac36386c901ca250449b80d50d0f2ffc29a849117e108ae0cd819f115a17041c8819d00721bfc2a8871510ce198437d85f90fae08ac4a246838146166c31885c10722067c0cc819b033a04c409988a914821e343868683124a0c9c38b88670cc21bec2fc87d704562482341c199033a066c47886c70d92039448d891101aa2ffa33dc1990336256409689c48cd706640cd8929025a259a31ac5c107221bec0cf819d0457184411546158c4626ca2d4c59b0b522bea01ec59b0332066c01e45a98332066c51d45a38bd627622cdc1990336053c4b04581833e06644db88e5010a2a122bfc6230d5a17ac34745758c46239a2abc475139d14b62e28395070619ec35e85ef0509142e1d182bb0baa12dc175890a892318941acc059088e10a21abc5c50b760e841ce845283f7066c0cf82630b8217140ce896f004206cc02481fb081d0a5e0cf819b052d0cb60ee8050814706640cd814f0146314405181990336053c4af429780b201e2116d10d145505f612c8a1082e3117c12e8a1082df05bc3838701139505be4c9899c82331d943f540a382e2066c08c80a30266067c0cc8131115205bc4908495053a1cfc0ce88f11466063c52489250aa20c9c38c8869104a141c286891b12461b2c52089110f1a0bcc1164171823206640cd855682df04640518131026606640cd85c5072a1aec0b785770aea1e3433e891882df04640518133026205c40b781990336292449283270aa21cec519818f0fc905c60cc819d033623c4285850d122a0cb4491416f8146066408c81330262066c2e283950d76292449283270e76199c0cf88a9033a23c4519818f0b36122c2498919122a05f4340832d0f1a243c491834f051e0bec3ee40a3823228cc0cf8199031e066c1c585c50b760e544798171122622e424880a3128e0bec0b7859b092a122c4cf89990d7605f434087230cce1e344bb803906b20a3c19987dc82df06640b8811911e6066c48980a3128e14342488553031e05bc3c685770317209442a86db031505be248811911e6028c4a3850d0332066c0b889130aa6063c0b7882510aa0bec2e28395052e45b42fc86f0852f06640b88491023223cc05189470a1a066c4898553031e05bc2d4819f117228fc14b80b882df046405189470332066c0b8888114660e2c2dd83950a5a15d44cc817d133e05bc52786830d161a1c3918d1919f2344401c86350fe217f41c985d512ca06c4127416f8bf205c40cc811911e6028c4a3850d05f6066c48985531466292401c833302dd05f62e283950cfa1aea051c491033205c408c819b06ae028c0be85578aee2942248c19903361ce452840a3833205c40cd811911e617041c8850b132a29043c686fb065a28fc0cc899f06ae067c45c8395070606742fc861512ca0bdc05c877701ae0f6c42381e50ef60704333866b0cd225dc4cc828b01460122196c5c5072a0cb21abc199033e22e42e28395092a124c4cf8995065b183c8b6417d823206640cd81711226154c0c788250b5221a43c981190332066c0b889130aa623cc51981990336244c4a689a30d8e1b244cd898905e6292a0b8c38b0b761c8c0b8819f0336046409788ad02fa251424a819914821e3439c857911e628cc0c780390aa2346468f869b1a22290c4a382fb0a1a23820b8c19f0336046409788ad02fa251424a819914821e3439c81710af223cc519818f071616ec333872d10ee1c8c01c8551104a14344a388710b4221dc0c7819b0aa21c64412832d0a0e24dc365894082fb06640cd8a410f1a05c40cf81190af223cc51985c5072a067435d916d0cce17e4396887317c605f44a38a370457183c028417d85f6143437841778b520a5c05b41718336066452241198332066c115899d02322be40b8835b06ae1e344638a6a82e3066c1158943033226742e2839502322be435d8a4909220ccc2ae8667033a240c0b88afb0a1a0bec2bf819f11ba28cc0c781770f1a160c396887710f220941e3848b051e2ba43408a6a82ef17141ca86bb033e23740cc899d031e231c33e8a6b15d20a3c2c0848b07ad05ce2c1817c82df21343784119833a08ac481817115f6143417d857f0336250c0cf88dd033226740c7829d092a046405a8157052504660ce8903033e23740cc899d02e605bc0bc40b582ee125414e83d706f6056406b8ad7016a05b408c4177853a05dc0ba837b01ae02d20b8c57f04560674481819b033e23740cc899d1466271c0b882f705e627bc5558a3714822be43c684950b060674481819b128606644ce818f0d961b2457884910aae141c3f2457f94662e8a0b8c22b14ae271c2bf819d1206066c4a18199133a28cc0c7837b22ce2b5c2d0817113de20a42d18af082e308ac52b89c70afe067c46e8a33146e05c424a8af894af06644ce819b148b0d6c52849c7833608ac4a18199133a)) (q (ReplayFast.packedGroup 6 0x4bc520878d0aee067c45c8553013a23cc286873d031e0344247818a81a300f42cd80b7025e06644ca819b0146177c4408a410f1a15dc2a9809d11e60bec286873d0c6217042e28395132e03441d280d30c86193c01c88450bf2103c89386bc81a706640cf88b9031e267c51f8495023103460cc819b0b36028c01e80b7025e29043c68553013a23cc17d850d01a2266c1d98cd10a6a1bfc661864706b10346068811d098220643c540b78332066c2cd80a314821e3401e89130af2067c456809d11e60bec286873d0c62063c06980e5128a02dc1ba82951256194c328893f09ca00e205bc19b031e23cc0cf88ad0332244c2bc80e5128a0d6c05b848f01aa08ac49f40e5853a125405b40d38332066c489859b014629043c6835b007a067c45688f3013a1cf40c785510a9e1534294852b0a4e039401c893f128233e468389450cb21b3421f84e7053a24ac49b8cd117fe0ca406983b102e61fcc076875c81cb066c2a8854f0072193c49f40b7816e05da06ac19f033622b4318818f0b3e123c49f86530c9e24bc01c83c710d61c6a05ac4930231027606a803d0b3602740978199026226842a980a30c62066c2e28395148203943c680390aee1bfc199871d10be21b405a8371147e1cb430886670d7902d604e859b007a04c409781991342039401c83330aa6028c318871d10ce198406a819f117217041c886fb0bf2184405a86ab133d035601e859b013a04bc0cc81311342067447c8553014618c44b282f701ca00e4199871d10ca1f3c3ea882913361b2c4c480cf057d02d624a8493133e183c4ca409d807a166c06a81990336251c0998922807b166c2e08391033e066c05a89431162027414c829d125219ec01e85a90c221bea01ec0b5013a066c0cf88b1053224a4147893306ee066448f819d11ea0e441c1850d007a046c07580ef22f624ea01ec0b5013a1a0c01e819b033e22c414a892d0146166c4a1829d0cf6194c4a7855906ea18c43c585a102061c6a05bc16d02ea2aa408d409d8332066c05a891f033a23d44a1859b02b202dc0b6815d06e60c8449c86c90b52143408d80a3033602d40ac80b70106066448f819f11620214499808712a6055c4a1815d064224e436485a90b360c8c49686510cf61e340af8175013a0d3431887890f1e21b4330816f0d5617f4335415d8332066c2cd80b502b202dc48f819f11620214499808712a6055c3c6873902da250c1a6819d11ea063c0b985a902ba1e843e7811b0a0e1b1c4aa41738a1a0bec3ef416f83360e541c1872b0e5a1b84333893b03960a2a0afc19b016a06642cd815f128502de0cd80b51286166c0cc80b702bf2904385878c816f056404e819b016a250c0cc891f069a067c458818f016e035c0af85a902ba1b2449c8ba306420dea0afc19b033e02d4458809d016e035c0ac89430332247c1a6819d11ea028c2e085b30722063c1c1873d05f605e41bd80eb01de03c4191893b12ae24b417784fb0c921954285415d833a066c05a88f505e61b2449c4159813a066c05a819f1162057405b8103033602d44a1803d064e028c31881590ee905760cc819b016a247c0cf88b101460e541c18083010a24cc0ae87630511057605a819b0332247c0cf88b1010e254c04289330b3629043c68103013a250c05186310cce1a040b9869f0cf505662d0871682af1a2c52741038b660e0c0cc819b0b3600f405a89430e021ccc3c6409d833602d44a18199123e0d340ce88f5033e22c443f859b014618c40c783950b4e167c24784950916027433d89530ca6190c327803d125e040c38d886b078e0bdc17d89290b52184433c89b28207166c2d9819903360e0c380878d0cfa1cd205ac59b016a055c0ac895b020505660cf81990b3602d409680a303361cfc39d867b1392193c328808082af067c0cc859b016a04b445f829d0cf6028c0cd829507261934322828f12fe220c3b1852d0ba9040e0cc859b016a04b419288fd031e066c081859d0a0e14344e085a9148229543c683c7148e1b1c51841038332166c05a812d11fa066c08182fb05e616a44c68a410f1a1b2451886350e4e19ea081c19f0332166c05a812d117e0c9447e818f0e920f1c8b3837b0fa22054330886b222a2b5c4ae81571472057408183d702b20472081c59b016a04b40cc89671352067c45f8325014618c42e283950b32064c353867b0c261af4081803d0e3605bc33e867f143a26da081c1990b3602d4096832511fa028c318819b0ca2193c1c989ad045e057c21b8a090205064e04181990b3602d409685b3033617141c1866708c626dc24283d1138615ec39a878c82bb063c05a832522ce055c0cf81990b3604b451a88be82af067c0cc859b016a04b445f8325014618c40cd848f092a027433d864f0ca600f40ae8392816b166c051819f0332063c0cd85c5072a0674446899d120623740ab8193052616a439e850d0bbe29043c6835b016a2be419585f90d7a188c1978ae90cf21752197c18f0b3606644ce819f11ba067448182930b521cf4286819302ae066c0518a410f1a0d6c05a8af90b0618c42458087146a0a545178651007a15744128b7a86571cf431888450de22bf442b8651078e0a5451742938b36295c0c98157033e23740ce8903033226740518631031e066c520878d0e7218d457c829d016a0f1c2ce850710d6) (q (ReplayFast.packedGroup 6 0x11e40bb4879815e00da43bc3630e6921ce36c86d106130c2421a446d8c5211b2438c2bd0db121b6736886b8d8239ba434d02d10cf1b0481548659d8a217e3608ec690af3c843608f2290ab3e9c426c6c11f51212670286c11c05211e12d8a1b108b006c3ac484388be205216bcab3042a0a7c16b482da08a006c87647eb83c2005c3f546f1802e1bc2414c01721da43e240ec0170eb9206e13080948b5f0fac25c83ae88a316bc229444b8896114240cc7e90e0d18f637e863c902f08a4104481584ba212a3c3c5df0f0d203e2ef85d91b391fa621787e8900b02ec31a4505885a14123f8c25d04191f962ef87e48fd71d6450947e9a1de425446285048917122c84d47e58bb23fb23f1c6c31d351f7e3618e8e8de343ac37847d184c21f422ffd0830a0a20bc85785fe8faf08a43eb47dd817601ea3ebc0150fab097457347d1908645823e7c79902751eee00a875c8d7314c484945b18d7216c415882af00991ec622d86a713c91e7e1b081888f2f1eec32a479388b622d205bc69b016d1e46216828c8d6f179435b478f81ea02523c6c45b10951dde2ef87768f17177c3c547898bbe1e223bbc5e70eed1e2e2ec8e708f1317647bd47878bb23eaa3bec5df0bb240723bdc5d90bbe402a3bbc5d91e491c660b687188eeb16540c447678bb2177c81947498bb2177c764473b855645b239bc01f21d51cb60068de28e573a140068db68e4f006489683ca8e3b10b455e471b88c20984425471989d203ea38bc011001e36ea38ac00f1b8d1c360068dea8e0f08a43d687cb11aa426a37fc3cb007e046a31bc1e10c6e1ec2378c7cb13211b7e12e846121a91b6e11489908d9f118456946bb803243aa35bc5d90bbe3f3a355c1a909162e32353c0190eb91a9605d80788d47003c34fc4bb134d1a4e0f090be8d17172c2e4827309120d1435280888d0f012c31fc04907d6077444545ff8c7e17fc84d46838a6243f20abc157009919fe7f586c11fd119f6114867b861e2c7a33cc3f1003a2d5a335cfcd0d823f2a05bc675016e2e32330d0230d82408232ac4e3003a0f3a328c6c31e150dae1b58188895f14c440b84ae8c9f007455c86488c9b12ec1f8800f075e471c324463787e242bc841881d2136046c31b86048c93138c4b1464785c2076a322c27503b5190e27083ce8c7304a428f804c8c6b01e403e856f02d1114622880fc8c33161c5bb4611885e2b2a306c5cb06320aec1b282208c030c4c19e821e8bfb0cf412745fb8336067c03c45a985c207522d3c4270b0e15122d2c1dd03550f1e21e83c68b431004025459f86ba167a27cc5c909f1167e1af876689f313ac45b84b2885710ac4f884f88b3b0d7c0ed459b804a07622ccc1f303b1165e0128b128af711643fe4579860204a22bbc36b031915760ce819b01c1100e275840302e5156613a8744849b0a240eb4245849a09140504551861a1d8a2a6c531082d152e13a81d68a9307d4027446d88da10ac4ff84268a5b0bac15b452b803e412a294c25b171913be018840309de0f9a293c55f0ace10a2285c42f0825142629d84fe8a0f0fc44f644e580b2119421e8426898313b4259448f84a22772245c2231035118e22a8176888b142421544398abe03f221bc027080a0f9a219c53121550fbe18e82b887af09445c643c7888a03f21d9c23508550e6e0aa822300fd0e4e21683eb14e90e3611982690439065e0cb868686f30d7448043778a2a10ca0d3c01d0b4906460c881a685af009416b429b80aa0a6a0acc5e302b10dd62f8869286e7179c351437180ca203a1acc35f0fd10d3e3678766823b17ac08e4119892e04621a6c01911b50d160158a1886671894501432f8bca13548af432b84722012194c05912790c9e02c88488647188c1c6432186020fba185c6b70f790bee012877c85ef17743cb42e580ba183215fc19905c90a6602e8600852b09d439b4293803e071206dc31d01b50a3e03088ea845f17c4564422b874620b2051c5e3014500f61b1803c8397017450041938062252a0c5c05f12dd05e62fa878682ef17b444f417586de165a0b9c5f5172d05be030863882bf18b43f8415d8ae21e420acc239037d055e185812882670d142b4872282630e7c8a3411d8d5a186208dc3f10a09046624c8a8e820711841308ba681db0c4c4ed40e58a9616ac2a440d58be600bc13681da81a7001408f848107360432068c4e9079902de41b87b4816b0a7c14140a3849606ea04ec5cf0b9210e41df8499084d00f62c48734807306640cd859b14a202742cd803d007204c40cc819d033604cc47882fb0a1a067c454873d014618c40c7870d0aee0d3c05a89250aa20c9c38d886910d620941e3848f092a0a5448b89210ca60e4a05ac039069e00f42bb870d013a166c0988199033a066c09988f105f6067c454873d014618c42e0818f0b8a02d42a7854d122e246c327865912420e4c14e83230d0e0f1c2fc85fb10f22454396872b076619a436f840f12320f4448e40b58146166c01e8039026204cc05a834f0aee1c3404e8199033a066c478850d0e7a063c3f1886d160d02d60cd819f033222a42478495122e193c4904039813a1cf401e859b014618c40cf8199031e066c479850d016e04bc2a988b914821e342bb80d1092602d4069882506ea0a54434871d0726194401c40d1807a06640cd859b016e) (ReplayFast.packedGroup 6 0x32ec6508bb71816003c35d87cf10661c1234fc69f001e43ac3e5887118661d8464c487190e226445eb48718ec21bc44b6469f872206641c5839507062e945f08bff17b62f7412c830f02da25da2e3c3a5137207ec0058609002621c434f85c7001e252234fc39107160e541c18be7001e1a7a438cca917e6003c4384687807217042d98199071617141c1868690e3171c64486f1178d171e3ae87510fe6416c2e3839107160e541c18ba513222f8234fc01307220e2c1ca838319521a7c5f3468785360c7a32cc63302fb05f4216838b072a093c22389c482fb0e94111842d0b6617142dd841108a6092c11f864b0cae1964329807102fa04c43438c5918be21c44e78bb108fe116c50882510be61a42438c5b3033e06642e2802b014e02a413f847c8d0f21c4003868690e300442e083910baa17bc37d800b0026249c4d3417d8b7617141d2841100e2114c32986590cae192c11f824b044610b41c189d9138202d44c0845510e2315462c817d176121c61118011082a201c8579083035a21c41d84981874a17042e283230d2217c42078980938301c44b8842d0b8a16ec1d2841108a6092c11f8071044611544ff82511422270462c49ff833e06644f9c021014d27be854841493b310442d9819f033217141ca8383050a27644f2c0a7015a00b423e49d98822088c4e089cf98b231b40b88bb093830e9411185b30b8a0e0c4e08687004e00844a880b508fe0c8c4e5c9cb19be2efc0b88ca093970e440cc838b072a0e0c0ce89c9196644e45db8c0b08be09844c788ff01e225ea4e4c9c7179e2ecc12d84591421271e22d81711422096464849c58446318c65280110d0e00940108c850de22f0a343c19f033a1a1a4e0c19f033a008c34349b7800227ca4d9c02116d926b61b1831e93530b0415b44fb8b1a13ea0e7c1cf056d268e26a85e50dad26861f891ca858f0d84163499f8a2a04a24cec589096d266e25b84b50a1e163427f44358df610d428c84b283b3076415081da933307bc1358a7686eb00cc13681d7055e0dd24cbc83912b61c8a4cac68f08ee1cca28ac5150a3612ca4c9ca81081d2636288903e9313356c6b084591ab115a6287856901f925fe011810c92df0c0417749678bc606ea4b2c2a10091196e2e485cf0cb5258e1ae82ee92bf0c0c36a495d89a2038a0a7c2b3096e12d406f814f02a2016c084495b899612d2080c1010015256600883f1144d23462e8800711a1239600b88e4838b096c0e242ed8b96015c3008a1e84fb09f41764955856e0ae417f815a92a7176426884b50966161429084fe84f317b42ea426984f209a246ac62d00ca0c648a445338a663de474b85351ecd14ce46a85330a5e3a5246ac8d51d3924e62938938929f126c3408b64929b0194316821c83730b3c0dc45458a8a03923bac2e1005e1dd415b41b98bce06e24a5c2bb223e0ae24a3c809128b20d45fb49439d1e1c94746477585c60c1c08645458a8a15843bf46bd82960b1e1b382ba84630b1c15c41e983d208c22b6c0a70eea02aa253c4a70d7915ae2b58168846308c42b685cb0375250601782eb03a524fe06c8168927b0c74030821a8adb08c4132856c92770b3c15b8373057108d625985e5046911162e78445085124e6287842a846b08d48af45218a421b5a49bc55f09a21512499c2fd06061b4a11ac3c3046a12d2497c58701f91e8e8af83bf0a1e1e8a30bc3ff15aa185a39fc5330f9d1b7e2f686a885af179c16b464580321b7a0cbc73f032d064639c8190842b009410a45a1804e16822a4c0250a9107ee02c81fa8ab317cc32244ef8c56156208ec5d702390e3602b838c836700840d9431780c20c5a272c5ed09dd10de31484e4861717b421b42e5861600ac1724665805e1992496c0bb00420132495c161029524a604a8525061a05ac0a949258a4a12447fa436b873e424217ac0270176014c17a8479015242942c8836a88db0164236492384ea17cc0eb426984d20282490c2af0d7d136e1ec84da8a0b0fac282446f80560b94237459b8bde07d42cd491f873e31ea345c05d043d11be02e868a8767017c237802d076523c61d08ace8dff23c437f491da2c22d7c1e543c987e20f2247ac0171a651bfe00f905d209a0f2c47a82928c9f0fc435590ff21de1bfa1d3c01d09c610cc25783a70c9d169615e85a492370b744fb491782da098439347d3837a06fc0ee82230fa6071248ac9151de218b478949158c4e1894775491385b622c23cbc53108b21e5a355c7ad0f721aaa488c5330a623f9a481d0e30d5523ce31388f2862f189c11e8317043d2406851874c91fb14c420c48f98b1e1cba356c6ad0c3523d60ee8b5490e312e443848f3847e111c32f48f18d3219d2475c2230cbd239e3ac90b891cb1d644fb48e1a1c642e217cc16d05f1237612d91d691b705b409d48d58a623dba463cb790dad215642a86c50d863ee2462ced90d86219245fc86d0d8639fa12ac2dd03c20952355c1e10d5522e62c78734916b0b7405848b1802a05b4456c8ad0dd90ece1f283b307d11f3e00a816d0f9e1bb2456c78501f508563198214869f09d4315834e91471b0c78b43b3831611bc1d988a291531b143618e12913f1b1479a488b861e20b2440c535082d04ce36b81330da51e7680486c1200d08563ce821503d62acc0ec81bd053e0d9405780a090ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c05c819900720674002810d05b6043c26c8665061a150c0c9812d0369150e4bb88290cb112be0d780850bf50dee0d78085017200e40cc819d12fe0acc8a241b5994206d45df434b8d863222192c3a1154107468768098817302e40d7c3a10ab502e62d985bb0a8219940cc819d0326074466a8c8501720664332819303a233546428ca5010a06745e1832509b20d2c08682db13ee1ee487f89ed07d606ba1a5c08506950c960cc819d06f507460c980850a4a06640ce81d119420c942578bb689ef067c0cd841c864b0e0c1c8838b0cca0e5489c8193194206640ce80b883a30e8c83681d0817300a408682db021e13640298029033e066431080b9015107460c98199010a1994292819d03a20c9464084af8f2613641bdc10f069700142fd43258a4a067c0cd82f3083a105a179c80910224134129c75f046f27dc88c90f883a302140e841ed801e1d720e8c193177e19945d98199033a17ec002810f021a136416d812c836b3204078c0f121f106c600881aa835f067c0ce88fe831f06640cd80610299038e0cd819d099e038a097c43f0ed502160388633010903d627184e91a0502d60f685ef03a9021605a8071119e0214002819d033e01240d789b105720c340d880f518223284640801b0fa6096409740f5919e021400280b5033a067c02489b100960fac0ee80f5182e322406e8d0281eb01c4042819d000a067c02480b5119e06bc4d882b9061a012c1f581b10446063c00f80f518161f4c12c8053175103d6271888f01e9063e63c8c07158219220b8c42d154d04be0298bbe825b067c0ce804901eb067c0ce81dd12d60742079c99101e3413c4fb40b5810a00145898130810b233c2e085b3033e06640ce8171010a02d4014862110b61a14344810f01e213da05ac0b5119e320463c80850446301c00e8c9509d203cc186820b0f8a417411b83ce81e70e0c4a540b58262233c07980b51942088c0cc819b02960534186852501e903ce042802101e503d64538aa681e7007c04280b502e201c40cf81990336029c05482510d121a140798039029a0c3430489750b9a0e741d180f512a21f4a07acc0b186e2f9464e8ca9001e138c25d84ae81e725b4078c3a312e902e61288b10816b02140cf8199016a09444f940b5810a233c66a8c85194a41f43e2904d052607740cf819d00420122042c085178603c46428259044608240428bc301e2321412c88cf19aa00641c180b50f8a417482689f7052607740cf8199033a014402483eb00460f3460a80f301ea23da042c8a700e2233c1c180b50b66171423f80f1010a088c2dd80b90a4a2a9c18680d70a860e8c00580231295035e0cc819b029502e61118199033600e4186820b0f96053484a85c10b662eb42a68bc707462e72042c223033e06640cd808508b632044c882590f96425405c88b31156229c20b8525025e053461f40b984b2116c0cc819b033a2104043890f0de203343048bec810b088c0968085114e425c5088415036a0c941a5825904a62024640905d0332067442080471732067c0cc818f033a0fac24980b900a2035c0d7837b05e6262a042c199033624c40428918825b088c0cf81990336232c45d88af04b204b4453c42d135d0cb655c8046825b06640cd9097061a04b40a58c3281e3233c2d985c508fe0e0c05a8391033e06640cd838b072a0674652913919422edc22d89791176229c03d842d04be263c20a83eb09b203c44048c0b209a044416d832d217d25e60cc819d1082116c00f819f0336067403d842d04be263c20a83eb1012413402580510046077460580f3038d23fe011804a82e301c412585b30b8a233c23e8979072a0e0c1428223033e066c4dc807b073a10b40058171072a0e0c14285b30b8a11f46528023139505c60b88cdf19e6271c5e741718b66171423e88ff02e227245df48ff8332067466a8c851786118413086f111fe25ec4db80ef21863052467c13110b2233a23cc19f033211e44e64977996e1b0c654497580e22e142ea85e9137125b62d985bb0a8125460cf819d035e0122493c5250dc5233e1c1807107220bbc8984581833e066446785808e0b116422f8bbe80e301c432bc9af0c970154098c5b30b76151c3434071872a0e2c1278223085a05f4325865700e2113c2e0819f0b8a06743828025009601240fa8131081d1c166618c9d0e0a001c0108951004e2eec65f8575138d1c1663e8391033e0e540ce804b00920fac1008405197e007c12f8211177608de22a897082fb05f4382862d00ca0e8411b892712da12f24b9c017002a301a4b6c3a50b661714005831112a2009c20f8484924f05f438280650742088c21689270016004c008819f033a29d400183eb215e2a94028494988c20f3a493c94902fa1c1431683a1124e17524a4c3a502fa08dc38280650742002c2ec8950924f0e940be82370e0a019420d89711762249c62a83a118e2002c0118951004e30142f58c5f05ba13a40818c6c924f05f4382890b80ca0e8443048718cca12dc4858b3290b7067c0cc89728ed30c3442d90708e0b05f41d2869f8b8a16ec11f84528cb325d45e345c7874226ca0bec3a5044610b40cd838300e205f412589b906ae19640fd80b50d0e171c34f876900151a7e1d289b90a7e12a40fd800b07060e2c18f852507220e540098023004e1a7c6578be7186e) (ReplayFast.packedGroup 6 0x5be0168206829300b40f14131805a069207ec02d01f9028601680a0825b00b42e483e90b0e27e425984f9087103d602f855681df1ce41aa87a0819f20dc82d846104ba2854104869911d5021e00c832c810b00742bd4071805a0ff427a83e307ce1724043915f10c60e1424b84c3125d00b6038819b033e098c016805500f205bc04240b988b61062043c5c907a60efa01cc5e116b500b60c5835712c216cc2dd81490a8e170405c818b09fe00e425b802d01ea0c340438199033a1b7c09689071386033c0778ac705661572096c149031616cc2dd85470b8202e427f8039096e0c3404386df0e6a04c402e812c819f0e0c2d985bb0292151c01c81310b8202e40c584ff005a0e440cf81990336067448389c312ae03bc56382ef05660a6455780cf174906a622d841483170674038819f11250526038819b033e098a071c0050095035e22c9056819b015c4304087810e015c0668071073a2182043c08700e2066c0cf82630261021e04380710336067c1318657089e01540b786a0819b02e41c8838305de0aec06b816f00e2066c0cf8263019a020c2d985c5033a12bc449847f00ae17ec2dd820f0a8e160404380710336067c131839107160e541c180e3001a318c617853518e9038e5f88bdd0a6a2ffa06bc08700e2066c0cf82630cae113c3508005010e01c41c8819f072a0674024855b0401033606680d700e2021c0da80e30cb1035e04380710336067c1318657089e014c350827b13fd033604380710336067c1318657089e16cc2dd80cd00a617ec3508149041e00e406b8546829316cc0cf81990b8a2792066c08700e2066c0cf82630cae10b4016819d036a2f0c5e780e3178e224c5df87050caa42245a8408780e20b3c2f44071810e1f4c038408780e2052402b864a80e301c406681a880e300b40cf81990036007400a8c7d197e2eec319818b053201c404341a983f614940d485c10b6606642e2829a835307ec61d81a9198614d466841a9835211540fd852500720e2c1c184bd063d06a60f38cc30ea2416c00190af03f6149401c830d033e066c0ce82970446082c64e910d18b606a40ee804900a2009c01283eb197e289c63e41e783ce10b44f741fb83f62eec02981e704261a7c2fd4213842607ec5dd818b130a331c05c8687133612f2109c1fb1776014c0f3841b12e107ee0668985198e020c0fd86490426067c0cd910d18b607ec02c85fb044626146638649005a005404180cd0ed218220fdc02d002a03340f3842d2156330a066c985198e079c0cf819b03f62eec0668c3b0c921a7c8ab41fb83ce014c2fd869f10b62fa400681fb18b50336016816d1052020c0cf819903360e541c1819d001a316c8868633193a0a0c63e8259121e033447b485b930a331c0cd819d12b9084e10986089083134416886d88d3f1a7c0424829895e2fa20f3c19f0336079c32b47d380b2052239fc30d21f5195e4d780570cad1cd65e1853517ad1b7e01686df19d61a2468346df805a1f3c39f853119f11a2629a87ce8bff017c43744f78a4a1f3a23cc25d21f508b68638990842730ec668830f193904de00a816d026d063e3128662805b063c016842d033e066c1098479045a063c109823f08f313dc0164213805a10b432b418f805a10b40cf819b03cd05f613a8812805b02e40168c15033e066c1318059181e05260be89ae810f014c2fd402d805a1a1c0168411026216cc0cc819b0b76021c55d814a810f04c404281490bf500b620880b90b6617140168ba9010e11fc615818f042610442d985bb0fa5084e01c85810426083c2fd40878172021c0c78c2a810f00b404384171012201c41a84790172307c2088391033e066c1c585c50b760e541c185d90bce17945a68c05181e114c48685fe88f302e46158ba9082216cc2e283830826308c241873508be309c0cf81990e4a26ac5fb4413873e18ac893402d8172067c0cc805d1856063c36f802d08f202a40538c2308aa094434484128dbf0174208812d804204b2043c0b9010e2ea401086de8fa705bc2a346df8172021c5d4805d1856063c0cf81990152029c22a825104f6104c6118689901220d45fb8c26810f02e4615818f082216cc0cf81990b8a16ec041816f0a8e1a241cf888310fa11fc04388948d1302e4615818f082e20440b784110b6616ec2a385df0d8a305c25a84e710e213345ed897303da303a0c7c0b90a4a14d40c78c008d0b0c344fa46658bae2cca324c199033619220bec17d0bf517a60cd819f04c617a40df910d0109192629f80630299182605c8c3b17761f3c60745a38472259a2adc19f033a1034025454d873e1b7a2a1d0eb0d5504b62d9819f03321714054812d014d12be168855c86af339c3608ce2817302e40cf819b00ae01ec2fd823f06ae430a1bdc4d109650d2e31585a28327410c00f90de825b09ec23e40b986f606bc05c80390332067433284af000a043416d82b30aba014c0968ca518c632145f88bc3001a2392096c4af00a602e40cc8039033a001408682b30aba043c26c866506f60e441c58395070604b462a8c9517c22ecc00688df1902064c1a5412d895e02e401c8199033a001408682b30aba0dec096854318b200345f2454386f612bc05c803903320674002810d05661574029812d036a000416d830d04b2414487c41b5976200345d2412d895e)) (q (ReplayFast.packedGroup 6 0x43a2047c015115a27ec3ff83cf011e1d6482141d9806607642cc834e928f118426f494588b2137a043c461010d24fe3618d5292771b0c77249398a4e145c239c47301f924c63608f2a925f1b04780491d861e0c9a1fcc6c51e550f9e1fc84eb07cd2466156856c921f205c514890d802a2b62226c44d0779241e00687ea92073d3447fc6c31ea923de36286c31fc11f9e11487e691cf117c3f348b7a19a240a38cc361014d1ace29b80fc8a331b4c36c851916f10f36359829085470a7c151863482f3157c45b817885af00cc2fa811993d20ff408c82d707c9046608c8a0c85ab0b543d743ab87e20eac58c83cc8a43007438c44d389a6148243ec01711cd1af6315887c8cb3006432c460f88be183a2e2c0090b8905e601981788b730c6c35e43758be60dd21b9c0170b71028e1d080a2831b0d9c0c642d980ae0dca0dac2d9036901c6013807091df12644c648eb85a2268a118c3130461140617f850091af0cec41c43718ac20dc223fc51708fd1d062f7874084fb17cc13e438d8c560e3215fc2e5057d2346132806683cf079c00548cf8a2603f2465c6c51a5d23163628e088d2f027c15183970515163e2c6858f0d2d230619f893e8527007c14944a7815211ec46042b18562129a235c45b16ad073623581cc918311ac07e48778b1e21da1b7c35f006d01de098800906c60dbc03b814a917715842c280fc916720443af8807215e08a447748af8b0a13fc2da85468c0318ac17e82b30c0209a411048ab80c20c74147855d043d178e16282cb01410e5616884d101cd0e461308390864f1fc412e89450f89050e3b0830f072900fe01f8046814701640518143064d06de050820703ee06da0c5c5e30ec6062c4ee48a7874638ec3618e3e8e2f1c5c5488edc912b0c740af487d84f6017410e807501550ad618e82b490f3008402980bb0ad921c63f990cd0fda4134437d0bf10b72dac0d8483f87e2294a418c2591322005c8844829806617d40eb467582c2455a081c4e905ba040a21fc461142609843da88370ce9033e23080190c4a04bc21f83eb019e20fa412c7c5106a200638486768fcf09745028acd22c1167600385d106ba16723e9c36701411efe01787b785d6076a3d9c16f077d06f60de8b1a8f4707842e044698a321b2c5bc82b683b711a415b40d1803a0342057c1d903b602bc22547a182c203820dec2cd037a0ada22ec07b08ba01f23b9c3f12392141a3b4c10902a51d562e486d68ea714c43d8473980361d7239ac3f10b76141a2bbc467084d13ee1f384fb07c902962ca80a50aed1c162f284cd22bd1b7e08f897e8a23144425946ada192110402c86a18b96109a23bc0290fcd106e23b841a8acf159c07e469f83ba170234ec2d1056d1a66168868785720adc18682db01e119b60b6914e8cc716142a3418f888e063a32cc4611239195e040866322fe05a205ec0530179192e16e83788c93118440a46339afe1b0c6c2461985c226a2307cbaf0dc5182687f90951181176e0fa86088b0f12dc287c4b307d227e42c3855f116e03f2033c62700cd0dc62c3849701f90b5e2c682d684f3176c1858773126a05dc28785670b1a0dc407e41bf873e09e20dec35d037e06f417f819a8c1300941ce840d0eaa013403588608a37267c28d8579230117ee227875482bf0ae40af82ba8b87277447985c314f516462c889de8bd3124453d8587088e04bc2f081191502145c3d980fc82bf0bf40af866f106200da2e2c5d30b9a087c10e81bf10020a8422545c1a1e206aa257c14d095e05422ddc4d9162e0eba2d9c42f04bd0eb60f081b0807f00fc1d642998a7e0a6425b40bf817e01ea2bdc4f50af5167e13280a0825b04b425b45819cc613d47f244db84ea136c2ac42998b9614fc03182988af712dc018812c8ae312cc29b816e8ad312dc14cc2990969157615c89d7006d063607f818c855f0abc17f80a0820b04144b4455b86fa0e24144455788be005487e436d86da1cca2aac4c90969147628880fc8a030d740cd417b82f61402286c60f0a3913962e586d0895f0d840c6447f8ace127c07e434380a60a341a1807a88db0654286882488d3076c0ec80af0576112e19a835f01410f562f7802f05d617640d2832d0ba9090e030824286670f542f08333029204ba222c5d318f510e622c825b21d108d62668234885717ac2eb86ac883711a407e43d3802200347c984cf1bb50f1e0089066872b1f2c3cd813881ef006c07b41798bea05e44fc858701f90e4600b8a1b02da448a1c5c5ed00621efc43184f509ca161c1ac89f90a7203f21c1c58b0b2212da1bcc01b03921edc07d43738466099410d434788be251c20c41f383de07cc05041698ae20d1c0b44371892e101c1df43598966186425b420b8ea6082a1abc405004e01321aac8c50d8a2192037c42f00de28b2149d0e105250d3e15d82b70b3e0cd4050402d805a24ea196c02d11a10cae016887884d300b413442d7805a1e8a14dc02d0ad10a660168938852f00b42154235805a08d2131c02d08890916016844a848700b41a74241805a0b5a109c02d078d083e016846c841300b412240ed805a03b2103c02d04810806016837883f700b412141e7805a0caa0f1c02d13b506d60168372834b00b446b419f805a1a720cec02d06e1066e016866c833300b42aa418b805a0d6201bc02d006d) (q (ReplayFast.packedGroup 6 0x3b4a295c975136e26e4295839f0d5218bc1aa82bb061a2704078899510fe34f2295c2dd10060d5428789951c35070e4db835503860e8c15d86a9061a1b0475580f120de35020e1c2b70d660aec15e831f135a0c348b2857f03861ffc3608ebd1dae1ba429541c3a19a1d7c0d881c3041a27063608eaa937326dc1cf86a90c460d54008850f05760c343608e1f1d5620b476b480390063a8a4dbc6c11d2126ce8e887b493632a4c3ef49af8eb202c24cac229085e00444ca48ed91da08324d5c0050fd126a622c825b134f410c5d387b50dca46fa4d1cea51d423a9c4c0c01f10b710bc5a8885b100e13648418981096526564598b210ef9264615b82bd20e52636217898b83c221c408d498584521a1615b82bb057a1a124c0c4b9078d200e2878e1683f704344018112837318640fd81b892ff07d4202842a92fb178c15c497b84ee088239ac0ed06321cd2149c46104c20a4a1d6c2bd0759233e08f82ee82b3179c1679131057214641ae88d70e42056418f42fb90e6233c25a42f783d6009417d836f03a502d605a836f05ed254e43782d112a50fde53c84f109d6179426688bf07ee03f2287c4f50062143c43149759d7e1b0476048cf8ac6151a3efd04b08b2478232cc2610cb11ece3ef8e888b670fc42d946799d221b047474157801e19e2025c1570095159e24b856683e302840f882ee8d43031401281ef0091190e1f8846a8b0b1614467451d85ba023a0c2c5850a3902a60c280a882eb05d434745719d3a13263608e9a8987113c26a8a80894b17cc30a44739bb2003477643bf8032190a1ddc05908b90ca62f284cd14f205bc1dd429780b2132423984cf052e25d422e84a5093a1a841df42978986132425b8297065205bc2e583be88e714fc14c84b70f660ca21dec3bd078612642b8446788ce11ca28bc4cf07fa0ef2288c5170a21119631484270852119422147558eaa0d0436843b780520eda0c4c0ab015a00a4163818892ef009c1f149758986110a4b9cd950d36364a4b0c49f081d075613a81d4926344fc439419d82be460c189831903360672490c8d50141236e2b186d0917f17944398563226d1136264844c906308a4418420b8452082a1fbc3f722bd1f261fb8027141e0ef42e4849714190fee1fd870486f30b741bc476b861e02642bbc7c911b504a62bc91810251155602f85768893155407e4409889210243b5489187d62e0a437c11f0729216e5a89089209520ae408896082f317d42598179096d203e271879284a7438c129426380c614fc13147e58d8a34e23cfc4a90d8a22fa399c61312411ace15d8335056d110e29d86b28877110c21d80fc86db20ac1b687330d220e04250478b80b2109a107c027041d1e2616e88b0868702ec1a14641885e19023c3c5d90066069452682e105ce02842f1913d05711df61d891b70fde0af482d897d05711d2e18c80a086f305b412c83788d1724c479445718b961d2c23e868b0ae212d2345c5270a2e03f213bc26704ee00dc225868a8b270e0c3cf41e38b9617243478a170b261cca060c0a103c603023bdc0ff014d1dde4588a930f9d0306010805d018215b23b3c265062602820bcc03302f11d260f0885b01611cfe00a90ea8e6b0c4c02e806780ce0282376c0650ad111ae00c846a8afb034416e857d0a411b7e27884cb01f91ade25a85df0bb20ae446b843489170784008886f10e21ffc39a43e983c2006c16e85c087b3067c18c808885f30f6417c42af8b961724050837504da075c157899485f30da41f442058592288a0ecc01908c247543f8411789b214943c9404189d2069a01fc03f0ef6045c40780410fca006422d87770d6e004487e8525022e203c02087e5003200fc3bd845b0eee1adc0088ad309b212b425b877c8083009c08b880f12ea122c3c487770d6e00442e687e100821d2402b878721d61eb40ec82511052077484d8205022e203c01f877b0eee1adc00889710f161a243b341d98d6e045c4078777002217343f087490e9a122c3c485c903b225c416d82f90f15122e08b880f0eee1adc008804100ae1e1c237c25921f60c3415d82db11c90ece0b586de822f173483640f780220246001874d215e41340d582bd112100fe39f878712da1cfc3c38065007e01043f2403f8e7e1e1c01f801f00321e24237880e807f173401f906d101d00fe3a4873f0f0e01941d987f30ffe1ddc35b80110b9a172c4b9803f07d6430c3c5809108aa12f4059c5250f9e0c340af40918022000c85780910916212a048c74d21ba1bb43c281dd02da212c04881c3016603dc08b805092e71cfc3c380650b9a21843c4473f92ba1e243bb86b70022173483680590082203c3f2801704b21aec3dc904305b61cfc15d495d804a0c921d9c5cb0b9225dc40783b30fca25743c4801f12e525e600e875c92bb172c2e48977101e0ecc3f2802b12ba1e2c00e897292ef25cc4bac013002a005c3c5895d0f1121be87190cd10dd25ce3bb86b700221d724b8c02f12bb0bac4ae496d8b96018430688aa815f00ac0574435856e1b54181843492d700444b3c7510eba202c4b0c7f3165925762e481da92af0c142254919870224621a8c6230bae0d424a8c4470bfd123603280f50bfe11d40e5827b091a204c03a80ac925707cc53b490180aa24aa2ccc259120105c603c807b044605c21a7c45f04ba) (ReplayFast.packedGroup 6 0x17ac20384cd0a0a1ba400f897508b218ea282c6c31d45133604285ed0b7a101e11a8114830b17242668705226e29e4203860711b6061208ac975010a0d542f785eb0bda04542828e931d623abc7568e9f0afe3aca282c5ef0e6614ac74d8ea90a0a3b62295c5ef0a5617ac3a187c98d823b5a3a1c5eb0bda1f24399801f0d823aac12d84fb13511cce2f683619d7607263608ebc822b3a047418e911d1e250c7438e8d003e072412d87df05b60b7426c82bb0d663854011811506c20c7a374c6c31d8518ee12d84fb134d16f63618eb489f71ba437387de89b7007c12988dd0ffe18ea26ac3eb08d50f0e2df84fb0b1a16f4241432f8e86078a191c5e509aa0cbc1e183eb085a08420e1c4cf09662094887408586461ccc04281c31032136c76248198e6602140e1885f09b7133426d47e987f60fda3c3c00d222d1cce0cc80848e1f00ac1358a3c810b0c8c04246df83ea1d0420281770bb2253c30d46718a5e155a08dc11b0fde202c5a8463b9526412a2d0c45905c9152e2178229212d0b9656981a5952643f2071ca93083102161aa81a5038625d42a58e8f1d623b2c0718ebb010a3b4421789950b66046c7548d3f0fda0b941a2881f1daa077441f40859d760fc40088ebb074625d425287bf09b63b5470e84b90109136e3df88b481c725d476c8ecb1d623a3c1d181c30066038c76889a309b63b5434d844510fe34fa222c42f08be1fa4419883b0c761bf433840e38746070c3df817909e213ac2ef881905f6175409484cb01fa10042df849d01c611122a5c7cd034a070c4db854b00221efc45a84b90e1d152e2d086de89b700cc26d862b0a96156413a81730e660be434746df838600cc4db801107461efc3c3887f0d8225d47698e1f0dbe350243fc05d00151e1e4ba81c3136e1b043c348198c6e26e23c3ceab0a923b4a26dc62b09b516862d087cc89e7177c25984f305f516860e181a5136e1efc2d088b50972070c3df80110e1f1c3c3608e1f1d7a13a400e89a08b43070c01981db05c21efc0d285df02f213ac27889b905f6267c26580fd018f031c2d0470f8d823b3236fc01512cd18de16884d10d6d175e1f880d0834b0d5441081a50cf2070c4ba86371d76175c76889951d521b7c69f8019004a07d42a5870e8dbf09cc3a045d78746070c332801112ea175c75d83a30f7e15d470e88b51daa007425c84590ffa0fac0fa859b0e8221d417386b5125a0a2231bc9750dbe18dc3608ed31d7a10bc3df8e1f09d200744c78d4105ca256236fc97510fe25d436080111d7a0e8c3df85751c3e3b5c2a6c459222d06960d288648a9300cc40c41a5838617641c5854d006606944dc82e1133e10142a4422f806608bc2a6840302f21b7c3c349c1893a120a4dcc4e71082158c12449ad83ba08624d1c0331d623b4440c8ea893030fc4475c3cb0ffa1fe425c880b13fa12d246ec45b119b0bcc20c48c98452095a45dca9310a11f8e186911085db015c1c682ed0c1a02823e4c7e30f923b3c4d1842b1da51f8e75b89951d4114a63ac852884af078412d90bd0f8a1f0c82690af04ae2e323e4c99513451bfe41a86fe8df71f8c74b41c38df6070a2a3c8cd0a8d1bee11a83548a2f179426a88eb05a2134c16a86fa881b103419744498a2e133c08c89e9004e1f2427c84f1117611222a3c4cf221e12cc45784f30a8e159446448cd8a2e133c8878385096613c42a348bf873a17845994039873a00e242dc4cd14f244dc45f86628233009c08c419983322332416c4b50966209629284d9211d070e0e188219d621f363608eb28aff096c0e4845905b62fdc88187cd1079070e0e1832389520d520e2c32306d215fa0e1c97503863b647478e9b1d8a071475d882109163b2a410ce9b003e3b141d18e8f0a0a3aa431b8ed10d5218ac387c85b1da918de1d186648a0b0e8c2158ed50aea2654768442b84b61164215870b0e1e19dc41084188857116412d8439104a08320e2c9751d36071475489ab1da2143c70e83e9803625aa0e2c3a3002225d474d83e91d9607844ca850f1da2387400d86151daa1d640e243e992ea3a6c1d18011132a143c76885751c3a0fa476a801b05b623721f4c3a30576143c18685751c3a20b476a41c3838614aa10cc42b0a0a0d420e1c1c304320d5416d8975136e26044d583e90d823b3476989ad0c6e3af21f4c50f0d82211c1f487b8930325d44db83a30d82278476986a90c563b5c4dc89811d7926e64ba8ed300220e2c70f801b12cd263602b8444916b12d445784b287d30fa47694219838608641aa8975136e26ac45a86c11d7a3b344c68ed2936710bc0d449ab8746278210cc1c306aa26dc4ba821907461b0475e85d90d52007c599862b1da6256642d8ed691db41b46a0480380ae430a10cc3a305761aa410c844487d326ac48f41c392ea070c29589b706aa270440183a313820fa43608ebd1d9a185476b845912b10fa61d180110d82143c7668615108e387c76b87b507d2096c82d88ec935b3af43498ecc916b0044360850f1c3e3b3415b82bd07d1211e70f88b51d99070e4ba81c30a56211c1aa887f136d211e1aa82db136e270442389a9874615d43608ebd13523b5a423c0110746143c2ba86c11dae211c70f41c9803e096c22c89b30391070e0e1852b8d823a720e1c975136e14ac0e1835510ff2704401c9950d82)))) (q (q (ReplayFast.packedGroup 6 0x5e4278840311d90f763608f9287a334e43608d36841716fc43a848280df01bc10583779f020a6e3608f7e841701bc105824d9dce1b04772420b882201bc105860708220e2c1d183770aea09344ca87e905350dde208838b068f249c4ac884312710a6e71a8f5711d6355a126c94f1c79082e2f6817708aa082c25b85870a4a004c87e420b82ee0f7458941f19eae06fe3608f5480df10442fa80330f7e05e40ed84d905b6165c303820b00de38a44588d4c80df17d43df817909b200cc0ed82db049a01bc117817907a217d401981db05ce0b8427887bf040610441d181f080df17d401981db05ce0b840bc84f109d60f9450583ff01fa0e1414d822f0a6a00cc2fa8203074606fc037424d9aaa22c4718406f80de0d1a0dfc1bf0c261ad412641bf8412187a037c30f0a6a00cc2fa8203082218bc0df916f0c16075c128855b05120a7c04c831f0f9601bc84a8f2d0dc6353a105c5970822181c10585f50f7e05e426c803303b60b6c272850d08220e8c30a885b06ed143673a88b11b410dde2fa83770a9236744758e7086ef35d44758e4e8417165c20884e50bea00cc0ed82e705c205e427887bf0a1a16fc2418247093a092425a837700a207740f781f30bc60ae4186833b0a32082c01f450d82f213ac2fa803303b6165c208860709ca2de4278885b080203f414d84cb0da200fc4ca88b31faa25fc82b429b8ac60a6c25a44e5845e17d401981db05ce0b840bc84f10f7e080c20883a309ca0f440f8c483048e1dc424d8249096a176435486170c3618bc36381f107e6187a272c4110bea00cc0ed82e705c205e427884eb04060e8c1f283ff01fa0e142ec86a912b6132c31785630db21394498850d03ae00dc30f498b9cfa22c46d4487589360b9c1708874868f351c77f8f0104ba0d1a4bfcd7508be3f42476c3ff11d925ee3608d7a90eb176443a81f10596288a193ceff064e3c024accf8b11d635824a7cf8711d6357a4a1ce730d8239d249ccd650d82358a493ce4112371b0471f48ed81fa14e629c895a91d70c3c34448dd92fe1b7a194c03313d6282c27882470ee20ca2255c75d0fe612ac1d748db8bc60ada304c609046d03de00f80f691b3016c42248b58b92283a447c011001a378243fc05b02c21f7242fc45904b62e9a42ec05320e918fe01080bb0c7e06ca423c5e3014224cc15b4845873a41aa36dc0530fb9065e00b90eb0f961b6c0cb483f873a430a41dc83715a206b2419c8331235023e271808e9067413c36d43d787ae2772412c45911f92086895890c903b09443c6481988be1052409c2351a511f8e00d8148822f139c08b837a8fbf284c14987b909b2425449384b68fa313641bd44f7861a13da3e6c45b002e0b923e4c45b05c91dbe00b846115a621f426c82db0ef1123624686e28723117c1c8419788be065a37fc4590dfe1c12191c45b06451bfe84a88fc8de308cc05046bd818a18d22c6c46104c21bfa1abc057123d0c2e0bb830b06ae16344e045999b3e23246d3448da252284a07bc1e101ed0d4e6df800f1df1077e00b87c8832f096c00b86f10ede20742cc874d0fd621f41138353107a077c86e8a15032e024a014c48d00521af23e4c46114ca08da3b7c01704b21dba35ec4750d7a17fa1d9c46104c22bd439382db07651ece87587b904b61f8c87d4743803e11843e84733802e11ba394c6c31de91c7e12c870508c2140c486439b885a0e6a389c00d1bad0eee248844707751c461d0906a8e0b1f2c3dc825b208a4464821414183c2007c0a042378f721f2c11b46fb89d21e22374c71b20551b4e34b821c8cd317ac7fd414983c2024204ec09d0291198e0f086628293172446c84410e9e0524394409d80b2172446c90c90e9e027449c4663802e166231dc0110fd51816013832489e7017413d881288d303741aa41418e9a41cc82682bd111e1a4a08ac4590a0903764ba808501ba181c33c81150ba215c42fa85f308d23aec76a845910b63ac400883f1028241b469f4469810a03742b885f30bea25d43038679022a17443608ebd1dae216c22c8eb300220fc44768141803223aa06ec11510b620840a086070cf2078408a897501ba3aec1f8898b10e210bc3fb8ed1097213cc45a40dd8282181c33c81e1022a25d43608ebd131621c41f880dd085e1fdc70f8ed3097213ca0a0c11510b620844ba80850be2181c33c81e1022a1724008863b1db23b540a08e1d0036264416d89ae8283009c008886309ea1494259835907c612e423483eb02820ebc15e87ed0fde0ae4369881f1016217418687130c0a106433487108c77021433c8011022a1b04013863b1c3e2114423463b8be23b5c2e8886309ea12cc1ac83e309722ddc1f583af07061fb486d904d05b642e44764607822a3b343608eca8b7b0fc40078a26822b04541aa457f806e08820c2c05d20e9045604285ef0ae219e40428115030a17ac4ba87330b7a3b6476a8eb10022116400f85d120da34fc2bf870921f916f62f587c912ea1ccc2de87cc899b21042739135099a235a2dec01108b2174436091171006387a2bfc01f04c226c4307452b80ba1cd44bd82b8899b2104273837b0e3e198a203c4e7104a0dea08ac407010a17bc37d8975010a17ac2f684070f6604542668ed51d763b1422c801f0a560c8c6dc452b803e11640068505a1fa12b456944cd810a) (ReplayFast.packedGroup 6 0x10441c580050482056411a85ed000a0e7c1f4866505f2065a1f4c06f00361b046d487b31ad90be6037801b000a1b044b38da482b3001430985f102b20fdc002806f0a1e0e7c30a82f91a6e368c1f48d7a85f302c4120c6c11a710566002839f0be218542ec83fb0826184c0ac8da31af626546b5415982b2065e3608d7c82b31b046d289951ad902c600d82dd0d8243ac6d087b9016100160378159000a065c12082f8875b438c3b34241800a01bc0ac839f1006065c00b83ad1e66090479b43ad832e104417d80dd0c3e216c300801721d61eb429a86890aae0c3481a8fdd075a0ae217dc061123d065e00b839f0be218541fb81970ee20bec78088411e5d0bee33182fa832f17c42878017032e100439c8f0110563cba0cbce5312ce39da002c15900de00140cb84450b96218c29286c11e6a126c77b4445888a218c29286c10d7e0784331848d1f6d1afe81b8faf09370bcc37144458d82111472586631ce9111600b82dd1155065e0ac800500de0e7c0cb84451006132a222c39f10061b0473a87eb1cf9065e222849a800b01bc1cf85f10c2a143c1fb87770be2143c20880050996005c3608e5512d639e20acc06f032e216411a815905f31ccc00b8fb904823ed20acc41103820e2c44085ed002e0e7c4f081591ca639dc3908db082b317b41cf89e110b210440e0801702b202148d286bf05b621f479941598e7220443f981591fc220ac81d41598a6a0be482b855709b211540ac8fdc8d7f10441c586be90b30e7c2f686a90c2a18ac1fd80170e661dc67c989671f61065e037801710b21dc40cb86c11e6a1ecc77b419780de10441c588b30d82392c0cb8e7c9167005c16e86c1115711bc43e8fb690b317b41cf86a90c560fec42c4881899a44d434e8395063625ba42cc39f0bda10441c586150eef01bc3bb86c11c96395473c884184a620aa273c4e709991dde16e80170d8223947ca89671f65139e27386c7040a20e23b8c5ed073e2634354472183da20aa36ac35902b11afe1f7831d234a0af44a58365218a24f230fce7b0fd639ca300d03d0fd640e22e5c49b09971b04718449b85ba1b0443e8f34888b005c16e86c121d621f43dc80b1206d001616e8004880310441f080dd002e001416d82b705760af418690730d12078481c42fba0623eb44ca8fd2800b17c41f080dd11621ddc26c830d0b0e0ae415d80050c010be629a87cf223222c2120c2610eba1d9a094c2dd10f90236268810a80df02342fa803303b60b84120808d02f217d4287884107ee0be401981db05b61364208812900de1afc17d86d510b21fbc2cb86c101ba262c69c85cb1c610bee7298e7f1c5e39ec73b869b088a34da094c17909d617d42878347025200cc0ed82e105ce13c42ef82090b2e0bec26580fd080216fc3b8849d0936187c028872103e51afe04685f510820fdc20888590b2e037440c88810d82368c35f8d7a910336946aa8d7d0a9235b242cc09b011920063608e7c8fdf1b04725476788be204441e88010dc51b563608e788d7f35ac4ca8d528b9708a447341d7854e075a1bac1e90462028217cc08d10820abe1cf85f50c2a00cc0ed817909d62de417082e705f20abc1c482cb0d7e0ae419d85190daa172c2658766855f00cc4cb80a1055e1b441ba84cb08351a56050826d125518de7d986c11f6116be00a89e68ae3097434a434789a20dec275834687c318ac25843478c6e1a7416888c682b312cc2d783e0811b21042088571116610442b883471082218c27a84b30062056406e835907c60fac28785f10972149442c83af12720ca43f787f320b6202c3ae84190dc6023404c8f8a90b30d1c1cf88028ae321641a3c9d506ae22042f88571068e0ca2440c84113aa1044459888106ae27541cf88ab0ae20ca430a83469167216c0f848ab92ce21ca440c8810d82358c00a8e3e9103359400a8e4090eb185481d48738c2e3e1a420c02d10810ca61948f48908317e40374819806605e40ed84d912251d9e20d868c899b18dc26645498bea15223aac5c90ea914ae150891885470e2415145178c4e14aa206c40d0a2d1cf6138876688db1cf423646ed8f3e21b236fc5ef11b919a62f68668894b0e8c25246d98c5a1bb2363c63710811ad61508956819f1784067461b8a6a43f230bc6c11f09184e2028d548c1724bc78146079b461b046d2450d92f635f2105ce5302971b0472a406f80de082c0a58376896346944558365051d052e2fa803303b60b6c0bc81090f7e104426c84e50296181c28684b11162158e3608d9e89631b04739414b87460c74030896d01b6052c59984b102ba21ca272cfaf0d823eb2105c7e90415120e29a8556845f22042168abe81bf0c741f791a501be25a40a5420b80de082c49c8411071617b41d1822f1c823d5c7a480150cca259c7c3422f88220e2c2f6822f037d0ca63608f46845f0e8c48d80150d823d1c33289671f09082e208822f0652082a202c6c11aa5100e77b86c11de9082e2f684110746082c3038403090610146b644838bda0e8c3608d6b080b199436f44038bda00cc0ed82db02f21364208838b074622c420285bf08aa091c12484b50972100c725898b1caa199473c842f20ce421440c4403a0ae201c841840320ce1b0473b86651c91100e3608e5287ff35b43608d6a841717b401981db02f213c4208838b0416)) (q (ReplayFast.packedGroup 6 0x94c27087ff069a3c021d9c5c700c60ecc44a8728876720fc199893f08c2096c0ef825309c620f48b08e2a86eb03c41ba824d07660e1429f84b709b212d425c80630ad21b6487b83bd07ca3c9c6a681df1ddd0f9621d841d1dfe3bcc1f28506883b077c20e443b9a8e35543b986c1089910766a28ee9122a0fc432c43bd8a7e44da1d9cf071e1e3c6c78f83b31a96118413083bd1dfa0fc41a68af50ffe0b6c12991a51dd90ef66a5846104c2018c1998f1d22c220f444a82531dd90ece1d08b7286eb09341ba8f051e223c547878975003e43dc6a482351df60fc41a683730ffe38940f683b31b810dd61ba8384852f110414b83bd0d590e1678686c11e150dd6126801f06ea3c6c78f8e89070a3bf41f885c71a960d341b987ff1c4e07b41d98dc2870b3a2478f8f1b0b8e01646a583a10666430c78e83851c4d0dd61ba824c8837110454a43f78e36222c6a243f3876637221f2d0ff046d017e312805f08ce10ec213437586ea0c921f1c3f100050e462748e8e86eb08d41ba438b9aaa3a447188f31070b05b43a1437580420dd47458f271a9a008c23082611c520d1c38f8eee86eb0dd477f8d511d1a008c1f88e2d0afa3cca1bac02306ea3a147118d470e3e118413083471dd10dd6011838b080a0dd41c2438b9aaa3cdc0818e30870b10141a686c10ffe1eec71743799aaa3a441b98e3086eb003c1f8846104c22bd439382db0d3a23a21b9c461122d0d1e0af86d9061a14943ca40038006229484185ba86871b147dc430b9eee1b047bc42f988be415a179c6e308be097449487f085633db43618f66855f00144324289848a0d0a12ac0530ac215943ee4249802a10bc0088aca848f186417383748403173c25841f7840225f20fac6c11f4500161b58004837707dc0dd41799c3e1b0470e413b9b521b046d3412d8fde3922094ce650d82398a002c02d0fd20012087c30f0fe103ee74d87cf1c7d02061878478809723e44ce872e806314fc0318568800b181400280f1006200140354031800a00c41cf80810096043c2ba8fc5002204a400b812d07c203ec7d0412d873e15d42f880dd025a18ac354412d802e00447d0825903a2279c80a4129800a3db2087cfc5002217c42878f6d1cc6403c00b800321d642bc3dc87488097020400280310be2143c1cf810f0aea01c4008812907c204b402586c1202a20cc7d1412d9c723da42d78f3c825300442f8800501ba1b042878e6502523dba087c081000a00c4087807082531eec3c487f309b21b52087c5f10a1e00443608e651ede404400a825481f7279c8094081810200c600280f1000a00c4022c099202d00c6002806b13aa011427a8179071600140188f6d1f8a18ec8074031808a061c86d82db09ea12cc25c817900620014038801106b20f8c1f583af0fda413436090b91edd03c678c86c11e2d01164ea804480d701ac6c740998d824062022c00501ba011478a8d491e2e389404c8ee104c205b41cf8a1b0c961ee426c879b096e1494013834902763bac1878f18813305b400a839f0bea00cc0bc81db09b20b6c07d83490f063bac82d825d01323c62022c0dd000a01140788d8f1f8a03747318011202e3db413087eb1096118c80740f1800a01ac022800500e2004400286c1203239940948f6e80e31b047e34045800a0f142fa8179008a363c2c08fc500222062022c005008a01ae3608d90808b001402281f5061501162fa817909b200cc0ed82db008a0044458804b8d823992022c5f51c9a20641a3888e808705b429a8372800b001403883fd05f20ac40218a0f0a3601aa021c0270822172409684f907ca13c44e0804a800b00140138b13030e0e7c1a48411091a011427a886321b6043c46184b306b2149401682db0e2e157c4bb82fb07d2010c17980f30d0e105c11188c108390116016848d000a009c589839f0692104406e83fb05f61004022871705ba0fa41bc80f100220034063c30f1bd90116013848d0bea05e40ed84eb05ce0b842bc86a101420fcc063804501031b7c157404582f213c427580fd004e17d40ed82e716260e7c1a482891052256c2088249070a15941238081008a16fa1bcc3fb07220de420d84d90be2161a17dc2fb07ed12360138b1308221332226cd53002235ea224cf330d823cd2222c2b712c60ae2200c4010022003c6d643fb87f6004438a441b9dfe003c6e244019c4600346d743fb8e1a3c021fbc7131dd10fa61f38d47001a34a21f3c011001e349a1ebc45508610bee008800f1b790be626788b508910ac62f8802707fa0f9c1f2844d08350016016800484af265c499406b873e009c49a889300d6002a120c62709610566130876681bf1b047ef40b1802e117c40d406f8a7a037a002c0050c260be4002815900de0e7c0588da71b3e090469b84f50a1e15ec43184b30b9e149425c834714f235ec4018d6b0b32095c8438da304460ac2120c00505f202c46cf81591b4e01bc208801b0a5235ac17d885b0e7235ec3a6882b209a0f5c6d140b185f200140ac806f073e02c41a3824109ea143c2bd8863096629e42e7852509721b046d08da91afa200c6b68257132a421c1118da5056310b432f82b10cad02c617c8005016201ba17cc41102b208d4037838b000a0be46d38d371af6006c1f487b31ad50fa60378411071634dc00d85ed073e19944b38da285f3) (q (ReplayFast.packedGroup 6 0xac175832d231d13ae05d804889bb115405544db8452007447d44c78cfe130636184bb8d8a3ffa255c6c30f3e1b1481c8fe10c9a384a24dc02b092717bc249844983b60b9c22444938bde1c3a224c2e103ed105636186c52079101e3608e0487cf15ac25a40438cce010c1d9822b800a0e120d4c31d11c5069603080050455053e2238330820b36ec25d8edc81030e8c1a4831d234a0fbc0a789010a7a0412037c449008710541f3841109ba069400083b3008e118c24d806f01ba0204203871707d2010c200408188b235547738f03010238c2037c463000220b403084b1234a0fbc31382db035201bc36083fa835335547738f031e6242e421787b9212a06a21f3c1a50766011c1e2841508c6000c24d83e71df6003c4a98dc087cf13741d980470c5a1b640af84b10a4a0c3424983b309ba06941e2892f12a60fec38b83e702061002249cd551c623b9c748846104c21e52231c3a301990dce0328860834b0ecc24984dd034a0dca037c06f029d069624984dd0766011c2558187034a07be175877505761acc18c846303de0282255d1a505d60692249c0f109ba0ecc02386d90a7e14940af830d0926126e1d9804707970e8c401433386fe0f2a02fc6d90a7614dc02f83330a2d124e33c84930d82354c3e78e2e892735543e78e3088c725043ba873c887709cc25891a507de24f42e782e702620d120d2c43b0349105611a83b286e7118c0d2408184c20dcc040890c845718b41154391887a15520d2c459082206941c843f78a7e15a2115c53f045627c43a38484875b09841d690b887970e3c17188da877b18b411f844713ba1a5c19843a98a8a12f21bec62d00ca0df41c4828b0e890e4623b8ad308b23522193c45b00320b92129c253119a1ffc45d40478892011c20141918a22131409184ed0de6148a069c4c50981020686e83a90925011e26e80d308c602041d98047105a064420a84db09a21c5c2d0419188c6184c12e84590822064421881d18b2e03720c8c25d08b210447188f37128e1fe4890905b1016243417980dc81a70f14040841109ba085c22c83b301a6027c21d882d00960c9c0e8825d0d822a340c88ee4864f3b9c24d8a930779074621d8d5303a2350a069c4dd010211641d98047005e1efc17585ef05760c34193868b01a6006430940d387e20aec1868459074626041e587f90016416c06987f107cd0c9e78183271a8d074622c825b077a2a4c8e940818766131c0408e2521ee3524230825d1e323c5c00e84e923a5020626383b3008e02042e380010746074412e8391095613ac1fb84d909d212dc292876b1d1d0fde0ec830f07ed13ae74880590e3e218477344ab88021f4427a43918746018c29f8861096e13640ef81d9113a1c5a0e8c3a3078a0fa402c886112a6000a040c4dd076612ac263846309d613c40e88461010220541c883f784ba11848e98e8e810313c423180811c2907462318d311a760fdc0e8875d1a8609443ff87411aa6175c6a644eb80c614fc25b84d909d6184a27ac4631c6234c4230825d23a638ba278ce911aaa192471844eb83b20c343b482ba89bb43dc1d943cf896a1f6c25b43b187620f3c21684550849131e0d780f087e70bac46182bb09b20fca19cc339063d041e29f805907461f840b0814d020e277a255c0470c15126e24d8ee6892720245a8448d82d6241223bc0190d9d10e625588a488330c6c8b14047846a011c20c8f1e885714c44074419913e011e0238419046a3bb220cc729008f08d402344159a8610ac6aa43f3861a07621dec45908322024826843922320fe20c8c687140e1b345454047891a0ef4278804708d23c840c88e27003a13a40348f228323011c23b83f2808f116446c8d4b003209742758ee309ea389c26388cd04a608dc0ef87ff102220f428184dd008e105433b8093012a124c2a7842b032113c627884f908d21b0c37f8ee489f313d4361839d078a38bc8a68ee520da077c6a944f5873a115a278c45909e213ac23488250d86202482e86551c5d13c627586c309e2006423b8d5289e311a422c86c30a62423c26c88c302d60eac3ab44eb873a00943f044c789d20b7442f449b83be3552179c05505e512361de8f0f077a228a04bc675012e2402231c019003a34c221dc019003e350a20ec9ef117a2d5a1fcc25b20850fce78f8e891e42352c79183e588c224721dec3c507790efe23083be877b0a5c1d9c3b30d821b0c79143b39e6e1b14790429780b20a5a199c5df098a0b1437b86d680cf09a40334003870a0ccc078837900050eae79b830f1d1d0de636183758d8a3cda001c68b049a0dd41bc885700060e841d5906d1aa90eae36083a120da354a001c01f0c52000c201823721fe43bc30583f10756011c216838b88aa1e2a001c15f0db20c4c18c860b07e20e2c001800f086e0e346e4844301420b5626382d48717182c36c853b02be0c6418986c10006003c6e3838d05a224dc3d780a086f308d442b43758c5200c442b433386ea228c1ba83f906ea227c1ba8651076609341ba83790666080c1d0906d07790cce1d086c500b20ccc01084410fba4614146433387420ccc861838a86f309341d9837507ca1b141d08f0320da0fc46aa84610b7a0fcc1bc43e58b8e0e84394806521860ccc362838a876709341ba83f9113e19442e383b3112a0ef6394893f03be) (ReplayFast.packedGroup 6 0x5f47d3854905ad00ce04d824302e639b40fd80330f6d05ce121809b12ba021c0b9900700660e7c0088fa7065e16c20b9c08712ba026c121900703f600440758033205640bc22f848308d209c4813842f14420fac1e181728487026c19580330bea026c12181db05d621aa121c09b06560c8c04d895d010e0e7c2fa8249057e11a412185490c2a17b2121c24310a90afe01985f5073e0054008861102fa21344758615205109261918015013625740438011049243ac3ae874d0f96204486e86c1057e40b2197c8eb108640b2124c09b006617d44ae808700220cbc2348855006617d413882490bd90cbe00a8611109a0cbc22f86c11096123c814432fa05a40942a886888647026c4ae879c8137167404380110136141419742f39cf215d473a409b8d8612ec043895d0d860cbc04d832305e613042f9839f0a921b1443a42f3802a00443a690dd0e7e1f2c3dd88110d8a40f415fc01510860bcc234409b865e1b0c043895d01360afc1a185590b0d0afe0088343002a1d4440585f3057e033c23480e502da14c435c88830d8a16f2197c6c312ba112204dc6c3068612ec043801112ba026c191c0250bea1edc2c3409b81363fec7f286711ffd0b5e30a9026851f09d403284ef11aa18a42f982e101420cbc28b419f8c5a22540cf427d84ba1d7423c883d0a8907ee2fa8fe883a7279c73c40d585d609f406a88da833f00bc175815f0a5a07ec0cf830503a5067e0d482eb005e019446a81fb033e074a097c6c11f39021e043866b010e23da067c2750c560a3a043c2d7010e2574097800d019d04be2ce800d00021b0c362901b0646384a067c40d1091021e16b85070a320f6401c8025073a1f8404340cd8d824022043c5db019a0f6404380cf081200941e2886d1706113c205899305d6076c29682bb0d661b3418f865b0702128a067c52310d1021e1ec80cd025e0fac04380cf10d1021e0438fa487b30f646cc85a507b30f642f98025073a13f42c087b70dd9160601285810b631f84234456b85ce0b8434a838903ed13f629483d9819a15ac6b48d950452365c2ed8973004a16c41e28d99064a085c6c4845907b20f1407584e909fa2d4a1ecc3d91a6915ae00c80cd0bb625742b5845b0c16187c4b8841c8c17182c8158fa70fae409a30fce451cd239ac2b28e668c171eec3ff894709d2214480240cd873a03322c0c7bb0ffe20442c0879c8a47118400c85e10a4610748034601a04e17b6360902885b30c748d289d705ce0b640fb45d787aa1bb22e1c7bb0ffe20442c09005128e401a2c0c45b0a02137c81741fb85d600bc39e830703f5141e16b85070b3a14a401285c30b01141e16b859d12ba1b0c28384488b9716742e1c75309f1141e00c85068b7f1b1481c45bd93c240ea2ddc6c51be905f6019817c8b5f167428c45a58d82366a2cec6c30d8a36aa2ccc6151ff1156601782eb0ab11646361903a85af0b5c263432b8d823faa16bc2d7062f23dc33542b5844624f2138c627006617d418e8061062e0a3c10f88d104e20cac05082e10569161e3628e7e8b03234c234457d8e7a0aea2bdc2e10e790b5e2f282d68a0b116c00c85048af33bdc2808eea8adb388426f8ef480db1024036456b9f3e400c80290010acb11843f345558c2a35da2a7c7f307e216ec452454d88b643f425688de80db113c02b823f0c4e01b432f45458e1619da1fbc0630c4a0fda14cc2990a2d14a62f285168a4713a423b451b9b4215d46d245199b361b046cc4517874217cc8a8409d8b9e0272287d0050a0240b21a4c3a30691140622d905689eb1a9c3ff885108ee405a0bec0570c5609d4491855902fa140411044af829a164425744f18bbe170a270c00d21d512fe008800d1bbd010e0218dc4895717bc244449b801a168219ccfb71f72377419c8e4a89130e8c354443b80863c221eec3dd1f29105e2168a2087b30bac34243458a5a16944a0411b885e046a19dc4bf212a1c1a19cc4590f0d0aa60218f1e807317cc01c427380863cd2135c791082d055e1b5808902ae09ac4788469076612ac42a82730056039483485d10f7e076c27e82e70e620ce47f19005200e398439284e9113509ce0158feb205a402481784590eb641a47e685d100221efc88b8e6e84d70dac362815711e211a413586c31ffd09ae01580e520d217443df84fd09ea14c444c84e309c239fa0ebc6c11f35055e0ab81cf80b600ac3f081610ba216e40ed820505c2028413581d70179055e0ab808980ba09cc015843b039e0cec2e78089043a1d1418c856d05520284170876c8677073c21d805d04e600ac24483450c8e0b9c29580a106260ae419e821a839f017413982eb128212240e785cf060a0f620abc36b02ae19fc260815790aa23c40ab833b08d203941d9879d0956126c19cc30f0a6a41b402980bb111a05c42ce8338893740b48178e0508b2003488b849b1cdd12ae13f87bd05d60b9c43c433b89e209fc2f987bd05d60b9c3a08999125612ac2f1897d0bca0cec28c44f191e2055c27c8355082a1e5c376849b85d60cb483644498d8a406a0abc1570be62664015844882af0ecc478849b09e2055a249c0110e59055e02d88450f3a1bb42878867005611643608e031f96055c24990208a1f3f34008902d0a9a40ba24dc49b00b613c442284aa8a0f045420a44f98d8a13d6361901a89e3))))) (q (q (q (ReplayFast.packedGroup 6 0x8d410540878066061c025808709b2230c08480ef1c8d042602580390066061c04384d9118612cc25c801908c2042400887fd07e204b40af81350d820744739413583a239d2084c04b0066061c04384d91186042436082351ca504260028099852e3952043c0330072012c04c808701de03e67da86c11f6d03be0cf80b9900239ea043c01101161fd48578087025a0bac1a282bb0d6644ba04cc04b02e60f740cf820a809700cc2cb8099002225740258039003200cc0e0818708d21d74324881101de136427484b7202e149405c40ef80221aec3d680190e9a1e043ae854f0fe605b40758005116203e416d819505e20adc15d82bd061a41c40d887cf026a089411385250aa612dc25a83cf10ee12e42b983af07da07943e083db08da03bc36589d2813300cc2cb895d009600e401984690132136427484b3096e149408490171fba1ec4267800d1c1d04260b6801908c209742b8890f0e4e404c4488fc4813300e44ae8469009600cc04c8108825f116c187866c821308d406dcfc31fbe14d43c9409988c20974410808b80322522025c0330b2e00cc002895d042e022c01c818708d2026400884f509b212cc25b85250095026600c84631f6a3e847c981c30936376a025c04b02da1eec3e78811061a0ae436680990a02405c23089bf0e0226f204cd01b0aae40f2045c0eb007200cc00284e90116104422d8851042e1fd43fd90830f0a012c04c81090f26149425a84b901b61fdc1f886c11f5e254c19c40db81d613a406d4109a34a04243c940db800a1e4c3608525079e0e0c06d82351f29026627480eb000a061c234816d0a4226fc4da82db0dc222bc15b89bb0d9612d2045c033025e2574025803903ea022c8d283ef05ce0af404c831d128e1fd4857897d0f8e099415a41d18e8215ec2cd41c9840222fa097c03312ba08d4038408b8066001410b8039030e11a40b6809909d211844df86e7034d00e6019808b0be61efc00280391cbe1b0472e40398066022c097803903a2004400281c9132a12947fb41c9802a00147f281c905323aec18787cf13ce14942488ff683a300e409780150066022c0ea80051f3625ac13a89dd1fed00e6019808b025e09b41388411000a3ef401c81d11fed09c6002895d1fc909b600285f307463e6c13a862b0486092617685d483ab07540028fe483ab0334138412f8066022c136812f002a25ac36085f3000a0e8c2cc412f8066022c002812f0d820752097c033011609b4097841103a307441148411002a04ac4f3800d049214d43b0830f0aed09260028fbf0a8e37d2097c411000a092406e80cf025d092609584110d8200147df8f9d0696216a121d1830b5107567df80391ff103362f9819d051e0752045c033000a03347fd80330486033412482710392022c208845f04ba10c406e80050746115c72e4249848603340458411057e00ca121c0cd0486022c019800504920b8416b845f1ff50b8600281a91cb90b5e01981c9082200140c380dd20ae201c8578e5d04fb004417587750afa0d12124c0cd0486004404584110066001400a827d01ba09247fd427d80220014258862712ce3fda124c45f002a00143ae8483109620ac12889dd1ff1033612180110066001416b8249019a00141d1827d05d60aec359830d05c20d141af8457063d0b863d5905b0d821fc47ce424981160b5c0198243000a03340088411000a09240e841098a4a12dc08480da85af118c01942438066090c11a82d684fb001413e42bf857e074216bc0051f790afe0028ffb02da005400281c90a6a15c47cd424988be20542418f9c839300147ff40cd8d823ff2045c033000a0b5c066808b013709247f2408b811600140d78e5c8117001404582630f7e09f2045c2bf0022026c0d7808a81370afc04d40cd806600140e48fe5039203ac16b80110066001419180cd0a7e00c403184b50c4a12e47cd899b1fee109411482e0819b001419182711ff6033475d4323800a1b640af85250a7e0c343e78eba83930b5c0198005049200540758011000a0c8c0e4853f00c612d44cd871d0849072600a81c91ffa3ae433d830f045224943e741c9839203363eb80cc8647004404d80050db2057c18e8525061a1f3c0e442e1885a1df216bc033000a09b40b98fbc848700cc002824302e708d4019408b800a396c72f804b030e3864187810f123a05cc3e5808b21d50afe002819f04fb1b0472f4271800a3e6a136c033000a2574124c6c11fcd090e3608fbe82e709743928987134a156c89740cd802a43ac3e58815021e115453d8ff881370014097408787460dca019c09b0a32026c06681730486257404d8173019a00cc0439007205640bc736824908d21efc2e884568493035c404905d0bae0d3433042438be61efc736417392ba026c0668243010e00cc803845b0be60064008902f0c3611a40678fa702e6409c2f98249065a1852124c6230be60b9c17081f704da1abc34883690d1d090e4ae809b010e004401980cd200e170c234845b00320044815902f048609f442a424384820c7481385b30cc246941f789d705961d04173859e82e7116c0b9417d818a19d2066c033013625740438011048605f406642438066021c00884e911be0c8a0fdc9e7200505f636085d70c86408a0b9c025067500ce04d82431fd2026c121895d010e00cc803839f03f6) (ReplayFast.packedGroup 6 0x37fa0bec229106208b40f0800d118a37f2049c2350b5d01c61128143012601c47e24155840a05842dc80a1041205f2049c02d019a143434c809302aa377a049c7330066003434c8493012637b211cc8cb1a55050e1128143046a18cc20682390b7637ba11cc02d019a055600687328287089411a81428127116c0494143805a03340a18227046e08ac20681551bf5089e2ce8d9a828700b406686c5028608dc113822b801a1aea113c40d1bee05562f2860882871b043628d98827305c40aa813902861e64111880d04d5089687b89e3062d082e12785fd2281081e0728255015215020fcc4e3235e123445640f5874618a407a84750bfe06c44a884370a7614dc109836d098a12cc2c2875483eb1ecc7ee41f38c5202ca061c02101fa030c25341b18bb206c20f3c01f13cd065e0f385e7040e450c0cb41ef8a3636a2071c45b0ffe204407188508153015405d802108f602a20f3c1f905a507961d081b0811714ec04541db80a61a920ecc31d104d054618e91a513ae1f4a030c31d00c205420eac01f002e361a0e9c2cf07dd074600281c39bea1b046f941bb8d8237aa0dbc62b162906c63148b1483533f543608fd2834f28941f3419f858e0c6c29e919c832f028410381ba832b096c83183f882ff2974530877e8297007c0a54179859a0adc15c835d040a1e848bb81b682e7138c1494157a0da359a0a9c2390b4617140f3414b802e35fa0a3c01f003623d209ad06d1b0101b62fd806c825f00144a94129800a266a084c06f087503c601084ea81df035c771404b8106012a017c1a1005d035e0ab8024819f015c36940cd8096184a05cc5e50825012e02583b28167107c00140938a5e2332025c2350095022e23884bc8097012c11540699dde15d4778404b804a01bc025800500d2000c2f584030c561222034c06f0822045c20183e101ba01a479b8dc91e06116c1d1800f222e200c718406980321b0428083fb2151012e025806f000a10ea025c025000a0e1403485eb009603c4043c629091101a6002800300970934019c45b04a50096012802f1aaa00bc2028025805e00cc0128856808302cc36c4025804a00bc1154025805e009403785f30f7e132c7174025805e01bc0258025008201a44ae808b1dd501a6012804101d601bc2f9841108b6022c042856d0ff2202c2bc404180de033c2014025804a2574078402580d201bc2f9841108b602140b6802503b60b6c0208f37075619b2034c06f0be600942b581da809700bc42b803386f200be019859702e600bc019804b010e03740498187000a143400883d107aa0bac461877505761acc26c8069068a1ea43d6905d212a01ac01c80b90d82035c6d340b99b520f246d04087809600bc04340938be61efc1e84087835e0f42025c03302e600bc4ae804b010e024c2f980b90022065c22640b9803a0e8c3ae89e70aaa153c28d86c11b4602662ba8d9e8127007403584cd07d2168409d4087805e00cc0028038809700cc017846307fd00e66c286c11b0d00be0198597009600cc01780390126021c252895d0be61efc04c80b90022052a05cc0190d82074a04cce631cee265472940938066012c0178039010e257423484a50032026426c84e9096e14940498011019902662f98099002202e4066cfe1025e3f1205cc16d004a076c16d81a708b601c204cc5f311620b6c01281da81271f3c4f3830f2075021e01980870bb6216a043c529005d012e02585970065012e019802f0be61efc0258087025a022e2f987bf000a09d4315808b115e12cc1ac8b770b120a52045c005096e163c1e74087809600bc2f987bf019a04b2025c02f007200cc4ae84690096136427484b3096e0d642928b770b120a547d083d30f61012e025808701b6237c3c980110a6a3e52043c0db11be1e4c00685250a6a443c6ee404b8be609d412183a30c560922017c0390066012c017812b010e024c3df82eb01de098c15d84d90636022c17582bb061a1acc02288510ff2416c106825103e62502049c087006600bc02580390256026405c808b09b212dc292825d02520d3c307870b0dca39fa045c25d08c20064322808b0ff2448441b8093012a19dc24a829d0b060d6c0bf87650f490266002853f00c612dc1e784d90706054c18681d90171021e019802f013206a407784d9010e03e2077c2eb057612dc0a388c2810f00e404587f9106e1fd48578461006600bc0258087013206a41ea801902e60f74008834504a219dc06d879313021c247d740db83ea3e8204cc04b005e0b6409640878062098c31687bf025901a61af873d063d00be0198187009600e4034802f08d2036c1f98087002203ba043c235013100be0348033009600e404380b9005e0c92043c18707e6021c008817908c2006423b84d9096612dc25c87fd07e20424211813507ca12ac7394135895639d2084c3a310c1021e0bc808709b229e404cce5507ca394a043c00503b20c3c04c40698066061c0258039010e11a403480db8172230c26c823501b6004446184d905d61acc15d83d5021200643d490cd20ba153c428900c80d300cc01c804b030e021c034801101de0bac46182bb0d66136404587f5215e042613e912f068903be23b84d9096e14943d8812880d300cc01c804b030e021c234801901de04b411a88c31f2a3e3c26c806881df00cc025818703de)) (q (ReplayFast.packedGroup 6 0x4320a5c3a30ae9050e10f8221047a09a2028c19d0a221454028411189da0b8c088414189d21472079c0311d7a01940af84f70ad103b64a680ed0cdd02ae44b817b10f502768778218812315d42a78f4081130224012407180b602aa029c005044e18140b38279081a0014029809100e2408c3f5902c8123005c0b38279081a00140068e091c220ff4130845f170602dc121407184f21b0c81c81670fd61052029d0111bf6241c80c403b804e3e8a010c02d076600ec010800d00a60504038403b80761b142f5803b0d8640e2019c02d006636f2010c021007610344544071807617c4260405380761b0c2f9803b0d8a3e3201dc03b00a601c4006802d01dd01c601d85f3004210346e640538be600ec2f88f5b004217442e480711ece014c22d8019083901c604e80208077008404e8021081a00b42f885eb00763fa48108f211c0607840068090807700b41d985f100420e9401d814310a900ee2e885eb0be200ec03881490cc101c600f801b0296061472b403b8042103401683a50be200ec0a1847280770084206802d0ba200ec18880cc807700342034021862e17ac1058661004203cc2e785f1007621542e880710406015c2a14071805a01c2105c02d0ba201c4361820b005a0dd2105c0210d86080c2f581490b7d01c6008807080cf0c4c18c80668407008400f85f10cfe17c401086c3003e12ea010c0210be623fc10180210bd617cc2e886c31efe0fc40fd802d1dca004421c4203804217c42f981f58d863d8a0dec6c31e8d065e362817681a31b0c7b640218be63d342e48021001e00446e681bd01dd008601085f31e9a17cc2f88f5b0bd63dc41f88f77032e2ad43f6905d01a206bc71d41978be617c47ad85eb1ee20fc42e7842d0bfe357400c838b16ad00862f98f4d004217cc2f88f5b0bd63dc42e88f6707e211ac029d06d1ab900862f98f670be23d6c7a685eb1ee20fc4000800f0022373407789d1032e092c7b981f5085e02ec02980210502137410841fb803241b46b141f59ece3d6c7b98f4d1ee216cc6ae41f38032005471b41c58852213c21341b18b4e10a20ccc389054e18d2091c5b5090e02ec091842d0c6a088c31f4195888e0cc405d83bc82ef1b0c7c64107871a13cc0e5823b0e95009e0838027002205dc0ca87330b3906560bb8107004e00ec0088733000a14620bbc36b007504e605d80530a6a0c3c09c4027820e00ec0138195081a0dac13c81990be21b1436188a90b3a10544839038804f00ec0838005004e0c5c00282790cc1009e0138005062e00141fe8b830c02232443440278be2083c002839f0382009c3f082af036207140cc8fcd1f823f2454183d702ed07160d88027073e1f8415785f1000a07840cc8fcd1ae60c3c00b91708363009c1cf87e110ba0bd20cac005062d059e0168272820f00ec016836b0199040608580e902ce0c7a01dc033098e00ec019809321ee031c00890eb046e00e2063c0170071026602c8161020e14fc257407b8f420c0408082ee806700ec03d801100660e8400f8099032a031c0d886c5046e1c144f3809103c207ba0d8c0c7046e14620cac5c700650266008801f0b8e43ac11b848b00220e8400f89e70f6607bc3608da30132369a0aac3a1204606c481641258d82381a031d0ef21fe018c29f84b7096a136425c83b0818f004439b407b805a00cc20883a1038207cc037404581ee0584210807b018a082a019c03309f200cc0ef803b018e1e74008848b074641b400f90eb0f6608dc02285751b15031e008801f03f60e8c008801f20da279c87582371b1900ce01d81df0066049434e82db226a0c340638251032a07d40aa86c30d8a10540e2903883eb049434c81f50a320236168808d099907d62ef869d05b644d418680c704a20d74168820300a6134c01080bb214a03dc053831f0b2a0a22092c4e70d32004400f812513ce07d2092c69d05b644d418680c704a20b44008801f005a0494029802120da02ec85283f50ba2029c22a84d30b2a1a0c042887f0ace042a0aac011003e1d64349412589ce1a7416d9135061a031c12890a508aa152c30040f782aa0b0c09287a0806700ec0ef803301ee079e454884881ef00ec0ef803303ce08b4008801f01ee092436281150d4623ec399842d044636841a88da8849300cc11680f70022007c3ae88fb0e661ecc04887f30446364c4d68d96845b004400f88fb0122088c0ee822b802224b41c9828c8123007c04841f59b2a1b146d241e783ce07d4112c591205107d636086c5204d079e00881e68067265487b81f5132a00cc1d18011003e16843ae854f03de1b046d383a3013107d6019860683bf024c079c02d0765031e82c820c812700b41d18071a0da033201dc22500761434038802d019a005c34c8ddf001a11ba038c22500e200ec2868093062e189400b83a1005a033401882370d32031c2ba80f30d8208ac6f640f3805a0fec0fa40c7846e031c1158de4818f005c016866303c2003439580c722e1024e01680cd012605f40798fdb0d823f62079c687057a08dc281822901e608b4006869904b2005c01683251bd2008c23081df0f1e10020bec3a10361024e01680cd0352198c0f0800d10621a646f3403b80e208940498235005a033411b803b0bd21034124403b805a033434382bd081a00ec0be4249802e1384121ce0d0d8a) (q (ReplayFast.packedGroup 6 0xc0417f8303014a013c06683eb01ca0c7c026821d04a201dc04e8911095a064a04ec889110a068c443407787460e741cf83a1062e1e7433f85af002211aa026c5cd047e04ca01bc049009a04341718037056d013600485d3009a0aec15c82e900ee15fc10f407782de0052026c015009205bc00380090ba60c6418980a1018a08cc31a821d023e259200ac3a100920e8c0a18015019a24e404e80d1074217440248085002a03341d18143127202741ce88ff013a0e8c0a1839f00221d4c0fa4015802a01241d18143001201341c0838f00ee0acc05580f10152233c15140ab871e0e0405d80070012066429582a103361bbc08f80a7051a16540d9847f01cd01de03b8015009a0e241c080bb0092001c1ce8009056e02ac09881990a561bbc0fe80c3090223bc0d940ab857a0e3c1c483810176020c1d085d1010a0e8c0a18007073a0e7c2e6800901e224b4061851f04460dbc1558879214a029c08f84550b2a126438b847d081e199c2fc83cd0d9602ac08280d1035a0ed447e4077802a01341c78389070201241d18143073a00241d08f4d1ece03bc008807701e224b405e83eb056e0af4061822304121e9c2178f72818702ec0ed80d90c6901de1d1814307423d9c1ce8f4d071e0e041cf819b0dde07f4146845500ee105a05ec3a302860e847b3839f1eb60e747a6838101e224b41f580a9053e09bc1468f75085a116451040a98176001c004877b10f1013602682b7014b029418082ff01e102961ae815b01420cdc0ed404d8176001c0048335006e112c38c80a0806f0c1c18280f0802b01241d1814305760ae417e801501de027449c80bb009a00dc050833d067e076a01bc3a30286027449c82bb017601341cf8f5b073a3d3415c82fd000e002405288a710f214ac00e8037045502961c480bb0746050c1ce8f4d0576001c00491350546048c0cc80a5014d02761d18143073a3d3400883a11ece0e7c7ad83a302860e8429987b0802b0ae415e82bb0742174402480850746050c1ce839f0012027429880a9114e030c0938f4b002202f449c8015026e10cc1cd9070817b0bf405d804d017a21e2026c00700120132093c3a3028602a445383a10ba20124042809d05760b6c1ce842b127202ec09391350e2d049e00e8007001207e2061c3a3028624ea054c3a10ba20124042809d0746050c49d83a302860e7c05481f4817b0e8c0a1839f0ba609dc79d81391ec902a61d18143073a23fc15d82e905720e8c0a1800900221d4c49c82d1059625f405d812303320a8c31080a5864203c204ec3a10746050c068404d86ca0d9c0534049809a01241d1814307420ac2024c3a3028601341ce89030746050c026839f009207d47ad404980920e8c0a1804d127203340088505061501f60de8f3e809b174c258816e809301242e98007073e00241d085d1017642940538595009a01f409e86db017a125c155817508f901f6026838f000e012400480bb014e060c4c183a302860b7a03bcf4d1eb60fc47b8404d800e012400480bb014e060c02682b913ae02840b1833d03b501360038049001202ec05390a50b2a174c258839f0742174418a813d0db6076c24b824f08fa194c0ba40498ba612c41d1814300120e842e8841900920e3c1c38283050a02a4103807d049e013436d814d048a194c0c080a5024e1a34078807705fe0ada026c4190746050c2e984b1071e0a0c14280a913ae00240b2804c80fb10641d181430ba612c41c78283050a02a405d89d7001201f48ab856f009b04f4061812701e21ad44aa40498832174c25883a30286012414180a1062a058c2ae81da809309442e984b10746050c003839d073e173400483a105420a94062829f0092013403e867522ae18e41f5851f085a127c4b0856f08a60e6432e8153019a027c36482b9061a02740b789391eb6097c7b3416f8746059a04ec3a3073a0e7c1d0809d02cf009c42a409d927203440de8bab041a116c3e5809d1e95054e21683eb04a2174c25883a302860e7c1d083b708aa05bc1b89189050e0b6c186815302ce06f45d580d082cf0e7c57a80270d8a3e720a9c30b15ea009c7cc41438b9a174410a80d6802b005400d8938818f1864175852d05ee0aea035d13103d60b9c0dc4039830a08d401680cd018e059c00283a3028617640a981b7025e0fa402b880302760ae44a582bd22ca086c11181ad0f521eb43d5905d212a208c01c850d00d607a46d58da9128a34e20f4c6c11b46369c32084590e06142a09dc05706260c6418e89970275061606381670746050c2ec8153036e04bc032815f0db206941be831911ae04ee42382330d79031e1d181430bb2054c0db8167032a054c4d582010746050c2ec81b7005a037409d802d046a050c09783a30bb2054c0db816712720fa40c28005018e361c0ea8dab1a5e36440f684590ffe137c4018d38818f00b411a8143025e059c49c83e9000a07a400f80c683d3001401c86c102f6363a0c2c0051af235bc6be8d71003e05ee22c861a828708d40a1893902cf00940a982472261050e00280390a1a00b40a180cc82a7047449c802707fd050e24585631b4104860078966823b00b4012411383d208c430c892080cf054c06681d500ce3fcc2a18011001a3efc2618df480cf019c0ff86f5023904361bf80230219019e0338142821b0b8c09081130fb2) (ReplayFast.packedGroup 6 0x67436c815f088602dc288838f02fe02f42fb83df098a0b1435b40bd8df20f0203ac0650c5a00240e080cf00ea214c3bf40b786260c6405e4089890a0ea202fc5b7087a06c2021c23501cd008e0f3800180be384c02f8e0f00be00146f9805f000237e401680430046004402f80b70c4e022470540b788b2002400f802d0086008c00880010962186c234408981a201b601b803880bf1b04708805f006e34ba02fc009000a37d408180bb1b65000600086d90a7e01b43608e091c22176405d815f06260c640028df5001236cc0818d2f00be03044cb838f108d01b60028df300da383c01680430db2008c29b853f002200242ec8db902be0c641898089071e0ccc4238db10e461c6c02f8d2c8113057c18983190a7e14ec29b8011001202840448db10322110c06480b70072061c3b740b780ca099c2338188811336e400480eb0e360304696406d8002381a011c23501ad0006004802d0086022400080110046001401b80dd1c2237d46978ded08c2098403680b71c1903760448037001200b4021801103c203ec1f48de914260984871876701b903ee11a802281bb002401680430112008c01b80dd04c2001400880bb046a0414200888f08c206941a38db681bb0044409402386ae00dc11c8009005a010c005802303c203747088e051bea05cc6d940dd801200b402181e1011200443628e011bde378c21f806d0d36090a005c057001502260048089003e07440f3408983ce0024016804303c202240e390e3000a03740e140d7837637b2044c009005a010c0f08b6b035643340448e110d8a380400282351be2153c6f44089801200b402181e116d606ac16d82bb056e1ea440f808904c2035c16282390e6a090c34d86030dba22a470140d7801200b40218b6b03c206ac866800501ae1b046f98009005a010c0f08b6b0356433406ec0d70d82153c11a8dea81af08d40028ded0a9e37d2044c1e121e62e3201ec03d06c622e425b4009805a02240cb830b001202060028098806300140404009846a07c4004804c801f1b0406c4009874a00c4042801908b6035c00482e5074a00c4042800f0e2e373c0c585b31ba1002600483a3006202140db85dd0e2e0b9206bc031022e0212068c01912cd002600480c581b21b047c440bf81b208d40df4009817e08d400480c50746034400987e081a300c42d08084817f074c004c02d000a00c400480dd017e036411a8f530062021400885350f62013205fc03101ba08d404280d9011a1c5c0bd86c1074607ea018c90b01b202fc030890b01ae001401680d10012003436c862d0062057c292830d035e036436080fb0099034606b811300ca034436c815f0c1a235c1c6808b02fa13142f18434822702fc06b80d10276057a088c0650c5a15a422185b5098a03941ef81e509660c243aa40bf81a202fc06b408b80ca022c1098464821b00142b4850906f5035e06b890b0615039e032862d112a179407340d19216177c06840e5898a1b5c28984b281af065c254811301ad036606c80e9011a37540728f5701b200147b280e9010a013c01b8939021707b407140e981d204447ab804f021600443ae87ff035e390408f8629009e3e3426f84550e9e3d5c361810d1ef1047e0d78e41006e24e47c5811f128e3e3208fc1af1c8200dc49c87ff02223d5c0168ee700221eea088c17708363de2086c10b00221d3482e875d1f1a153c7c0817d1f1600dc0d78939128e3902085c02d1dcd00ce1e28032802b00544c4406d8bc201b2082c4bf06a503fe00b81f281ef44d434e81b501df035c1d1802b20d20092074c0e91ec903b62f5848881d3001406c40e7a192110429381b081cb08d406cc1771ef103464ee88f314f61a040ca402180424492062c0070e2d030e318802d0e2e240c05fc4d10d8e0b440ae80e881333d94040c6c11ec501f607780051dbd00ae015802480f702140138f9680c31b046e940458e76128405f4007800e01840464007800e030c030804501090186061816100aa0e8434e82d10b7201ea003c2d102161e840628411018605e40b0805500c22c4c04084cf0572001c1868035029a149407b817101323d0a030c05500160b4415c830d082201843d080c50186058402a803500fa05c4292814d08220184168840d000d03162088097008b01840b34007856e1e8415c817900aa03fc0038037028a011407b8451031901860b0831d00c224042c585410abe15840858421059208cc0a8409788220232040c05502c216e41d187e1012e0202061c179039e009204cc4cf097201540028f3b1db63ce400890d1127202640429067210a26ca057c0af0049025e10283ef063a0b0c3788096817b028411980ec8177001c40140ab82be0c4c18c862d00ca15a40188437071a00a422180a1030e145408840a980ca18b40ec894d0cde0e5c1518313100a0a2a052c0130faa24e204ec5d9036d02167b686c11edd01de0038456809f0064026c939006f001c836400b8016001e0168006802b00547ac845f1ec10056230845b1ed500260378ede800f0e8c0a18015006e01340038027074600242e982ef06ba0d94110885480931d4c3f24007809a0054024816f05761acc15b80070012174c18c80a1018a08cc31a8079043a03644b2404d858a0e1c1c7837f002a0e842e88049010a0e8c003839f0012174c15b82b905b6)))) (q (q (ReplayFast.packedGroup 6 0x260401585750216373a015c995004e21ca00dc04100360234013803f00ae00b401580d90062246c01380d900c2007401380d9074604843ae854f0c2e15d414d4031804e00c202bc02d0036009c11a802b03e100fe0468235000200b40158006803700b40008403005a00fc00d8055000208d4046800700820014005805700b7000419440578002122c272812d000214e42ec814b0bd6017415e834100b61b4425c805f03ba015c30e84d50071017e00f88710b820f1c16e8fb080bb288c15b82570889015e0a585d90a720d0402d86d105220f3426286b100ad016e00286f30d9612cc25a853d09fd015e07e819f0bc5015611a804980020f72020c00101b600fc0138084807f00b4015c5f3004a09fc015864711421ef400d805b05ce07dc15382ad00e2029c094813f00f1006e0168235000a00dc0128035007e006c0138939010a1f240468716803700fc01b8469000a009401a823500020e8c0468039000e1a9c0208f390122006a020c6a7000201040718e4280831a9c40880010df601542808fa0807f0004002800b000a00dc012800108d208d4013807b0072023471b800711d6036201ac0ff028e24e200dc001000a021479d8e331e8625e4415400b83ae3e72003c2fb004e1c5a000c3a3001200b40058411006a001c01f801f0082012401c805d046a0234000862b013a0f2c20085431c9d00060058411011a08d40208009007e007c01a8001001a168406f801a8093015c004800b007e012401a40578082002c2088235011a035a020c03f0016002400f805703da010202bc009007e00d4245800b08220e8c0468023013a0494704404981c6011600689fa807f002c0048411000e001411a808d00921b0405d8e5c803700147de85a11fb9001e004801b008a1d7402b803f046a002c0028007006e00e407181591f75001e0058411000d015e01f8235008a00d41d18057013a06a201fc0090036002c01f80450eba0106071806c807f0114004801b0016259c004800b008a10440168005074600fc23484b107c2469431382db1fea21f409a403f808208d40228009003600d40058411000a0e8c02b803f009200dc360861b00723fc422f81b71ff5015e3f18008808b08d401a800d0022035c020c097001500d60168005021200b406681cb063218ac02e827b0e8a0f84279838d020e27744cb8035034e211c2ec804503c500d61d1885d05aa0b0c2c982b70602038403980ad039a04a2009ca8b0dfa2a32005c00b00ca18b4009805102fa057c18c84f1086e022c1c68111098a178c35b4013872a21bc28a810c8017002c004802d038200141d1801300de18ac0594013846a001c05d86c10012002c11a8fc50916403c1d185d9036e405c046888f00260dfc1c788db05b600a643e806c8027002400582351f8a122c80783a30bb206dc80b808d111e0704222899f057a00a4004801f234a004c16d869e8053398c01684690e3601b2009c0090382080418e894b083224f40788223007206b42c687a88017001404d862d00ca15a40af831300160e543638349006a053c41c400b8c5a12c40028361000a00240168235020a01440148039008218b4032800b02fa005c2a180ab1cb1002e032802d21a20332003c037005a033405d8075015200440038d2f014236ca003c037005a033400880bb000a001c234800b1a72397c1938e64801700dc01680cd0016004c02b8039002200243dd874d21ba017c315854301da019a054c0051bda3efc6be81171f8d01d601b8009005a0334254800d007601d46be4049806e00b4066800509523efc7f380491be90286004800500ea37d40a08e1280eb00dc004802d019a002c0098005095200ec7df87c91f8d019e002901101c63fca02fc16d0f76001402f80e301623ff202fcfe70e36406202ac0270f923e8a01dc00d009202a401d90090c0a06bc033403b81520124006800500763f9c0d78e5f017a18b4079403b80aa012402f8e65017600ea02fc0a900b206bc00b800d0196009c725862d00a2017c0be8e7480ab02a4024800d0282406c054800d004e05047dc862d02be1b64258830d0a4a1f3c76c4049806e0284208800d0342005c024846900aa01dc48f80b700ea1f3405ec0271f3901d600687cd0eba090403a40b7801a019e7378feb028240ba024c00d03da1ffc054802700ce3ea402b80490176247c4ee8e6f103a3faa033c00d004e00140338f9d10a22a4c3d840a9806e028601c8d9a80930124044c0130015012602b81ed0fe601241128909123e3faa024c00d03da0224814803701760e9c02440898fe6204448489b3006e366a033c00d00ce002401b81d503da01d43e4803880eb1fcc4088b2d1ff1019e1d1812b00ae00340658009038218c431389dd0ec609441af80370176075415185430516019c33381ef0f1a0bca02fc009116e153a028c009038206543028051098e02dc02880751ffa017c6c34075804600240168109001a0144032862d074201d46c180170a863fbc35486c10cd101d6362805100be00e46bf405f804600240168109001a070400b887d21d60b6c3d682b7057a06b411180a880a322540218009078a019431681c1006e0df40af831900a2017c04481c50b5616b41dc84d7015208cc46d85e312be0282028c3c5006e01d436c853b00ca0144109845c816f18b41c880090382) (ReplayFast.packedGroup 6 0x7c2a6840d0d8a000c011800d0d4e1ffc80c83bf20350056000802080270004007c317000e00b4015808903be003c1ab8002801f003c01b8001001200b4009801508d2006c6cd80bb1cde1bec817401b802600b400a8469002200043ce845b0c3500560008013001225b410083e109620fbc8d28627057a0b6c3d180150b5e000436091a505b60f840048019a00e000436083ad2055005600090091b36408c81690290b1a20244d94013805a1b1436185cb08d20f8480d81152079004600085ae801f00240168013019a0054001801f002200240168013019a005400180650c5a193c00786c50d82000444a80150006004c0048019003605f42d786e906a9006e00086608033000403283a1218639b2007c0010c5a12c41aa800100ca0e848618009005a004c066862d002a000c327800f1cde366c38d8154802b019448f400f8002004c00785ae80270194388400f8d8601943168009005a012c87586ab0742003c04e9038801f002403283a100a2247c34e90c300060b6c43e808f1cf9002e1078050800f000442a4005832e00041854003898e0006003800b000a024c000823500060f7424584e48017001c018400380ae000a003c027000b000c00d8005000617ac0434005800a007405f40058126007487b89390022001400c83e3003a0dda002c005003a3d8c00e800e8007005401282bb056e000c2f7802e800708d4009802901b206fc06c8007010a009415b800b00061b041678f85132a01ba014c05b0027001400180250d66265c15d803d000e002c000802d004e01bc01480370072027c10b826108c2012400880db002603440204029804e000407c4007800200a401380f900520004016800b046a009434e800700de009c25480370072027c0198f9500763772019c00b08c209840018027000200943598997057600f420886c1035e392438d805f0252004a014c025056e002c001800101b2016c36082350d3a0b3c003806f130a3e12012c02d046a00040128027001601bc16d83dd01f200440144025804a00041948003001600b40378025046a00d40238f511f0600cc0238055002a17e401f40338022000c71e80331d3219240264033802214fc25b84d9006e00ca023c235001600b40378025008e00440614047804a0154005804f008d015601280d8808f0094005802d00de08a411a80350cfa1324360800b1eaa3e2403180370f96281401c4035802a04bc0128035009a002c0128235000200b40038035064e021201ac00100160b6c01380db01f201b447080e2806711dc01c400b8016009600a802d004a000c00084ab11e218ba017c0af058202d2005c001000a002c0028032802b005400ec06d0106047200ac02f004e00740028f5d006e009c01c802d000a3d8412e80031ebe1a6c254807d102e08a43f387c50f86005441a882f01d218f4339402f806200760358001008e007402a80350006016411a8f4f1ea2159401b802e80b3009c02a401d846a00d402a802d00de000c7eb8229004e3d4c07b8de9001a23ec02e801d1ca1015602a8035806a01840008059008f00b40234059804e00d402c8f7d00ce00444ca8229010a0c9401b80a480b300d4033802d00de004403489430022136a01ac02d00de00440388059000a0e8c43090c30b8e00d41f1407180ce01c4000802d00de122c035808502363d12038c067005a009c037899501de0212034c2eb130900be017893880cf00b4001806900ce01bc4ae848b000621ca034c06f000600040348fab091603bc7a1406981de009c0378011000602147c18f7b08b200dc034898080cf40c4360903280bf0004754853f1f41017600087bf05d6031c2f98985008d010600180011f6500fe36080031f0a0f54818400380be01ac0018027007e021411a802d00ce0104000800700ba16840018027007e006c0624067806e00fc00d8003004e00b404280d900ba00e4071875f0d823e24087807708d100fe1fb85df00b2111c01f818f02d201fa01fc491000208d4016800700ba00fc3128b7f0bbe001411180670886034c07282bd00e217dc0d680f50f5a00d48754071888e01643128005029600dc0e240678c4a10dc1c88066807f028c01f4069803200e2001c00300d201ac007406980d201ae01b811c80d300047a3800380d217e401681c100ba0004002823500d6000c24583dc80d708d4034805d005a00041d184110036011c24581e11f221f7c0ab4069800201a4272803705b600e40a5805d000204bc03380db01c6438c85c80f880d3018415d814b007a00040e0800500be00dc01c8067013e085c06d80f9056e017400f800104c2118452f84fb105a3ee4366801280cf00143128059088e29ec1fb81c5093a0eea030c00109c9017602e80270061017e000913505a21a74268835d02010176040806b01de020202bc17d003501060028037006900fe0668951008d00ae01b80110199006e016801b046a035401581f1046a00ac000802707b900ae00d80d5000a00ac0188033804e0262018c001000a002a015c0010056036c018801f0056000411a808d0036035400383a3007e00cc0f6882b0a9e01a201fc0310056000411a808d00360354003848b21ee00e406884e5029618da018c02b0002006c06a83288057023400d80d5004e021406a8037004e000411a80070746033401c801908b6)) (q (ReplayFast.packedGroup 3 0x4400085188023000401682a90106005c029875d10220044802822f0292407a008c001002e1d7440887eb05f209e48004003800e00240168003003e00dc0668013073a103402185e5002a008c006801b002211a40228811107a00640008d891b2e05ec6cd40198002007c87587b90ea2448400c846104c21c6c85c8477012a19dc16d84d902d61bac3bc8e6c8033000428740118002002401680cd081a0e742f2801500460034021801f040207241f791a5057a0b6c3d18011003240b480490292046118413090b90b1a1ed43d488091075006600091a505b600243608018803700b4066859d00121034011800d0006) (q (ReplayFast.packedGroup 1 0x3458180090d8a014a006c0070172000a005c00700061034005802d001a11a4100896d02310036003800301722c0c0008009005a10341548023001a) (ReplayFast.packedGroup 0 0x100d60012000c0270002003c00180070016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35682 : (runProg 6 (evenMask 217) (s35682,get4 s35682 0) p35682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h57 h68 h70 h73 h89 h122 h123 h125
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have u4 := (R u68 Z141 68)
  have u6 := (R u70 Z247 70)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s35682 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3654,Z7797,(R u1 Z3 1)⟩,⟨Z1037,Z5388,Z1037,Z1037⟩,⟨(R u68 Z1851 68),Z6234,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2648,Z7274,Z2648,Z2648⟩⟩,⟨⟨(R u70 (R Z299 u66 66) 70),Z4212,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨Z1194,Z5558,Z1194,Z1194⟩,⟨Z2026,Z6414,Z2026,Z2026⟩,⟨Z2823,Z7398,Z2823,Z2823⟩⟩,⟨⟨Z546,Z5001,Z546,Z546⟩,⟨(R u96 Z1445 96),Z5747,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2241 u123 123),Z6640,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3109,(R Z7529 u123 123),Z3109,Z3109⟩⟩,⟨⟨Z761,Z5231,Z761,Z761⟩,⟨(R u96 Z1645 96),Z5858,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2410 48),Z7140,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3424,(R Z7622 u125 125),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3760,(R Z7821 u123 123),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1094 u81 81),Z5423,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1912,Z6276,Z1912,Z1912⟩,⟨Z2680,Z7308,Z2680,Z2680⟩⟩,⟨⟨Z344,Z4720,Z344,Z344⟩,⟨(R u96 Z1232 96),Z5583,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),Z6458,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2852,Z7425,Z2852,Z2852⟩⟩,⟨⟨(R u68 Z599 68),Z5069,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u32 Z1520 32),Z5778,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),(R Z6700 u125 125),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u122 Z3202 122),(R Z7550 u123 123),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨Z883,Z5265,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5938,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2465 48),(R Z7162 u125 125),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3456,(R Z7665 u123 123),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3828,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u70 Z1133 70),Z5477,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u70 Z1957 70),Z6316,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7331 u125 125),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u68 Z385 68),Z4780,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u89 Z1335 89),Z5684,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2162 u58 58),Z6536,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u57 (R u49 Z2904 49) 57),(R Z7467 u125 125),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z652,Z5141,Z652,Z652⟩,⟨(R u96 Z1558 96),Z5809,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2342 u125 125),(R Z7081 u125 125),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7572,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z936,Z5293,Z936,Z936⟩,⟨(R Z1762 u66 66),Z6136,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2483 112),Z7207,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3514,Z7741,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3874,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1167,Z5526,Z1167,Z1167⟩,⟨Z1996,Z6368,Z1996,Z1996⟩,⟨Z2784,Z7370,Z2784,Z2784⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4875,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u89 Z1388 89),Z5721,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2203,Z6588,Z2203,Z2203⟩,⟨Z3006,Z7493,Z3006,Z3006⟩⟩,⟨⟨(R u70 Z702 70),Z5189,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u96 Z1601 96),Z5831,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2376 112),Z7103,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3331,Z7601,Z3331,Z3331⟩⟩,⟨⟨Z993,Z5339,Z993,Z993⟩,⟨Z1812,Z6182,Z1812,Z1812⟩,⟨(R u113 Z2554 113),Z7249,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3616,(R (R Z7768 u123 123) u125 125),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3663,(R Z7802 u125 125),(R u65 Z30 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5394,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u68 Z1857 68),Z6244,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2664,(R Z7282 u125 125),Z2664,Z2664⟩⟩,⟨⟨Z310,Z4452,Z310,Z310⟩,⟨Z1198,Z5563,Z1198,Z1198⟩,⟨(R u48 Z2038 48),Z6422,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2832,Z7404,Z2832,Z2832⟩⟩,⟨⟨Z557,Z5053,Z557,Z557⟩,⟨(R u96 Z1452 96),Z5753,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2259 48),(R Z6652 u125 125),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u57 Z3117 57),Z7535,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z773,Z5236,Z773,Z773⟩,⟨(R u96 Z1649 96),Z5863,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2430 112),Z7145,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3432,(R Z7628 u123 123),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,(R Z7826 u125 125),(R u65 Z125 65)⟩,⟨Z1102,Z5448,Z1102,Z1102⟩,⟨Z1922,(R Z6288 u123 123),Z1922,Z1922⟩,⟨(R u113 Z2719 113),Z7314,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z348,Z4751,Z348,Z348⟩,⟨(R u96 Z1241 96),Z5597,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2083,Z6466,Z2083,Z2083⟩,⟨Z2865,(R Z7432 u123 123),Z2865,Z2865⟩⟩,⟨⟨Z614,Z5083,Z614,Z614⟩,⟨(R u32 Z1530 32),Z5786,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2304,Z7043,Z2304,Z2304⟩,⟨Z3232,(R Z7555 u123 123),Z3232,Z3232⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5272,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1725,Z6106,Z1725,Z1725⟩,⟨(R u48 Z2471 48),(R Z7169 u125 125),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3489,(R Z7672 u125 125),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z3854,(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,⟨Z1139,Z5486,Z1139,Z1139⟩,⟨Z1962,Z6332,Z1962,Z1962⟩,⟨Z2769,(R Z7341 u123 123),Z2769,Z2769⟩⟩,⟨⟨(R u68 Z398 68),Z4796,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R u89 Z1339 89),Z5694,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2167,Z6548,Z2167,Z2167⟩,⟨(R u122 Z2985 122),Z7474,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z664,Z5146,Z664,Z664⟩,⟨(R u32 Z1573 32),Z5813,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2346 u125 125),Z7087,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3317,(R Z7577 u125 125),Z3317,Z3317⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5305,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6144,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2506 113),(R Z7214 u125 125),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3522,Z7748,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3878,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1178,Z5534,Z1178,Z1178⟩,⟨Z2009,Z6380,Z2009,Z2009⟩,⟨Z2795,Z7378,Z2795,Z2795⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4880,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u89 Z1398 89),Z5727,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2209,(R Z6600 u125 125),Z2209,Z2209⟩,⟨(R u57 Z3015 57),Z7502,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z720,Z5205,Z720,Z720⟩,⟨(R u96 Z1605 96),Z5835,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2386 112),Z7111,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3339,Z7607,Z3339,Z3339⟩⟩,⟨⟨Z1016,Z5360,Z1016,Z1016⟩,⟨Z1817,Z6194,Z1817,Z1817⟩,⟨(R u113 Z2558 113),Z7253,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3620,(R Z7780 u123 123),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3670,(R Z7807 u125 125),(R u1 Z45 1)⟩,⟨Z1077,Z5407,Z1077,Z1077⟩,⟨Z1871,Z6258,Z1871,Z1871⟩,⟨Z2672,(R Z7289 u125 125),Z2672,Z2672⟩⟩,⟨⟨(R Z322 u5 5),Z4620,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u32 Z1210 32),Z5573,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2047 48),Z6434,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2836,(R Z7410 u125 125),Z2836,Z2836⟩⟩,⟨⟨(R Z561 u73 73),Z5060,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R Z1487 u25 25),Z5760,(R Z1487 u25 25),(R Z1487 u25 25)⟩,⟨(R u112 Z2273 112),(R Z6670 u125 125),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3129 u53 53),Z7540,(R Z3129 u53 53),(R Z3129 u53 53)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5255,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1653 96),Z5869,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2434 112),(R Z7151 u125 125),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3437,Z7648,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R Z7835 u123 123),(R u65 Z129 65)⟩,⟨Z1122,Z5463,Z1122,Z1122⟩,⟨Z1936,Z6296,Z1936,Z1936⟩,⟨Z2734,(R Z7319 u125 125),Z2734,Z2734⟩⟩,⟨⟨Z352,Z4763,Z352,Z352⟩,⟨(R u96 Z1247 96),Z5648,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2110,Z6476,Z2110,Z2110⟩,⟨Z2872,(R Z7451 u123 123),Z2872,Z2872⟩⟩,⟨⟨Z628,Z5107,Z628,Z628⟩,⟨(R u32 Z1534 32),Z5794,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2313,Z7054,Z2313,Z2313⟩,⟨(R (R Z3259 u123 123) u125 125),(R Z7560 u125 125),(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨Z922,Z5283,Z922,Z922⟩,⟨(R (R Z1737 u33 33) u50 50),Z6114,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2475 112),(R Z7186 u123 123),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3498,(R Z7680 u123 123),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z3861,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨Z1148,Z5501,Z1148,Z1148⟩,⟨(R u70 Z1970 70),(R Z6346 u125 125),(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2775,Z7358,Z2775,Z2775⟩⟩,⟨⟨Z472,Z4822,Z472,Z472⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5701,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨(R u122 Z2172 122),(R Z6566 u125 125),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u122 (R Z2993 u121 121) 122),(R Z7481 u123 123),(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨(R Z669 u73 73),Z5164,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1577 32),Z5823,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2351 48),Z7091,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3321,Z7592,Z3321,Z3321⟩⟩,⟨⟨Z972,Z5309,Z972,Z972⟩,⟨Z1796,Z6156,Z1796,Z1796⟩,⟨(R u113 Z2513 113),Z7222,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3531,Z7755,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3882,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1185,Z5541,Z1185,Z1185⟩,⟨Z2017,(R Z6394 u123 123),Z2017,Z2017⟩,⟨(R (R Z2808 u51 51) u53 53),Z7383,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z519,Z4904,Z519,Z519⟩,⟨(R u32 Z1419 32),Z5733,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2226,Z6612,Z2226,Z2226⟩,⟨(R Z3078 u58 58),Z7507,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z737,Z5218,Z737,Z737⟩,⟨(R u32 Z1629 32),Z5849,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2390 112),Z7129,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3388,Z7612,Z3388,Z3388⟩⟩,⟨⟨Z1022,Z5369,Z1022,Z1022⟩,⟨Z1821,Z6202,Z1821,Z1821⟩,⟨(R u113 Z2613 113),Z7261,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3639,(R Z7785 u123 123),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3708,(R Z7814 u125 125),(R u1 Z101 1)⟩,⟨Z1088,Z5415,Z1088,Z1088⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6268,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2676,Z7298,Z2676,Z2676⟩⟩,⟨⟨Z333,Z4676,Z333,Z333⟩,⟨(R u32 Z1218 32),Z5579,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2061 112),(R Z6446 u125 125),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2840,Z7418,Z2840,Z2840⟩⟩,⟨⟨Z588,Z5065,Z588,Z588⟩,⟨(R u89 Z1503 89),Z5774,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2280 112),(R Z6686 u125 125),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3181 u58 58),(R Z7545 u125 125),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5260,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1657 96),Z5903,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2456 48),(R Z7156 u123 123),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3446,Z7653,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3823,(R (R Z7842 u123 123) u125 125),(R u68 Z174 68)⟩,⟨Z1128,Z5471,Z1128,Z1128⟩,⟨Z1951,Z6304,Z1951,Z1951⟩,⟨Z2754,Z7324,Z2754,Z2754⟩⟩,⟨⟨(R (R Z379 u4 4) u6 6),Z4773,(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5669,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2136,(R Z6488 u123 123),Z2136,Z2136⟩,⟨Z2888,Z7457,Z2888,Z2888⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5122,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1548 96),Z5805,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2328,(R Z7067 u125 125),Z2328,Z2328⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7568,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z931 u81 81),Z5288,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1755,Z6124,Z1755,Z1755⟩,⟨(R u112 Z2479 112),(R Z7200 u123 123),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3505,(R (R Z7687 u123 123) u125 125),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3866,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1160,Z5506,Z1160,Z1160⟩,⟨Z1989,Z6354,Z1989,Z1989⟩,⟨Z2780,Z7364,Z2780,Z2780⟩⟩,⟨⟨Z497,Z4846,Z497,Z497⟩,⟨(R u122 Z1353 122),Z5707,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2189,Z6576,Z2189,Z2189⟩,⟨(R u122 (R Z2997 u121 121) 122),(R (R Z7488 u123 123) u125 125),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z678,Z5183,Z678,Z678⟩,⟨(R u32 Z1581 32),Z5827,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2362 48),Z7098,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3325,Z7597,Z3325,Z3325⟩⟩,⟨⟨(R Z986 u81 81),Z5332,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1800,(R Z6168 u125 125),Z1800,Z1800⟩,⟨(R u122 (R u113 Z2550 113) 122),Z7231,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3589,(R Z7761 u123 123),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z3886,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨Z1189,Z5548,Z1189,Z1189⟩,⟨Z2022,Z6402,Z2022,Z2022⟩,⟨Z2819,(R Z7391 u125 125),Z2819,Z2819⟩⟩,⟨⟨(R Z534 u9 9),Z4926,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1431 32),Z5743,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2237,(R Z6626 u125 125),Z2237,Z2237⟩,⟨Z3098,Z7522,Z3098,Z3098⟩⟩,⟨⟨Z741,Z5225,Z741,Z741⟩,⟨(R u32 Z1638 32),Z5854,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2405 48),Z7133,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3395,(R Z7617 u125 125),Z3395,Z3395⟩⟩,⟨⟨(R u68 Z1029 68),Z5376,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1846,Z6216,Z1846,Z1846⟩,⟨Z2628,(R Z7270 u123 123),Z2628,Z2628⟩,⟨Z3645,(R Z7790 u125 125),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3656,Z7798,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1042,Z5389,Z1042,Z1042⟩,⟨Z1852,Z6236,Z1852,Z1852⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7276 u123 123),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z300,Z4236,Z300,Z300⟩,⟨Z1195,Z5560,Z1195,Z1195⟩,⟨Z2027,Z6416,Z2027,Z2027⟩,⟨Z2827,Z7399,Z2827,Z2827⟩⟩,⟨⟨Z548,Z5007,Z548,Z548⟩,⟨(R u96 Z1446 96),Z5748,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2248 48),(R Z6646 u123 123),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u57 Z3111 57),(R Z7530 u125 125),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z764,Z5232,Z764,Z764⟩,⟨(R u96 Z1646 96),Z5859,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2411 48),Z7141,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3425,Z7623,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3761,(R Z7822 u125 125),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1095,Z5427,Z1095,Z1095⟩,⟨Z1917,Z6278,Z1917,Z1917⟩,⟨(R u113 Z2708 113),Z7310,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z345,Z4724,Z345,Z345⟩,⟨(R u96 Z1235 96),Z5584,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2073 112),Z6460,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2853,Z7427,Z2853,Z2853⟩⟩,⟨⟨(R u68 Z600 68),Z5070,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u32 Z1521 32),Z5783,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2292,(R (R Z6710 u123 123) u125 125),Z2292,Z2292⟩,⟨(R Z3208 u125 125),(R Z7551 u125 125),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z894,Z5266,Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5951 u125 125),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2466 48),(R Z7165 u123 123),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3460,(R Z7666 u125 125),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3829,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1134,Z5478,Z1134,Z1134⟩,⟨Z1958,Z6320,Z1958,Z1958⟩,⟨Z2763,Z7335,Z2763,Z2763⟩⟩,⟨⟨(R u68 Z386 68),Z4781,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u89 Z1336 89),Z5686,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2164,Z6538,Z2164,Z2164⟩,⟨(R u57 (R u49 Z2907 49) 57),Z7470,(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z653,Z5143,Z653,Z653⟩,⟨(R u96 Z1559 96),Z5810,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2343,Z7082,Z2343,Z2343⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7573,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z941,Z5298,Z941,Z941⟩,⟨(R Z1763 u66 66),Z6138,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2484 112),Z7208,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3517,Z7744,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3875,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1173,Z5529,Z1173,Z1173⟩,⟨Z1997,Z6370,Z1997,Z1997⟩,⟨Z2785,(R Z7375 u123 123),Z2785,Z2785⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4877,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u89 Z1389 89),Z5723,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2204,(R Z6594 u123 123),Z2204,Z2204⟩,⟨Z3009,Z7494,Z3009,Z3009⟩⟩,⟨⟨(R u70 Z705 70),Z5192,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u96 Z1602 96),Z5832,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2377 112),(R Z7105 u123 123),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3333,(R Z7603 u123 123),Z3333,Z3333⟩⟩,⟨⟨(R Z1010 u4 4),Z5353,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1813,Z6184,Z1813,Z1813⟩,⟨(R u113 Z2555 113),Z7250,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3617,Z7769,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),Z3665,Z7803,(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5396,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u68 Z1859 68),Z6246,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2666,(R Z7285 u123 123),Z2666,Z2666⟩⟩,⟨⟨Z318,Z4512,Z318,Z318⟩,⟨Z1199,Z5564,Z1199,Z1199⟩,⟨(R u48 Z2039 48),Z6424,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2833,Z7405,Z2833,Z2833⟩⟩,⟨⟨Z558,Z5056,Z558,Z558⟩,⟨(R u96 Z1456 96),Z5757,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2260 48),Z6656,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u57 Z3118 57),(R Z7537 u123 123),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z774,Z5239,Z774,Z774⟩,⟨(R u96 Z1650 96),Z5864,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2431 112),Z7146,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3433,(R Z7629 u125 125),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R Z7828 u123 123),(R u65 Z126 65)⟩,⟨(R Z1116 u6 6),Z5453,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1923,(R Z6290 u125 125),Z1923,Z1923⟩,⟨(R u113 Z2720 113),Z7315,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z349,Z4754,Z349,Z349⟩,⟨(R u96 Z1242 96),Z5603,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u57 Z2086 57),Z6468,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2866,(R Z7433 u125 125),Z2866,Z2866⟩⟩,⟨⟨Z618,Z5091,Z618,Z618⟩,⟨(R u32 Z1531 32),Z5787,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2305,Z7046,Z2305,Z2305⟩,⟨Z3234,(R Z7556 u125 125),Z3234,Z3234⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5274,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6108,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2472 112),(R (R Z7172 u123 123) u125 125),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3491,Z7673,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R Z189 u66 66) 68),Z3858,(R u68 (R Z189 u66 66) 68),(R u68 (R Z189 u66 66) 68)⟩,⟨(R u70 Z1140 70),Z5487,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u70 Z1966 70),Z6336,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2770,(R Z7342 u125 125),Z2770,Z2770⟩⟩,⟨⟨Z459,Z4818,Z459,Z459⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5695,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨(R u122 Z2168 122),Z6552,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u122 Z2988 122),(R Z7477 u123 123),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R Z665 u73 73),Z5147,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1574 32),Z5814,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2347 u125 125),Z7088,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3318,Z7588,Z3318,Z3318⟩⟩,⟨⟨Z967,Z5306,Z967,Z967⟩,⟨(R (R Z1788 u33 33) u51 51),Z6148,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u113 Z2507 113),Z7217,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3524,(R Z7752 u123 123),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3879,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1180,Z5537,Z1180,Z1180⟩,⟨Z2013,Z6384,Z2013,Z2013⟩,⟨Z2796,Z7379,Z2796,Z2796⟩⟩,⟨⟨Z512,Z4882,Z512,Z512⟩,⟨(R u89 Z1400 89),Z5728,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2217,Z6602,Z2217,Z2217⟩,⟨Z3018,Z7504,Z3018,Z3018⟩⟩,⟨⟨Z724,Z5211,Z724,Z724⟩,⟨(R u96 Z1606 96),Z5836,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2387 112),(R Z7116 u123 123),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3341,Z7608,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z1018 68),Z5362,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1818,Z6196,Z1818,Z1818⟩,⟨(R u113 Z2602 113),(R Z7255 u123 123),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3632,(R Z7781 u125 125),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z3672,(R Z7810 u123 123),Z88⟩,⟨Z1082,Z5412,Z1082,Z1082⟩,⟨(R (R Z1892 u33 33) u53 53),Z6260,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2673,(R (R Z7292 u123 123) u125 125),Z2673,Z2673⟩⟩,⟨⟨(R Z323 u5 5),Z4628,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u32 Z1212 32),Z5574,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2048 48),Z6436,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2837,Z7413,Z2837,Z2837⟩⟩,⟨⟨(R Z562 u73 73),Z5062,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u89 Z1497 89),Z5764,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2274 112),(R Z6672 u125 125),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3158,Z7541,Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5257,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1654 96),Z5870,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2435 112),Z7152,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3439,(R Z7650 u123 123),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R Z7836 u125 125),(R u65 Z130 65)⟩,⟨(R u70 Z1124 70),Z5464,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1941,Z6298,Z1941,Z1941⟩,⟨Z2748,Z7320,Z2748,Z2748⟩⟩,⟨⟨Z353,Z4770,Z353,Z353⟩,⟨(R u89 Z1281 89),Z5649,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6478,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2873,(R Z7452 u125 125),Z2873,Z2873⟩⟩,⟨⟨Z634,Z5110,Z634,Z634⟩,⟨(R u32 Z1535 32),Z5795,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2314,Z7059,Z2314,Z2314⟩,⟨(R (R Z3260 u123 123) u125 125),(R Z7562 u123 123),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨Z924,Z5284,Z924,Z924⟩,⟨Z1749,Z6118,Z1749,Z1749⟩,⟨(R u112 Z2476 112),(R Z7187 u125 125),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3500,(R Z7681 u125 125),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3862,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1151,Z5503,Z1151,Z1151⟩,⟨Z1971,(R Z6348 u125 125),Z1971,Z1971⟩,⟨Z2776,(R Z7360 u123 123),Z2776,Z2776⟩⟩,⟨⟨Z473,Z4823,Z473,Z473⟩,⟨(R u122 Z1348 122),Z5702,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u122 Z2178 122),(R Z6568 u125 125),(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R u122 (R Z2994 u121 121) 122),(R Z7482 u125 125),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨(R Z670 u73 73),Z5167,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1578 32),Z5824,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2352 48),(R Z7093 u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3322,Z7593,Z3322,Z3322⟩⟩,⟨⟨(R Z983 u81 81),Z5311,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1797,(R Z6162 u123 123),Z1797,Z1797⟩,⟨(R u113 Z2516 113),(R Z7225 u123 123),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3536,(R Z7757 u123 123),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3883,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1186,Z5543,Z1186,Z1186⟩,⟨Z2018,(R Z6396 u123 123),Z2018,Z2018⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7386 u123 123),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z522,Z4910,Z522,Z522⟩,⟨(R u32 Z1425 32),Z5738,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2228,Z6614,Z2228,Z2228⟩,⟨(R u122 Z3092 122),Z7508,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z738,Z5220,Z738,Z738⟩,⟨(R u32 Z1632 32),Z5850,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2401,Z7130,Z2401,Z2401⟩,⟨Z3392,Z7613,Z3392,Z3392⟩⟩,⟨⟨(R u68 Z1023 68),Z5370,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R Z1843 u4 4),Z6206,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u113 Z2614 113),(R Z7263 u123 123),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3641,(R Z7786 u125 125),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3756,(R (R Z7817 u123 123) u125 125),(R u1 Z102 1)⟩,⟨(R Z1089 u81 81),Z5416,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1899,Z6270,Z1899,Z1899⟩,⟨Z2677,Z7302,Z2677,Z2677⟩⟩,⟨⟨Z336,Z4692,Z336,Z336⟩,⟨(R u32 Z1219 32),Z5580,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),(R Z6448 u125 125),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2841,(R Z7421 u123 123),Z2841,Z2841⟩⟩,⟨⟨(R Z590 u4 4),Z5066,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u89 Z1504 89),Z5775,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2281 112),(R Z6688 u125 125),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3182,Z7546,Z3182,Z3182⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5261,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1658 96),Z5922,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2458 48),(R Z7157 u125 125),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3447,(R Z7658 u123 123),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3824,(R (R Z7848 u123 123) u125 125),(R u68 Z175 68)⟩,⟨(R u70 Z1129 70),Z5472,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1953,Z6310,Z1953,Z1953⟩,⟨(R (R Z2755 u50 50) u53 53),Z7325,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R u70 (R u68 Z380 68) 70),Z4776,(R u70 (R u68 Z380 68) 70),(R u70 (R u68 Z380 68) 70)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5671,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2145,(R Z6490 u125 125),Z2145,Z2145⟩,⟨Z2890,(R Z7459 u123 123),Z2890,Z2890⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5133,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1549 96),Z5806,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2332,Z7068,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7569,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5289,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1759,Z6130,Z1759,Z1759⟩,⟨(R u112 Z2480 112),Z7202,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3506,Z7737,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3868,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1161,Z5507,Z1161,Z1161⟩,⟨Z1990,Z6362,Z1990,Z1990⟩,⟨Z2781,Z7366,Z2781,Z2781⟩⟩,⟨⟨Z498,Z4848,Z498,Z498⟩,⟨Z1360,Z5713,Z1360,Z1360⟩,⟨Z2193,Z6580,Z2193,Z2193⟩,⟨(R u57 Z3000 57),Z7489,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z692 u6 6),Z5184,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u32 Z1582 32),Z5828,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2363 48),Z7099,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3326,Z7598,Z3326,Z3326⟩⟩,⟨⟨(R Z988 u81 81),Z5334,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1801,Z6170,Z1801,Z1801⟩,⟨(R u113 Z2551 113),(R Z7236 u123 123),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3613,(R Z7762 u125 125),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z4024,(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨Z1190,Z5550,Z1190,Z1190⟩,⟨Z2023,Z6404,Z2023,Z2023⟩,⟨Z2820,(R Z7393 u123 123),Z2820,Z2820⟩⟩,⟨⟨(R Z538 u9 9),Z4929,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1432 32),Z5744,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2238 u123 123),(R Z6628 u125 125),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R Z3103 u123 123),Z7523,(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z742,Z5227,Z742,Z742⟩,⟨(R u32 Z1642 32),Z5855,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2407 48),(R Z7135 u123 123),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3397,Z7618,Z3397,Z3397⟩⟩,⟨⟨(R u68 Z1031 68),Z5380,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1847,Z6220,Z1847,Z1847⟩,⟨Z2645,(R Z7271 u125 125),Z2645,Z2645⟩,⟨Z3647,(R Z7792 u123 123),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3658,Z7799,(R u65 Z24 65)⟩,⟨Z1044,Z5391,Z1044,Z1044⟩,⟨(R u68 Z1854 68),Z6238,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7277 u125 125),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z308,Z4296,Z308,Z308⟩,⟨Z1196,Z5561,Z1196,Z1196⟩,⟨Z2028,Z6418,Z2028,Z2028⟩,⟨Z2829,Z7401,Z2829,Z2829⟩⟩,⟨⟨Z555,Z5028,Z555,Z555⟩,⟨(R u96 Z1450 96),Z5749,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2254 48),(R Z6648 u123 123),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u57 Z3112 57),Z7531,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z765,Z5233,Z765,Z765⟩,⟨(R u96 Z1647 96),Z5861,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2428 112),(R Z7143 u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3427,(R Z7625 u123 123),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3762,Z7823,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1096,Z5429,Z1096,Z1096⟩,⟨Z1919,Z6280,Z1919,Z1919⟩,⟨(R u113 Z2713 113),Z7312,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z346,Z4732,Z346,Z346⟩,⟨(R u96 Z1236 96),Z5585,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2074 112),Z6462,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2862,Z7429,Z2862,Z2862⟩⟩,⟨⟨(R u68 Z605 68),Z5071,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u32 Z1522 32),Z5784,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,(R (R Z6712 u123 123) u125 125),Z2295,Z2295⟩,⟨Z3222,Z7552,Z3222,Z3222⟩⟩,⟨⟨(R Z904 u17 17),Z5267,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1712,Z6102,Z1712,Z1712⟩,⟨(R u48 Z2467 48),(R Z7166 u125 125),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3464,Z7669,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3830,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u70 Z1137 70),Z5480,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u70 Z1959 70),Z6324,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2764,Z7336,Z2764,Z2764⟩⟩,⟨⟨(R u70 (R u68 Z391 68) 70),Z4782,(R u70 (R u68 Z391 68) 70),(R u70 (R u68 Z391 68) 70)⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5692,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨(R u122 Z2165 122),Z6540,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z7472 u123 123),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z658,Z5144,Z658,Z658⟩,⟨(R u96 Z1560 96),Z5811,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2344 u125 125),Z7083,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7574,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5303,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1765,Z6140,Z1765,Z1765⟩,⟨(R u112 Z2485 112),Z7211,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3519,(R Z7746 u123 123),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3876,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1175,Z5531,Z1175,Z1175⟩,⟨Z2006,Z6372,Z2006,Z2006⟩,⟨Z2786,(R Z7376 u125 125),Z2786,Z2786⟩⟩,⟨⟨(R Z508 u73 73),Z4878,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1394,Z5724,Z1394,Z1394⟩,⟨Z2205,(R Z6596 u123 123),Z2205,Z2205⟩,⟨(R u57 Z3011 57),(R Z7499 u123 123),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u70 Z706 70),Z5197,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u96 Z1603 96),Z5833,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2378 112),(R Z7106 u125 125),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3335,(R Z7604 u125 125),Z3335,Z3335⟩⟩,⟨⟨(R Z1014 u4 4),Z5357,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1814,Z6186,Z1814,Z1814⟩,⟨(R u122 (R u113 Z2556 113) 122),Z7251,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,⟨Z3618,(R Z7774 u123 123),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3666,Z7804,(R u1 Z43 1)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5404,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u68 Z1860 68),Z6248,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2670,(R Z7286 u125 125),Z2670,Z2670⟩⟩,⟨⟨Z319,Z4536,Z319,Z319⟩,⟨Z1200,Z5565,Z1200,Z1200⟩,⟨(R u48 Z2044 48),Z6428,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2834,Z7407,Z2834,Z2834⟩⟩,⟨⟨(R Z559 u73 73),Z5058,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨Z1466,Z5758,Z1466,Z1466⟩,⟨(R u48 Z2261 48),Z6660,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3121,(R Z7538 u125 125),Z3121,Z3121⟩⟩,⟨⟨Z775,Z5242,Z775,Z775⟩,⟨(R u96 Z1651 96),Z5865,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2432 112),Z7147,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3434,(R (R Z7632 u123 123) u125 125),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R Z7829 u125 125),(R u65 Z127 65)⟩,⟨(R Z1119 u6 6),Z5455,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1924,(R Z6292 u125 125),Z1924,Z1924⟩,⟨(R u113 Z2726 113),Z7316,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z350,Z4757,Z350,Z350⟩,⟨(R u96 Z1244 96),Z5621,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u57 Z2095 57),Z6472,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2867,Z7444,Z2867,Z2867⟩⟩,⟨⟨Z621,Z5097,Z621,Z621⟩,⟨(R u32 Z1532 32),Z5788,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2310,(R Z7051 u123 123),Z2310,Z2310⟩,⟨Z3235,Z7557,Z3235,Z3235⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5280,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1735 u33 33) u50 50),Z6110,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2473 112),Z7174,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3495,(R Z7676 u123 123),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),Z3859,(R u68 (R Z190 u66 66) 68),(R u68 (R Z190 u66 66) 68)⟩,⟨(R u70 Z1141 70),Z5494,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u70 Z1968 70),(R Z6342 u123 123),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2773,Z7354,Z2773,Z2773⟩⟩,⟨⟨Z470,Z4820,Z470,Z470⟩,⟨(R u89 Z1341 89),Z5696,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u122 Z2170 122),Z6556,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u122 Z2991 122),(R Z7478 u125 125),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨(R Z666 u73 73),Z5154,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1575 32),Z5815,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2349 48),Z7089,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3319,Z7590,Z3319,Z3319⟩⟩,⟨⟨Z968,Z5307,Z968,Z968⟩,⟨(R (R Z1789 u33 33) u51 51),Z6152,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u113 Z2509 113),Z7220,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3525,(R Z7753 u125 125),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z3880,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1181,Z5538,Z1181,Z1181⟩,⟨Z2015,Z6386,Z2015,Z2015⟩,⟨Z2797,(R Z7381 u123 123),Z2797,Z2797⟩⟩,⟨⟨Z517,Z4900,Z517,Z517⟩,⟨Z1403,Z5730,Z1403,Z1403⟩,⟨Z2219,Z6604,Z2219,Z2219⟩,⟨(R Z3074 u58 58),Z7505,(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨Z735,Z5213,Z735,Z735⟩,⟨(R u96 Z1607 96),Z5837,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2388 112),(R Z7117 u125 125),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3384,(R Z7610 u123 123),Z3384,Z3384⟩⟩,⟨⟨Z1019,Z5363,Z1019,Z1019⟩,⟨Z1819,Z6198,Z1819,Z1819⟩,⟨(R u113 Z2604 113),(R Z7256 u125 125),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3633,Z7782,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3675,(R Z7811 u125 125),(R u1 Z99 1)⟩,⟨Z1083,Z5413,Z1083,Z1083⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6262,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2674,Z7293,Z2674,Z2674⟩⟩,⟨⟨(R Z326 u5 5),Z4632,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u32 Z1215 32),Z5576,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),(R Z6442 u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2838,Z7415,Z2838,Z2838⟩⟩,⟨⟨(R Z564 u73 73),Z5063,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u89 Z1498 89),Z5765,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2275 112),Z6676,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3179 u58 58),Z7542,(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5258,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1655 96),Z5871,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2436 112),Z7153,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3443,(R Z7651 u125 125),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3820,(R Z7838 u123 123),(R u68 Z172 68)⟩,⟨Z1125,Z5469,Z1125,Z1125⟩,⟨(R Z1948 u6 6),Z6300,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2749,Z7322,Z2749,Z2749⟩⟩,⟨⟨(R Z377 u6 6),Z4771,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5652,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6480,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2879,Z7454,Z2879,Z2879⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5114,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1546 96),Z5798,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2315,Z7061,Z2315,Z2315⟩,⟨(R Z3261 u125 125),(R Z7563 u125 125),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z927,Z5286,Z927,Z927⟩,⟨Z1750,Z6120,Z1750,Z1750⟩,⟨(R u112 Z2477 112),Z7188,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3501,(R Z7683 u123 123),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3863,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1152,Z5504,Z1152,Z1152⟩,⟨Z1977,Z6350,Z1977,Z1977⟩,⟨Z2778,(R Z7361 u125 125),Z2778,Z2778⟩⟩,⟨⟨Z475,Z4825,Z475,Z475⟩,⟨(R u122 Z1349 122),Z5704,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R u122 Z2182 122),Z6570,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z7484 u123 123),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z671,Z5173,Z671,Z671⟩,⟨(R u32 Z1579 32),Z5825,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2360 48),(R Z7094 u125 125),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3323,(R Z7595 u123 123),Z3323,Z3323⟩⟩,⟨⟨(R Z984 u81 81),Z5312,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1798,(R Z6164 u123 123),Z1798,Z1798⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z7226 u125 125),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,⟨Z3566,(R Z7758 u125 125),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3884,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1187,Z5545,Z1187,Z1187⟩,⟨Z2019,(R Z6398 u125 125),Z2019,Z2019⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7387 u125 125),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z531,Z4916,Z531,Z531⟩,⟨(R u32 Z1426 32),Z5741,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2230,Z6616,Z2230,Z2230⟩,⟨(R u122 Z3093 122),(R Z7510 u123 123),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z739,Z5221,Z739,Z739⟩,⟨(R u32 Z1633 32),Z5852,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2403 48),Z7131,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3393,Z7614,Z3393,Z3393⟩⟩,⟨⟨(R u68 Z1025 68),Z5373,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R Z1844 u4 4),Z6208,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u113 Z2617 113),(R Z7264 u125 125),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3642,Z7787,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3758,Z7818,(R u1 Z103 1)⟩,⟨(R Z1091 u81 81),Z5417,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1901,Z6272,Z1901,Z1901⟩,⟨Z2678,(R Z7305 u123 123),Z2678,Z2678⟩⟩,⟨⟨Z342,Z4708,Z342,Z342⟩,⟨(R u32 Z1221 32),Z5581,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),Z6454,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2843,(R Z7422 u125 125),Z2843,Z2843⟩⟩,⟨⟨(R Z591 u4 4),Z5067,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u89 Z1509 89),Z5776,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2285 112),(R Z6696 u123 123),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3184 u58 58),Z7547,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5263,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5930,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2461 48),Z7158,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3451,(R Z7659 u125 125),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3825,(R (R Z7851 u123 123) u125 125),(R u68 Z176 68)⟩,⟨Z1130,Z5473,Z1130,Z1130⟩,⟨(R u70 Z1954 70),Z6312,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7327,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R u70 Z382 70),Z4778,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1307,Z5679,Z1307,Z1307⟩,⟨Z2154,(R Z6492 u125 125),Z2154,Z2154⟩,⟨Z2891,(R Z7460 u125 125),Z2891,Z2891⟩⟩,⟨⟨Z647,Z5137,Z647,Z647⟩,⟨(R u96 Z1556 96),Z5807,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2334,Z7077,Z2334,Z2334⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7570,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5290,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R Z1760 u66 66),Z6132,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2481 112),Z7203,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3509,(R Z7739 u123 123),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3869,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1164,Z5508,Z1164,Z1164⟩,⟨Z1991,Z6364,Z1991,Z1991⟩,⟨Z2782,(R Z7368 u123 123),Z2782,Z2782⟩⟩,⟨⟨Z501,Z4854,Z501,Z501⟩,⟨Z1380,Z5714,Z1380,Z1380⟩,⟨Z2198,Z6584,Z2198,Z2198⟩,⟨(R u57 Z3003 57),Z7491,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z695 u6 6),Z5185,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u96 Z1599 96),Z5829,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2364 48),Z7100,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3327,Z7599,Z3327,Z3327⟩⟩,⟨⟨Z989,Z5336,Z989,Z989⟩,⟨Z1809,Z6174,Z1809,Z1809⟩,⟨(R u113 Z2552 113),(R Z7237 u125 125),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3614,(R Z7764 u123 123),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z4032,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨Z1192,Z5551,Z1192,Z1192⟩,⟨Z2024,Z6410,Z2024,Z2024⟩,⟨Z2821,(R Z7394 u125 125),Z2821,Z2821⟩⟩,⟨⟨Z543,Z4932,Z543,Z543⟩,⟨(R u96 Z1440 96),Z5745,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2239 u123 123),Z6632,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z3106 57),Z7524,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z743,Z5229,Z743,Z743⟩,⟨(R u96 Z1643 96),Z5856,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2408 48),(R Z7136 u125 125),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3399,Z7619,Z3399,Z3399⟩⟩,⟨⟨(R u68 Z1034 68),Z5381,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u68 Z1848 68),(R Z6228 u123 123),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2646,Z7272,Z2646,Z2646⟩,⟨Z3649,(R Z7793 u125 125),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3661,(R Z7801 u123 123),(R u65 Z27 65)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5393,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1856,Z6242,Z1856,Z1856⟩,⟨Z2662,(R Z7281 u123 123),Z2662,Z2662⟩⟩,⟨⟨Z309,Z4352,Z309,Z309⟩,⟨Z1197,Z5562,Z1197,Z1197⟩,⟨Z2029,Z6420,Z2029,Z2029⟩,⟨Z2830,Z7402,Z2830,Z2830⟩⟩,⟨⟨Z556,Z5042,Z556,Z556⟩,⟨(R u96 Z1451 96),Z5751,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2255 48),(R Z6650 u125 125),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3115,Z7532,Z3115,Z3115⟩⟩,⟨⟨Z771,Z5234,Z771,Z771⟩,⟨(R u96 Z1648 96),Z5862,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2429 112),(R Z7144 u125 125),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3430,(R Z7626 u125 125),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3763,(R Z7825 u123 123),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1100,Z5430,Z1100,Z1100⟩,⟨Z1920,(R Z6286 u123 123),Z1920,Z1920⟩,⟨(R u113 Z2714 113),Z7313,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z347,Z4743,Z347,Z347⟩,⟨(R u96 Z1238 96),Z5586,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2076 112),Z6464,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2864,Z7430,Z2864,Z2864⟩⟩,⟨⟨(R u68 Z611 68),Z5072,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u32 Z1523 32),Z5785,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2302,Z7039,Z2302,Z2302⟩,⟨Z3228,Z7553,Z3228,Z3228⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5269,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1723,Z6104,Z1723,Z1723⟩,⟨(R u48 Z2468 48),(R Z7168 u123 123),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3488,(R Z7671 u123 123),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3831,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u70 Z1138 70),Z5484,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u70 Z1960 70),Z6328,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2768,Z7339,Z2768,Z2768⟩⟩,⟨⟨(R u70 (R u68 Z392 68) 70),Z4783,(R u70 (R u68 Z392 68) 70),(R u70 (R u68 Z392 68) 70)⟩,⟨(R u89 Z1338 89),Z5693,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2166,Z6542,Z2166,Z2166⟩,⟨(R u122 Z2984 122),(R Z7473 u125 125),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z660,Z5145,Z660,Z660⟩,⟨(R u96 Z1561 96),Z5812,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2345 u125 125),Z7085,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7576 u123 123),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5304,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1770,Z6142,Z1770,Z1770⟩,⟨(R u112 Z2487 112),(R Z7213 u123 123),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3521,(R Z7747 u125 125),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3877,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1177,Z5533,Z1177,Z1177⟩,⟨Z2007,Z6376,Z2007,Z2007⟩,⟨Z2787,Z7377,Z2787,Z2787⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4879,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u89 Z1397 89),Z5726,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2208,(R Z6598 u125 125),Z2208,Z2208⟩,⟨(R u57 Z3012 57),(R Z7500 u125 125),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u70 Z714 70),Z5203,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u96 Z1604 96),Z5834,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2385 112),Z7108,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3337,Z7605,Z3337,Z3337⟩⟩,⟨⟨(R Z1015 u4 4),Z5359,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1815,Z6188,Z1815,Z1815⟩,⟨(R u122 (R u113 Z2557 113) 122),Z7252,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3619,(R Z7775 u125 125),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3668,(R Z7806 u123 123),(R u1 Z44 1)⟩,⟨Z1070,Z5405,Z1070,Z1070⟩,⟨Z1865,Z6254,Z1865,Z1865⟩,⟨Z2671,(R Z7288 u123 123),Z2671,Z2671⟩⟩,⟨⟨Z320,Z4572,Z320,Z320⟩,⟨(R u32 Z1209 32),Z5572,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2045 48),Z6432,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2835,(R Z7409 u123 123),Z2835,Z2835⟩⟩,⟨⟨(R Z560 u73 73),Z5059,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨Z1486,Z5759,Z1486,Z1486⟩,⟨(R u112 Z2269 112),(R Z6668 u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u57 Z3124 57),Z7539,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z777,Z5252,Z777,Z777⟩,⟨(R u96 Z1652 96),Z5866,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2433 112),(R Z7150 u123 123),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3436,Z7644,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,(R (R Z7832 u123 123) u125 125),(R u65 Z128 65)⟩,⟨(R Z1121 u6 6),Z5459,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1930,Z6294,Z1930,Z1930⟩,⟨(R Z2731 u125 125),(R Z7318 u123 123),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z351,Z4760,Z351,Z351⟩,⟨(R u96 Z1245 96),Z5638,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6474,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2870,Z7449,Z2870,Z2870⟩⟩,⟨⟨Z622,Z5100,Z622,Z622⟩,⟨(R u32 Z1533 32),Z5792,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2312,(R Z7052 u125 125),Z2312,Z2312⟩,⟨(R (R Z3258 u123 123) u125 125),(R Z7559 u123 123),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨Z920,Z5281,Z920,Z920⟩,⟨(R (R Z1736 u33 33) u50 50),Z6112,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2474 112),Z7178,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3496,(R Z7677 u125 125),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3860,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨Z1143,Z5499,Z1143,Z1143⟩,⟨(R u70 Z1969 70),(R Z6344 u123 123),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2774,Z7356,Z2774,Z2774⟩⟩,⟨⟨Z471,Z4821,Z471,Z471⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5697,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨Z2171,(R Z6564 u123 123),Z2171,Z2171⟩,⟨(R u122 Z2992 122),Z7479,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R Z667 u73 73),Z5160,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1576 32),Z5816,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2350 48),Z7090,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3320,Z7591,Z3320,Z3320⟩⟩,⟨⟨Z971,Z5308,Z971,Z971⟩,⟨(R (R Z1791 u33 33) u51 51),Z6154,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u113 Z2511 113),Z7221,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3528,Z7754,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3881,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1184,Z5540,Z1184,Z1184⟩,⟨Z2016,Z6388,Z2016,Z2016⟩,⟨Z2807,(R Z7382 u125 125),Z2807,Z2807⟩⟩,⟨⟨Z518,Z4903,Z518,Z518⟩,⟨(R Z1411 u123 123),Z5731,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2224,Z6608,Z2224,Z2224⟩,⟨(R Z3075 u58 58),Z7506,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z736,Z5217,Z736,Z736⟩,⟨(R u96 Z1608 96),Z5848,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2389 112),Z7128,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3385,(R Z7611 u125 125),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z1021 68),Z5368,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1820,Z6200,Z1820,Z1820⟩,⟨(R u113 Z2605 113),Z7258,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3635,Z7783,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3703,(R Z7813 u123 123),(R u1 Z100 1)⟩,⟨Z1084,Z5414,Z1084,Z1084⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6266,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2675,Z7295,Z2675,Z2675⟩⟩,⟨⟨Z331,Z4660,Z331,Z331⟩,⟨(R u32 Z1216 32),Z5577,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2058 112),(R Z6444 u123 123),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2839,Z7416,Z2839,Z2839⟩⟩,⟨⟨Z565,Z5064,Z565,Z565⟩,⟨Z1500,Z5767,Z1500,Z1500⟩,⟨(R u112 Z2279 112),(R Z6684 u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3180 u58 58),(R Z7544 u123 123),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5259,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1656 96),Z5872,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2437 112),Z7154,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3445,Z7652,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3821,(R Z7839 u125 125),(R u68 Z173 68)⟩,⟨(R u70 Z1127 70),Z5470,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R Z1950 u6 6),Z6302,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2750,Z7323,Z2750,Z2750⟩⟩,⟨⟨(R Z378 u4 4),Z4772,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5668,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z6486 u123 123),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2887,Z7456,Z2887,Z2887⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5116,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1547 96),Z5803,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2326,(R Z7066 u123 123),Z2326,Z2326⟩,⟨Z3264,(R (R Z7566 u123 123) u125 125),Z3264,Z3264⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5287,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1752,Z6122,Z1752,Z1752⟩,⟨(R u112 Z2478 112),Z7192,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3503,(R Z7684 u125 125),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3864,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1154,Z5505,Z1154,Z1154⟩,⟨Z1984,Z6352,Z1984,Z1984⟩,⟨Z2779,Z7363,Z2779,Z2779⟩⟩,⟨⟨(R Z483 u9 9),Z4843,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u122 Z1351 122),Z5706,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2184,Z6572,Z2184,Z2184⟩,⟨(R u122 (R Z2996 u121 121) 122),(R Z7485 u125 125),(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨Z677,Z5178,Z677,Z677⟩,⟨(R u32 Z1580 32),Z5826,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),Z7097,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3324,(R Z7596 u125 125),Z3324,Z3324⟩⟩,⟨⟨(R Z985 u81 81),Z5330,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1799,(R Z6166 u125 125),Z1799,Z1799⟩,⟨(R u113 Z2549 113),Z7228,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3579,Z7759,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3885,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨Z1188,Z5547,Z1188,Z1188⟩,⟨Z2020,(R Z6400 u125 125),Z2020,Z2020⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7390 u123 123),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R Z533 u9 9),Z4923,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1430 32),Z5742,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2236 u123 123),(R Z6624 u123 123),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u122 Z3094 122),(R Z7511 u125 125),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z740,Z5224,Z740,Z740⟩,⟨(R u32 Z1636 32),Z5853,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2404 48),Z7132,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3394,(R Z7616 u123 123),Z3394,Z3394⟩⟩,⟨⟨(R u68 Z1027 68),Z5374,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1845,Z6212,Z1845,Z1845⟩,⟨(R Z2626 u123 123),Z7265,(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3644,(R Z7789 u123 123),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3759,Z7819,(R u1 Z104 1)⟩,⟨(R Z1093 u81 81),Z5420,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1911,Z6274,Z1911,Z1911⟩,⟨Z2679,(R Z7306 u125 125),Z2679,Z2679⟩⟩,⟨⟨Z343,Z4716,Z343,Z343⟩,⟨(R u96 Z1229 96),Z5582,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),Z6456,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2847,Z7424,Z2847,Z2847⟩⟩,⟨⟨(R u68 Z593 68),Z5068,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R Z1516 u125 125),Z5777,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u112 Z2286 112),(R Z6698 u125 125),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u122 Z3201 122),Z7548,(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5264,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5934,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2462 48),(R Z7161 u123 123),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3452,Z7660,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3827,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R u70 Z1131 70),Z5476,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1956,Z6314,Z1956,Z1956⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7330 u123 123),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u70 Z383 70),Z4779,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R (R Z1330 u25 25) u58 58),Z5681,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨(R Z2159 u58 58),Z6534,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z2892,(R Z7466 u123 123),Z2892,Z2892⟩⟩,⟨⟨Z648,Z5139,Z648,Z648⟩,⟨(R u96 Z1557 96),Z5808,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2339,(R Z7080 u123 123),Z2339,Z2339⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7571,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5291,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R Z1761 u66 66),Z6134,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2482 112),Z7206,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3510,(R Z7740 u125 125),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3873,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1165,Z5524,Z1165,Z1165⟩,⟨Z1993,Z6366,Z1993,Z1993⟩,⟨Z2783,(R Z7369 u125 125),Z2783,Z2783⟩⟩,⟨⟨Z504,Z4865,Z504,Z504⟩,⟨(R Z1383 u25 25),Z5720,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2202,Z6586,Z2202,Z2202⟩,⟨Z3005,Z7492,Z3005,Z3005⟩⟩,⟨⟨(R Z697 u6 6),Z5186,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u96 Z1600 96),Z5830,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2375 112),Z7102,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3328,Z7600,Z3328,Z3328⟩⟩,⟨⟨Z991,Z5337,Z991,Z991⟩,⟨Z1810,Z6176,Z1810,Z1810⟩,⟨(R u122 (R u113 Z2553 113) 122),Z7248,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,⟨Z3615,(R Z7765 u125 125),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z4172,(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨Z1193,Z5555,Z1193,Z1193⟩,⟨Z2025,Z6412,Z2025,Z2025⟩,⟨Z2822,(R (R Z7397 u123 123) u125 125),Z2822,Z2822⟩⟩,⟨⟨Z544,Z4971,Z544,Z544⟩,⟨(R u96 Z1444 96),Z5746,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2240 u123 123),Z6636,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3108,Z7527,Z3108,Z3108⟩⟩,⟨⟨Z747,Z5230,Z747,Z747⟩,⟨(R u96 Z1644 96),Z5857,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2409 48),Z7138,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3412,(R Z7621 u123 123),Z3412,Z3412⟩⟩,⟨⟨(R u68 Z1035 68),Z5386,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1850,(R Z6230 u125 125),Z1850,Z1850⟩,⟨Z2647,Z7273,Z2647,Z2647⟩,⟨Z3651,(R (R Z7796 u123 123) u125 125),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35682 ok35682)
