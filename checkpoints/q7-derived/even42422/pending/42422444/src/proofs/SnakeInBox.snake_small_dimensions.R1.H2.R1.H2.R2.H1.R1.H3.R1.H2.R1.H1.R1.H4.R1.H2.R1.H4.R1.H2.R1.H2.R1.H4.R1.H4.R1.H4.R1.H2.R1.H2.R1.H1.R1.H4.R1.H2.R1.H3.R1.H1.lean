import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s34430 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3473693) (lf 1106053) (lf 1106053)) (node (lf 100617059377319) (lf 8043618178033072422952) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502125705) (lf 16375513121) (lf 119310502125705) (lf 119310502125705)) (node (lf 9445732885817342951584) (lf 137449289236506) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1206988891270283277) (lf 3359063) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 855780697969049742) (lf 9150485880549023481910) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 113813078204559) (lf 9224065665972369047560) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389238829) (lf 127556503011396) (lf 8389238829) (lf 8389238829))) (node (node (lf 7674638256168252850312) (lf 981891933633462330) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622839) (lf 9372026969911710318676) (lf 16711622839) (lf 16711622839)) (node (lf 1761367) (lf 891790796242731022) (lf 1761367) (lf 1761367)) (lf 69826975031351)) (node (node (lf 33537051025421) (lf 9371765730346996776988) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515697) (lf 17248141326) (lf 1515697) (lf 1515697)) (node (lf 120410684874907) (lf 945840589646282774) (lf 120410684874907) (lf 120410684874907)) (lf 9445872513900345000124))) (node (node (node (lf 13221798021) (lf 3408169) (lf 13221798021) (lf 13221798021)) (node (lf 57727112224777) (lf 8855419032465845207080) (lf 57727112224777) (lf 57727112224777)) (node (lf 58829979623499) (lf 1157552660871446598) (lf 58829979623499) (lf 58829979623499)) (node (lf 1099005867796758692) (lf 9224480007033692536858) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 112710479093893) (lf 3309923) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174686381) (lf 9372080996614564446262) (lf 16174686381) (lf 16174686381)) (node (lf 7583965257) (lf 134149546344456) (lf 7583965257) (lf 7583965257)) (node (lf 1144046262452797614) (lf 134154512400466) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 116560313417880) (lf 9297870661063897497616) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094074925) (lf 9372081028500401651824) (lf 4094074925) (lf 4094074925)) (node (lf 9076798002144061571270) (lf 9224065669270903930894) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2039929)) (node (node (lf 17044242358287) (lf 9298239962830412316700) (lf 17044242358287) (lf 17044242358287)) (node (lf 178126521434181) (lf 1318934) (lf 178126521434181) (lf 178126521434181)) (node (lf 8389369885) (lf 909818389160312854) (lf 8389369885) (lf 8389369885)) (lf 1056893))) (node (node (node (lf 1188989886728962057) (lf 3522881) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 128105521160357) (lf 8043618180232095678508) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679437) (lf 1157560360539963508) (lf 1679437) (lf 1679437)) (node (lf 1621361844068098088) (lf 7453376408669798318116) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 87420906365063) (lf 3228021) (lf 87420906365063) (lf 87420906365063)) (node (lf 16443187381) (lf 9150503904843137646664) (lf 16443187381) (lf 16443187381)) (node (lf 63227757764691) (lf 7748272099076415275020) (lf 63227757764691) (lf 63227757764691)) (node (lf 7986896979) (lf 9076897070334237114436) (lf 7986896979) (lf 7986896979))) (node (node (lf 10330573028833030774792) (lf 8043483061248158040088) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228341791) (lf 1157540562082611208) (lf 4228341791) (lf 4228341791)) (node (lf 14564384969) (lf 107761669537806) (lf 14564384969) (lf 14564384969)) (lf 2056315)) (node (node (lf 999903581619609742) (lf 9150404802561591132190) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1468220762757857351) (lf 1157536165243994138) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6376054815) (lf 945864778902454294) (lf 6376054815) (lf 6376054815)) (lf 3547567))) (node (node (node (lf 7379454313395251101828) (lf 3457353) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 103915460010125) (lf 9372080991117006307372) (lf 103915460010125) (lf 103915460010125)) (node (lf 936861435992506508) (lf 693629111150755848) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9150634525732254580904) (lf 134151559610406) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 44531361882121) (lf 3187075) (lf 44531361882121) (lf 44531361882121)) (node (lf 16577405111) (lf 9298140910026889052236) (lf 16577405111) (lf 16577405111)) (node (lf 12544308438262711230532) (lf 107761535320076) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 136905641205973)) (node (node (lf 87421711769739) (lf 9298077831044803428376) (lf 87421711769739) (lf 87421711769739)) (node (lf 17114325151) (lf 1157540562351046668) (lf 17114325151) (lf 17114325151)) (node (lf 67626072694811) (lf 9224263827654508593166) (lf 67626072694811) (lf 67626072694811)) (lf 139105067163835)) (node (node (lf 99517413531813) (lf 8043744273325080887326) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453701) (lf 1157532867514368038) (lf 44535120453701) (lf 44535120453701)) (node (lf 729169) (lf 9076536759274302636058) (lf 729169) (lf 729169)) (lf 3408145)))) (node (node (node (node (lf 1597575) (lf 3473695) (lf 1597575) (lf 1597575)) (node (lf 127004935774343) (lf 7600959370658021179432) (lf 127004935774343) (lf 127004935774343)) (node (lf 119310502109321) (lf 16778215457) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925349) (lf 8560181047596826542106) (lf 1925349) (lf 1925349))) (node (node (lf 86321394720907) (lf 3318163) (lf 86321394720907) (lf 86321394720907)) (node (lf 3288703017) (lf 8855364996966898057270) (lf 3288703017) (lf 3288703017)) (node (lf 14966972615) (lf 7453223270889304653832) (lf 14966972615) (lf 14966972615)) (node (lf 1639378441197944876) (lf 111063962566726) (lf 1639378441197944876) (lf 1639378441197944876))) (node (node (lf 679963) (lf 1135039060579942512) (lf 679963) (lf 679963)) (node (lf 12416524441) (lf 9150666042126304673878) (lf 12416524441) (lf 12416524441)) (node (lf 65426781003799) (lf 1098956382188781582) (lf 65426781003799) (lf 65426781003799)) (lf 13798732086116386258998)) (node (node (lf 10478164998020239958042) (lf 8855274910680699322396) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 2105521) (lf 891801246435426318) (lf 2105521) (lf 2105521)) (node (lf 8191345281055680184474) (lf 1125984577425457174) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 69827243728959))) (node (node (node (lf 11208351879) (lf 3359023) (lf 11208351879) (lf 11208351879)) (node (lf 97318121824421) (lf 9298275998224501112872) (lf 97318121824421) (lf 97318121824421)) (node (lf 1486246157188956235) (lf 1157540566511796298) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 15638257831) (lf 107763145932836) (lf 15638257831) (lf 15638257831))) (node (node (lf 7526974222789667537028) (lf 3309929) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550856885) (lf 8855392020763685584954) (lf 12550856885) (lf 12550856885)) (node (lf 14027448521) (lf 9076680864566774104072) (lf 14027448521) (lf 14027448521)) (node (lf 1144042963649282222) (lf 135255500439656) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 3691192343) (lf 7896026197850478526480) (lf 3691192343) (lf 3691192343)) (node (lf 8389107757) (lf 141302814277665) (lf 8389107757) (lf 8389107757)) (node (lf 1108007568621101254) (lf 7748371179367729233934) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 113643749955258445950812216)) (node (node (lf 52228882915343) (lf 7379454321087469649950) (lf 52228882915343) (lf 52228882915343)) (node (lf 112713432342661) (lf 141300800765974) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832853149) (lf 1107976775717404694) (lf 14832853149) (lf 14832853149)) (lf 2105597))) (node (node (node (lf 92919001325703) (lf 3227973) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118009301034123428) (lf 9150503889449974857772) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5167996941) (lf 76974940848136) (lf 5167996941) (lf 5167996941)) (node (lf 128108608430249) (lf 9076689887159191650340) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113811198697611) (lf 3162487) (lf 113811198697611) (lf 113811198697611)) (node (lf 1482917) (lf 9150512912042392404040) (lf 1482917) (lf 1482917)) (node (lf 12470512453668972429395) (lf 84671790792716) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 68727329415221) (lf 9003056051943247773766) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 972878685320454280) (lf 6641539518842936737816) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228243487) (lf 141296639590412) (lf 4228243487) (lf 4228243487)) (node (lf 16711885013) (lf 127552879132686) (lf 16711885013) (lf 16711885013)) (lf 68727732068443)) (node (node (lf 270361) (lf 8043618172535514284062) (lf 270361) (lf 270361)) (node (lf 118211393167559) (lf 1157552657918656538) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967070935) (lf 1044950569250865174) (lf 14967070935) (lf 14967070935)) (lf 3227913))) (node (node (node (lf 9597722763) (lf 3195211) (lf 9597722763) (lf 9597722763)) (node (lf 103365905588364) (lf 9372026949020989390894) (lf 103365905588364) (lf 103365905588364)) (node (lf 1695823) (lf 891787497707847688) (lf 1695823) (lf 1695823)) (node (lf 1007723) (lf 8560172046994641551398) (lf 1007723) (lf 1007723))) (node (node (lf 82209907429036952849055752) (lf 3391869) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16577388711) (lf 9298276018015710412876) (lf 16577388711) (lf 16577388711)) (node (lf 121510330785989) (lf 127552744914956) (lf 121510330785989) (lf 121510330785989)) (lf 139104664461493)) (node (node (lf 120407060603019) (lf 6346391615862070296604) (lf 120407060603019) (lf 120407060603019)) (node (lf 499761) (lf 1157562552583929868) (lf 499761) (lf 499761)) (node (lf 138003542139091) (lf 8560235084195285319694) (lf 138003542139091) (lf 138003542139091)) (lf 1144052860663447770)) (node (node (lf 125906229469349) (lf 9371927861033094037534) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874309) (lf 17248583748) (lf 57729796874309) (lf 57729796874309)) (node (lf 1827025) (lf 7305658335394219212826) (lf 1827025) (lf 1827025)) (lf 3358995)))) (node (node (node (node (lf 1122437) (lf 3260709) (lf 1122437) (lf 1122437)) (node (lf 1035927981128999046) (lf 9298077839840896450600) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8560262142083443769540) (lf 1157536168062566468) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925315) (lf 9002956948562189631514) (lf 1925315) (lf 1925315))) (node (node (lf 112710479093899) (lf 3473761) (lf 112710479093899) (lf 112710479093899)) (node (lf 7583703081) (lf 9150548930943806783542) (lf 7583703081) (lf 7583703081)) (node (lf 8191291231262545068174) (lf 7453232278088559411208) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114734823) (lf 135253218738246) (lf 17114734823) (lf 17114734823))) (node (node (lf 14295441541) (lf 5829873768000938803216) (lf 14295441541) (lf 14295441541)) (node (lf 67624059232283) (lf 9372081014206750490710) (lf 67624059232283) (lf 67624059232283)) (node (lf 103367511432038939215052822) (lf 6125012664882062114830) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 136905775308983)) (node (node (lf 12684861595) (lf 9371864809538799108124) (lf 12684861595) (lf 12684861595)) (node (lf 1630403) (lf 1157552657113350158) (lf 1630403) (lf 1630403)) (node (lf 9224371956382669815962) (lf 909817289648668694) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17114816759))) (node (node (node (lf 1122313) (lf 3424565) (lf 1122313) (lf 1122313)) (node (lf 97318121824393) (lf 8855220876281263800364) (lf 97318121824393) (lf 97318121824393)) (node (lf 129207314784459) (lf 1044950569250865185) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577781959) (lf 127554355527716) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046286980976582788) (lf 3309933) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1523894) (lf 9150566947541339553850) (lf 1523894) (lf 1523894)) (node (lf 16174948557) (lf 9224263824355973709832) (lf 16174948557) (lf 16174948557)) (node (lf 16175145169) (lf 137455463252086) (lf 16175145169) (lf 16175145169))) (node (node (lf 47832447000599) (lf 9150485859658302554128) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107357) (lf 88519813021704) (lf 12685107357) (lf 12685107357)) (node (lf 5973401625) (lf 91268994875406) (lf 5973401625) (lf 5973401625)) (lf 136905775456473)) (node (node (lf 52231030431767) (lf 9150359766565317345310) (lf 52231030431767) (lf 52231030431767)) (node (lf 117111747289221) (lf 134151224066070) (lf 117111747289221) (lf 117111747289221)) (node (lf 16980353229) (lf 14093533206) (lf 16980353229) (lf 16980353229)) (lf 3219847))) (node (node (node (lf 110510650499205) (lf 3162439) (lf 110510650499205) (lf 110510650499205)) (node (lf 8560118009301034107016) (lf 9298113870836938735660) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912724082829) (lf 78074452492296) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108474212521) (lf 9076897052742051069988) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 6420178585566483398790) (lf 3309943) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16443187381) (lf 9298239987019668127816) (lf 16443187381) (lf 16443187381)) (node (lf 119860996235458) (lf 90169349013516) (lf 119860996235458) (lf 119860996235458)) (node (lf 66528305913909) (lf 9076743951245441122378) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 50029859676187) (lf 8043492068447412797464) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325103) (lf 9395511308) (lf 12819325103) (lf 12819325103)) (node (lf 16711884953) (lf 7305793436785970806798) (lf 16711884953) (lf 16711884953)) (lf 69827243696187)) (node (node (lf 1319065) (lf 9371783745845017919518) (lf 1319065) (lf 1319065)) (node (lf 127008023109831) (lf 1157536165915082788) (lf 127008023109831) (lf 127008023109831)) (node (lf 14967038159) (lf 1126034055449444374) (lf 14967038159) (lf 14967038159)) (lf 3195149))) (node (node (node (lf 13624270987) (lf 3359055) (lf 13624270987) (lf 13624270987)) (node (lf 34637770711055) (lf 7527172400960118521908) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322848423588720623630) (lf 6051225685288554807304) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1925323) (lf 8560199068592405823526) (lf 1925323) (lf 1925323))) (node (node (lf 97316511015049) (lf 3359103) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825639449) (lf 9371909873022863589454) (lf 3825639449) (lf 3825639449)) (node (lf 14295916741) (lf 8560181039900245147660) (lf 14295916741) (lf 14295916741)) (lf 1117027413064843444)) (node (node (lf 120409073901723) (lf 8043492070646436053020) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564857) (lf 1157509776159227918) (lf 1564857) (lf 1564857)) (node (lf 138003542139035) (lf 9224416950041839468558) (lf 138003542139035) (lf 138003542139035)) (lf 2072701)) (node (node (lf 1026919682631073957) (lf 8855211866882985787432) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 99135754527527676485861384) (lf 13557309514) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1810641) (lf 9076545766473557393434) (lf 1810641) (lf 1810641)) (lf 3408153)))) (node (node (node (node (lf 11074117765) (lf 3211559) (lf 11074117765) (lf 11074117765)) (node (lf 31338833174565) (lf 9150512894450206359592) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769480) (lf 1157559257807093828) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241445) (lf 9076843004048964386842) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293082253) (lf 3162467) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702673) (lf 9150666024534118629430) (lf 11879702673) (lf 11879702673)) (node (lf 5436465169) (lf 108860778528776) (lf 5436465169) (lf 5436465169)) (node (lf 17114685647) (lf 134153975529546) (lf 17114685647) (lf 17114685647))) (node (node (lf 14295670941) (lf 6346391609265000529936) (lf 14295670941) (lf 14295670941)) (node (lf 12819325083) (lf 9298276025712291807322) (lf 12819325083) (lf 12819325083)) (node (lf 122609976631495) (lf 7453178238191565750286) (lf 122609976631495) (lf 122609976631495)) (lf 1144050661371723958)) (node (node (lf 12684861581) (lf 8855419025868775440412) (lf 12684861581) (lf 12684861581)) (node (lf 46734412161093) (lf 141297579147286) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241869853) (lf 1107975676205760534) (lf 6241869853) (lf 6241869853)) (lf 17114783935))) (node (node (node (lf 40134926082057) (lf 3408193) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402121) (lf 9297969755648862617644) (lf 128104447402121) (lf 128104447402121)) (node (lf 8043708269824413548682) (lf 1157562557281550418) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528037642313) (lf 7305793448880598712356) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43433863553039) (lf 3482023) (lf 43433863553039) (lf 43433863553039)) (node (lf 1387172460931514421) (lf 9372026955618059157562) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 16174948497) (lf 9076897037348888281096) (lf 16174948497) (lf 16174948497)) (node (lf 7986913395) (lf 9076689904751377694788) (lf 7986913395) (lf 7986913395))) (node (node (lf 10256777044239291973655) (lf 9372080975723843518480) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 16980091061) (lf 17248092168) (lf 16980091061) (lf 16980091061)) (node (lf 8120901705) (lf 7748380186566983991310) (lf 8120901705) (lf 8120901705)) (lf 9445854497302812360888)) (node (node (lf 855771900802187406) (lf 6863008537417445982238) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8412670170696942895236) (lf 10805788698) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376087631) (lf 16778215446) (lf 6376087631) (lf 6376087631)) (lf 3416479))) (node (node (node (lf 110512261177481) (lf 3293511) (lf 110512261177481) (lf 110512261177481)) (node (lf 4094009381) (lf 9298239971626505338924) (lf 4094009381) (lf 4094009381)) (node (lf 114912724033677) (lf 8559928836122088685576) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835670185) (lf 108862791794726) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7600842271574581174406) (lf 3449251) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 65424767508519) (lf 9372081006510169096264) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327403610181) (lf 7305658327697637818380) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724918087124272185396) (lf 9076843034835289964626) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 3959676955) (lf 7527046284777389129752) (lf 3959676955) (lf 3959676955)) (node (lf 12819292319) (lf 1157532865769537548) (lf 12819292319) (lf 12819292319)) (node (lf 67626206978075) (lf 7748524301755060109326) (lf 67626206978075) (lf 67626206978075)) (lf 114248065300118170422165562)) (node (node (lf 160531650773029) (lf 9298077834343338311710) (lf 160531650773029) (lf 160531650773029)) (node (lf 8486430125394151096454) (lf 1157562554194542628) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 14966972575) (lf 7305649328194964455450) (lf 14966972575) (lf 14966972575)) (lf 3162383))) (node (node (node (lf 24740957921293) (lf 3293523) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702671) (lf 9372026952319524274228) (lf 11879702671) (lf 11879702671)) (node (lf 114912858267791) (lf 7748326140072920563720) (lf 114912858267791) (lf 114912858267791)) (node (lf 7181279277) (lf 9224480013630762303526) (lf 7181279277) (lf 7181279277))) (node (node (lf 114908697043081) (lf 3539327) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639513) (lf 9372081009808703979598) (lf 8120639513) (lf 8120639513)) (node (lf 16443449557) (lf 738668406630432782) (lf 16443449557) (lf 16443449557)) (lf 69827109511255)) (node (node (lf 981886983952629915) (lf 6715398554930970476572) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548473) (lf 747675612126429198) (lf 1548473) (lf 1548473)) (node (lf 138003676356811) (lf 738675003700232214) (lf 138003676356811) (lf 138003676356811)) (lf 8389615677)) (node (node (lf 1368103) (lf 8855256902879259574312) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 14093918290) (lf 110514274869385) (lf 110514274869385)) (node (lf 2105561) (lf 115459056353306) (lf 2105561) (lf 2105561)) (lf 3522841))))) (node (node (node (node (node (lf 1138821) (lf 3490077) (lf 1138821) (lf 1138821)) (node (lf 96218610196615) (lf 8855274917277769089064) (lf 96218610196615) (lf 96218610196615)) (node (lf 128106595147913) (lf 17248977012) (lf 128106595147913) (lf 128106595147913)) (node (lf 942187) (lf 7748515301152875118618) (lf 942187) (lf 942187))) (node (node (lf 1207006483456327693) (lf 3424599) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 3288719405) (lf 9371846809433940754486) (lf 3288719405) (lf 3288719405)) (node (lf 14966972619) (lf 90169080578056) (lf 14966972619) (lf 14966972619)) (node (lf 1639378441600843852) (lf 134153572876356) (lf 1639378441600843852) (lf 1639378441600843852))) (node (node (lf 7674638256168252833928) (lf 1080980471888609364) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416622761) (lf 9298276022413756923988) (lf 12416622761) (lf 12416622761)) (node (lf 65426915254295) (lf 909805195020648462) (lf 65426915254295) (lf 65426915254295)) (lf 13798732086666477846614)) (node (node (lf 51129237069837) (lf 7600896313666168111132) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515681) (lf 882794047180668942) (lf 1515681) (lf 1515681)) (node (lf 138003407855771) (lf 1044919782924828694) (lf 138003407855771) (lf 138003407855771)) (lf 1153060609606779068))) (node (node (node (lf 9597689991) (lf 3424553) (lf 9597689991) (lf 9597689991)) (node (lf 89462576903014139050622984) (lf 9150566937645734903848) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12175328519692063703115) (lf 1157559257941311558) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1908967) (lf 91270471270436) (lf 1908967) (lf 1908967))) (node (node (lf 112711552835717) (lf 3342691) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879653521) (lf 8043681238323460374586) (lf 11879653521) (lf 11879653521)) (node (lf 5436416017) (lf 135249057988616) (lf 5436416017) (lf 5436416017)) (node (lf 1080992568866095278) (lf 135254024044626) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 116560313385092) (lf 7895963147455695224848) (lf 116560313385092) (lf 116560313385092)) (node (lf 4094074909) (lf 9372081032898448162936) (lf 4094074909) (lf 4094074909)) (node (lf 999917878962176198) (lf 90169483231246) (lf 999917878962176198) (lf 999917878962176198)) (lf 66528440393833)) (node (node (lf 34636696870935) (lf 9372026939125384740892) (lf 34636696870935) (lf 34636696870935)) (node (lf 178126521466949) (lf 1056790) (lf 178126521466949) (lf 178126521466949)) (node (lf 14832853205) (lf 945847186716147734) (lf 14832853205) (lf 14832853205)) (lf 1056889))) (node (node (node (lf 84122371432583) (lf 3547567) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104447385737) (lf 7527172396562072010796) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436448843) (lf 1157562559563251828) (lf 5436448843) (lf 5436448843)) (node (lf 1621357445551554600) (lf 7748524313849688014884) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 96216999387271) (lf 3277173) (lf 96216999387271) (lf 96216999387271)) (node (lf 12685058213) (lf 9298077857433082495048) (lf 12685058213) (lf 12685058213)) (node (lf 5839167571) (lf 738667307118805004) (lf 5839167571) (lf 5839167571)) (node (lf 8255332435) (lf 9224471022924181962820) (lf 8255332435) (lf 8255332435))) (node (node (lf 12416393353) (lf 9297861658262689251352) (lf 12416393353) (lf 12416393353)) (node (lf 8523341883) (lf 1157552656710696968) (lf 8523341883) (lf 8523341883)) (node (lf 16711885015) (lf 108861181181966) (lf 16711885015) (lf 16711885015)) (lf 69827377979507)) (node (node (lf 1318945) (lf 9371765731446508404766) (lf 1318945) (lf 1318945)) (node (lf 179225630408775) (lf 945840589646340122) (lf 179225630408775) (lf 179225630408775)) (node (lf 8523604047) (lf 1098987168514752534) (lf 8523604047) (lf 8523604047)) (lf 3383707))) (node (node (node (lf 7379454317793297612932) (lf 3490121) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 846773498580074636) (lf 8043618181331607306286) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990906280989769868) (lf 738665108095549448) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9150666052579047833768) (lf 135251071254566) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 44533509398537) (lf 3219847) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802102669479) (lf 9150666036628746534988) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530437) (lf 108861046964236) (lf 119311307530437) (lf 119311307530437)) (lf 136905641205941)) (node (node (lf 102815008792731) (lf 9371864807339775852568) (lf 102815008792731) (lf 102815008792731)) (node (lf 516157) (lf 1157552656979132428) (lf 516157) (lf 516157)) (node (lf 67626072629275) (lf 7748542316153569624078) (lf 67626072629275) (lf 67626072629275)) (lf 139105067032763)) (node (node (lf 95119098552453) (lf 8855419026968287068190) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259987013) (lf 1157559255793827878) (lf 57729259987013) (lf 57729259987013)) (node (lf 106390194915959185433296928) (lf 9224110711864247484442) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3440913)))) (node (node (node (node (lf 1597579) (lf 3178789) (lf 1597579) (lf 1597579)) (node (lf 100617059360903) (lf 7896107275837910876200) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595131529) (lf 16778535034) (lf 128106595131529) (lf 128106595131529)) (node (lf 1876163) (lf 9076689881661633511450) (lf 1876163) (lf 1876163))) (node (node (lf 95117487743115) (lf 3375457) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288702993) (lf 9150512902146787754038) (lf 3288702993) (lf 3288702993)) (node (lf 122609439662223) (lf 91268592222216) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114734827) (lf 115462009143366) (lf 17114734827) (lf 17114734827))) (node (node (lf 150638596145174) (lf 1144046259834699888) (lf 150638596145174) (lf 150638596145174)) (node (lf 16711622825) (lf 9298239994716249522262) (lf 16711622825) (lf 16711622825)) (node (lf 65427317907479) (lf 1107963581577740302) (lf 65427317907479) (lf 65427317907479)) (lf 140204444672215)) (node (node (lf 85837127663781805736280076) (lf 9150422815860589019164) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105505) (lf 891790800202547214) (lf 2105505) (lf 2105505)) (node (lf 9224371956933029675162) (lf 11006148630) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 115457138711704186634616894))) (node (node (node (lf 13355835527) (lf 3457327) (lf 13355835527) (lf 13355835527)) (node (lf 101716168335525) (lf 9372062974519473537064) (lf 101716168335525) (lf 101716168335525)) (node (lf 1486246157188972619) (lf 1157552661139882058) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 2023655) (lf 108862657576996) (lf 2023655) (lf 2023655))) (node (node (lf 7527046280383705464964) (lf 3342697) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12483739828) (lf 8043744288718243676218) (lf 12483739828) (lf 12483739828)) (node (lf 16174948559) (lf 7748524298456525225992) (lf 16174948559) (lf 16174948559)) (node (lf 1974385) (lf 137454523727976) (lf 1974385) (lf 1974385))) (node (node (lf 5838675991) (lf 9150404794865009737744) (lf 5838675991) (lf 5838675991)) (node (lf 8389107741) (lf 137449759055994) (lf 8389107741) (lf 8389107741)) (node (lf 1108007568553951430) (lf 9002749776382260445198) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 113643749955258445145505848)) (node (node (lf 52231030431771) (lf 7895963155152276619294) (lf 52231030431771) (lf 52231030431771)) (node (lf 125908377215173) (lf 141301337702422) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832804045) (lf 13153894422) (lf 14832804045) (lf 14832804045)) (lf 2105593))) (node (node (node (lf 110511187370119) (lf 3260741) (lf 110511187370119) (lf 110511187370119)) (node (lf 8560081976655523119240) (lf 9298077842039919706156) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6241755205) (lf 639585915353808904) (lf 6241755205) (lf 6241755205)) (node (lf 132506789388489) (lf 9224263839749136498724) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 96217938911367) (lf 3211639) (lf 96217938911367) (lf 96217938911367)) (node (lf 16443154597) (lf 8855401035659521736776) (lf 16443154597) (lf 16443154597)) (node (lf 120410953392339) (lf 7748326142271943819276) (lf 120410953392339) (lf 120410953392339)) (node (lf 64329148440629) (lf 9224416980828165046342) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1269787) (lf 6862900447727854010392) (lf 1269787) (lf 1269787)) (node (lf 8523341871) (lf 725164211797442572) (lf 8523341871) (lf 8523341871)) (node (lf 14564368537) (lf 134149948997646) (lf 14564368537) (lf 14564368537)) (lf 68727732068411)) (node (node (lf 270353) (lf 8855274911780210950174) (lf 270353) (lf 270353)) (node (lf 113812943986823) (lf 1157559254988521498) (lf 113812943986823) (lf 113812943986823)) (node (lf 14967070927) (lf 1099005860212703254) (lf 14967070927) (lf 14967070927)) (lf 3293449))) (node (node (node (lf 10403029131) (lf 3244363) (lf 10403029131) (lf 10403029131)) (node (lf 103365704188044) (lf 9372080992216517935150) (lf 103365704188044) (lf 103365704188044)) (node (lf 44535523139655) (lf 945830694041600008) (lf 44535523139655) (lf 44535523139655)) (node (lf 876619) (lf 9002893904764476096550) (lf 876619) (lf 876619))) (node (node (lf 79724190736521) (lf 3416479) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974287311014) (lf 9372062994310682837068) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134705007206611) (lf 134149814779916) (lf 134705007206611) (lf 134705007206611)) (lf 1135043461982748884)) (node (node (lf 120409073885339) (lf 6641539521041959993372) (lf 120409073885339) (lf 120409073885339)) (node (lf 466993) (lf 88520215674894) (lf 466993) (lf 466993)) (node (lf 121510733439131) (lf 9002956941965119864846) (lf 121510733439131) (lf 121510733439131)) (lf 1144052860663447738)) (node (node (lf 99517413499013) (lf 9298239963929923944478) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259970569) (lf 13288128545) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105567) (lf 7748380193164053757978) (lf 2105567) (lf 2105567)) (lf 3162391)))) (node (node (node (node (lf 11074084997) (lf 3309861) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981531652230) (lf 9371864816135868874792) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7969930299079227113608) (lf 945863684692525124) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128658297356482) (lf 9076743924857162055706) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 112711552835723) (lf 3490145) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703057) (lf 9298122883533751631926) (lf 7583703057) (lf 7583703057)) (node (lf 5436465229) (lf 7748380183268449107976) (lf 5436465229) (lf 5436465229)) (node (lf 17114734799) (lf 137452242026566) (lf 17114734799) (lf 17114734799))) (node (node (lf 14295670937) (lf 6862891436130552741904) (lf 14295670937) (lf 14295670937)) (node (lf 67624193450011) (lf 9150666044325327929434) (lf 67624193450011) (lf 67624193450011)) (node (lf 119311441748167) (lf 84671925010446) (lf 119311441748167) (lf 119311441748167)) (lf 140204310192311)) (node (node (lf 14832345243) (lf 8043708243428550230044) (lf 14832345243) (lf 14832345243)) (node (lf 1663171) (lf 1157559254183215118) (lf 1663171) (lf 1663171)) (node (lf 1810525) (lf 945846087204503574) (lf 1810525) (lf 1810525)) (lf 17114816735))) (node (node (node (lf 22541666230281) (lf 3359031) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104984289447) (lf 9297942734051098345516) (lf 128104984289447) (lf 128104984289447)) (node (lf 120410282221707) (lf 1044950570928767058) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577781927) (lf 134151425392676) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3285391) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 9298140900131284402234) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 8560235080896750436360) (lf 14027432081) (lf 14027432081)) (node (lf 16175145137) (lf 7748524331441874059332) (lf 16175145137) (lf 16175145137))) (node (node (lf 3691241495) (lf 9371864802941729341456) (lf 3691241495) (lf 3691241495)) (node (lf 16980091067) (lf 141296371154952) (lf 16980091067) (lf 16980091067)) (node (lf 5973385289) (lf 7231871352502177021966) (lf 5973385289) (lf 5973385289)) (lf 136905775456441)) (node (node (lf 86441664369572614550798350) (lf 9297933719155262193694) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8412670172896167502018) (lf 141303619682326) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832738461) (lf 15570108438) (lf 14832738461) (lf 14832738461)) (lf 3252619))) (node (node (node (lf 110512261111941) (lf 3211591) (lf 110512261111941) (lf 110512261111941)) (node (lf 1417261) (lf 9150566939844758159404) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 7305550239107557474312) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905372803273) (lf 9224471005331995918372) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7600770206283894702214) (lf 3375481) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12685058213) (lf 9372026963314640552008) (lf 12685058213) (lf 12685058213)) (node (lf 119861130453186) (lf 7305649320498383061004) (lf 119861130453186) (lf 119861130453186)) (node (lf 68727329169461) (lf 9076897073632771997770) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3959660571) (lf 9150296712871999160344) (lf 3959660571) (lf 3959660571)) (node (lf 12819325087) (lf 10805673996) (lf 12819325087) (lf 12819325087)) (node (lf 9150562459341049888920) (lf 7748515294555805351950) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 69827243499579)) (node (node (lf 1319057) (lf 9150485867354883948574) (lf 1319057) (lf 1319057)) (node (lf 118211393151111) (lf 1157552658589745188) (lf 118211393151111) (lf 118211393151111)) (node (lf 17114587351) (lf 1126035154961088534) (lf 17114587351) (lf 17114587351)) (lf 3244301))) (node (node (node (lf 13624369291) (lf 3162451) (lf 13624369291) (lf 13624369291)) (node (lf 1360121175547961358) (lf 8855355988668131672116) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 114912858300615) (lf 84671522357256) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846250187) (lf 9076707902657212792870) (lf 16846250187) (lf 16846250187))) (node (node (lf 114908697059465) (lf 3383707) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639541) (lf 9150666037728258162766) (lf 8120639541) (lf 8120639541)) (node (lf 16443416787) (lf 8560235083095773691916) (lf 16443416787) (lf 16443416787)) (lf 1135041811574325428)) (node (node (lf 120409073868939) (lf 9150296715071022415900) (lf 120409073868939) (lf 120409073868939)) (node (lf 1564849) (lf 738678859104550926) (lf 1564849) (lf 1564849)) (node (lf 122610245066955) (lf 9076897040647423164430) (lf 122610245066955) (lf 122610245066955)) (lf 8389615733)) (node (node (lf 1026915284316102788) (lf 7379517376979811090472) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 114912455614661) (lf 17248632906) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105565) (lf 107762474844186) (lf 2105565) (lf 2105565)) (lf 3424537)))) (node (node (node (node (lf 13221601413) (lf 3260711) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 8043744278822639026216) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 1157560357318737988) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547845) (lf 9224416956638909235226) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479126669) (lf 3195235) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686383) (lf 9298239977124063477814) (lf 16174686383) (lf 16174686383)) (node (lf 5436448841) (lf 111059801817096) (lf 5436448841) (lf 5436448841)) (node (lf 15772278959) (lf 135253487173706) (lf 15772278959) (lf 15772278959))) (node (node (lf 14295670917) (lf 6862900443329807499280) (lf 14295670917) (lf 14295670917)) (node (lf 16845889723) (lf 9372081016405773746266) (lf 16845889723) (lf 16845889723)) (node (lf 135804653068499) (lf 7748326143371455447054) (lf 135804653068499) (lf 135804653068499)) (lf 1144050661371592886)) (node (node (lf 14832345229) (lf 9150566931048665137180) (lf 14832345229) (lf 14832345229)) (node (lf 1459212463857270853) (lf 90170758299670) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8389369941) (lf 11140382742) (lf 8389369941) (lf 8389369941)) (lf 9445881521099733975230))) (node (node (node (lf 1188972293469110281) (lf 3440961) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 97318121808009) (lf 7896026213243641315372) (lf 97318121808009) (lf 97318121808009)) (node (lf 8634004080183119200394) (lf 1157559260223012968) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642281) (lf 7748515306650433257508) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 43433863667727) (lf 3506545) (lf 43433863667727) (lf 43433863667727)) (node (lf 11363716799950966136868) (lf 9298276008120105762874) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8855378520966094717072) (lf 639588114377064460) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8255348851) (lf 8560235113882099269700) (lf 8255348851) (lf 8255348851))) (node (node (lf 1253401) (lf 5829873772398985314328) (lf 1253401) (lf 1253401)) (node (lf 12684992669) (lf 1157532865501102088) (lf 12684992669) (lf 12684992669)) (node (lf 5973286937) (lf 9002758783581515202574) (lf 5973286937) (lf 5973286937)) (lf 9445854497302812229816)) (node (node (lf 999887088878043278) (lf 7527091324072197799966) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 8412670172895966150788) (lf 17248239642) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8523604059) (lf 945863679390810134) (lf 8523604059) (lf 8523604059)) (lf 3449251))) (node (node (node (lf 110512261243017) (lf 3342663) (lf 110512261243017) (lf 110512261243017)) (node (lf 3020201997) (lf 9372026947921477763116) (lf 3020201997) (lf 3020201997)) (node (lf 121509793800333) (lf 9002650693891923230728) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150666052579048063176) (lf 111061815083046) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7600842271574514024582) (lf 3473785) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 65424633159703) (lf 8855401037858544992332) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327672045637) (lf 7748380185467472363532) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936101522781667380) (lf 9224416987425234813010) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 6107160603) (lf 7527091320773662916632) (lf 6107160603) (lf 6107160603)) (node (lf 17114325175) (lf 1157533965281181708) (lf 17114325175) (lf 17114325175)) (node (lf 52232909840411) (lf 8560181040999756775438) (lf 52232909840411) (lf 52232909840411)) (lf 114248139087094465260372026)) (node (node (lf 160532187643941) (lf 9371864810638310735902) (lf 160532187643941) (lf 160532187643941)) (node (lf 8486466154191170060422) (lf 11140382753) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17114587295) (lf 7748371185964799000602) (lf 17114587295) (lf 17114587295)) (lf 3211535))) (node (node (node (lf 42333143965709) (lf 3391829) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819226791) (lf 9372080995515052818484) (lf 12819226791) (lf 12819226791)) (node (lf 14027448463) (lf 8559982879317617229832) (lf 14027448463) (lf 14027448463)) (node (lf 8389533773) (lf 108864805060676) (lf 8389533773) (lf 8389533773))) (node (node (lf 114910844559501) (lf 954870333050617872) (lf 114910844559501) (lf 114910844559501)) (node (lf 12416639157) (lf 9298122900026426048596) (lf 12416639157) (lf 12416639157)) (node (lf 14832804037) (lf 747675606019391502) (lf 14832804037) (lf 14832804037)) (lf 69827109511223)) (node (node (lf 981886983818403978) (lf 6862972507520915324956) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1548465) (lf 9529729038) (lf 1548465) (lf 1548465)) (node (lf 122610245001371) (lf 10334978070) (lf 122610245001371) (lf 122610245001371)) (lf 114852675792889672658288700)) (node (node (lf 161631296618535) (lf 9150404808059149271080) (lf 161631296618535) (lf 161631296618535)) (node (lf 128107132035271) (lf 17248698450) (lf 128107132035271) (lf 128107132035271)) (node (lf 1777825) (lf 127553684439066) (lf 1777825) (lf 1777825)) (lf 3375389))))) (node (node (node (node (node (lf 1597573) (lf 3522845) (lf 1597573) (lf 1597573)) (node (lf 100616656707719) (lf 9150422822457658785832) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107132035269) (lf 16509747233) (lf 128107132035269) (lf 128107132035269)) (node (lf 23757471850) (lf 9076680874462378754074) (lf 23757471850) (lf 23757471850))) (node (node (lf 1207006484530069517) (lf 3539287) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 3288719377) (lf 9371864823832450269238) (lf 3288719377) (lf 3288719377)) (node (lf 122609439694991) (lf 7231862342004387381256) (lf 122609439694991) (lf 122609439694991)) (node (lf 1639378441600843820) (lf 135253084520516) (lf 1639378441600843820) (lf 1639378441600843820))) (node (node (lf 221207) (lf 981902379597906006) (lf 221207) (lf 221207)) (node (lf 12416622745) (lf 9372081013107238862932) (lf 12416622745) (lf 12416622745)) (node (lf 65426781003847) (lf 945833992576483342) (lf 65426781003847) (lf 65426781003847)) (lf 13798732086666477846582)) (node (node (lf 10478020867438799962124) (lf 7896044218846057807900) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 2105529) (lf 1157532865903755278) (lf 2105529) (lf 2105529)) (node (lf 138003407790235) (lf 1098962979258581014) (lf 138003407790235) (lf 138003407790235)) (lf 1153060609204125884))) (node (node (node (lf 11208302727) (lf 3457321) (lf 11208302727) (lf 11208302727)) (node (lf 89464347826477860678582280) (lf 9298239969427482083368) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1486237360290627659) (lf 1157560357452955718) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16577798375) (lf 7231871364596804927524) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552966797) (lf 3178857) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686377) (lf 8043708259921224646714) (lf 16174686377) (lf 16174686377)) (node (lf 7583965201) (lf 137448081276936) (lf 7583965201) (lf 7583965201)) (node (lf 1144046262452601006) (lf 137453047332946) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 116560313417860) (lf 7527046280379342618640) (lf 116560313417860) (lf 116560313417860)) (node (lf 8389107765) (lf 141300398063649) (lf 8389107765) (lf 8389107765)) (node (lf 1108007568621101266) (lf 7305649321597894688782) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 66528440393817)) (node (node (lf 52228882915351) (lf 9372080982320913285148) (lf 52228882915351) (lf 52228882915351)) (node (lf 117111747322053) (lf 2105366) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853197) (lf 1044926379994693654) (lf 14832853197) (lf 14832853197)) (lf 1056881))) (node (node (node (lf 92918464454791) (lf 3178821) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104984289417) (lf 8043699245025388494892) (lf 128104984289417) (lf 128104984289417)) (node (lf 5167996997) (lf 1157562559697469558) (lf 5167996997) (lf 5167996997)) (node (lf 1621361843598065704) (lf 8560181053094384680996) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 113809185431687) (lf 3309941) (lf 113809185431687) (lf 113809185431687)) (node (lf 1548469) (lf 9371864833728054919240) (lf 1548469) (lf 1548469)) (node (lf 6107603027) (lf 9395421196) (lf 6107603027) (lf 6107603027)) (node (lf 2007157) (lf 9224480030123436720196) (lf 2007157) (lf 2007157))) (node (node (lf 14563877001) (lf 9371648634557661675544) (lf 14563877001) (lf 14563877001)) (node (lf 4228309039) (lf 1157559253780561928) (lf 4228309039) (lf 4228309039)) (node (lf 14564384921) (lf 111060204470286) (lf 14564384921) (lf 14564384921)) (lf 69827377979483)) (node (node (lf 270367) (lf 7600896314765679738910) (lf 270367) (lf 270367)) (node (lf 179226167279687) (lf 945840592800858138) (lf 179226167279687) (lf 179226167279687)) (node (lf 6375989279) (lf 1107994367903711254) (lf 6375989279) (lf 6375989279)) (lf 3178761))) (node (node (node (lf 7379454317793767399558) (lf 3539273) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103365905588388) (lf 9298077843139431333934) (lf 103365905588388) (lf 103365905588388)) (node (lf 990904631520952460) (lf 747672307484508168) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9150666052578913616040) (lf 137450094542886) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 82209907429036952849072140) (lf 3244411) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819292327) (lf 9298239989218691383372) (lf 12819292327) (lf 12819292327)) (node (lf 134704738771155) (lf 111060070252556) (lf 134704738771155) (lf 134704738771155)) (lf 136905641074869)) (node (node (lf 120407194837147) (lf 9372026936926361485336) (lf 120407194837147) (lf 120407194837147)) (node (lf 516153) (lf 1157559254048997388) (lf 516153) (lf 516153)) (node (lf 104575551798932480008470554) (lf 9002920913168100835342) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 140204578660539)) (node (node (lf 125905692598437) (lf 9150566932148176764958) (lf 125905692598437) (lf 125905692598437)) (node (lf 40136939708425) (lf 13153894433) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827037) (lf 91269800181786) (lf 1827037) (lf 1827037)) (lf 3457297)))) (node (node (node (node (lf 106661890015364) (lf 3195173) (lf 106661890015364) (lf 106661890015364)) (node (lf 1035927981531660455) (lf 8043681228427855724584) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 128107132035209) (lf 17249026170) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925351) (lf 9224263834251578359834) (lf 1925351) (lf 1925351))) (node (node (lf 112709673787531) (lf 3408225) (lf 112709673787531) (lf 112709673787531)) (node (lf 7583703085) (lf 9371900852629469298742) (lf 7583703085) (lf 7583703085)) (node (lf 13893165199) (lf 7231871349203642138632) (lf 13893165199) (lf 13893165199)) (node (lf 16175161551) (lf 127556637229126) (lf 16175161551) (lf 16175161551))) (node (node (lf 12147990681) (lf 1144052856904466556) (lf 12147990681) (lf 12147990681)) (node (lf 16711622809) (lf 9372026971011221946454) (lf 16711622809) (lf 16711622809)) (node (lf 65426780905495) (lf 1125977980355657742) (lf 65426780905495) (lf 65426780905495)) (lf 140204444672183)) (node (node (lf 10478164998020239958028) (lf 9297996768450533867548) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 9445588753034933305504) (lf 1157536164438687758) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9224371956933029609626) (lf 882795691481792534) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 14093889002893577273406))) (node (node (node (lf 13356032135) (lf 3506479) (lf 13356032135) (lf 13356032135)) (node (lf 92919941079177) (lf 9372080988917983051816) (lf 92919941079177) (lf 92919941079177)) (node (lf 120410416455883) (lf 1157559258209747018) (lf 120410416455883) (lf 120410416455883)) (node (lf 1892551) (lf 111061680865316) (lf 1892551) (lf 1892551))) (node (node (lf 7527046286980976582794) (lf 3178861) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1491124) (lf 8855401027962940342330) (lf 1491124) (lf 1491124)) (node (lf 14027448465) (lf 9002902895471056437256) (lf 14027448465) (lf 14027448465)) (node (lf 7584161873) (lf 135256305746036) (lf 7584161873) (lf 7584161873))) (node (node (lf 30238650343447) (lf 9371765723749927010320) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107381) (lf 1157502079175065608) (lf 12685107381) (lf 12685107381)) (node (lf 5973401685) (lf 9076536752677232869390) (lf 5973401685) (lf 5973401685)) (lf 113643749955257345633878072)) (node (node (lf 34636696838159) (lf 7527046288075924013086) (lf 34636696838159) (lf 34636696838159)) (node (lf 117111478853765) (lf 127554154201110) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980353237) (lf 13288128534) (lf 16980353237) (lf 16980353237)) (lf 2105585))) (node (node (node (lf 110512261111943) (lf 3293509) (lf 110512261111943) (lf 110512261111943)) (node (lf 8560118005452542083208) (lf 9371864818334892130348) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5167947789) (lf 5682236760618164142088) (lf 5167947789) (lf 5167947789)) (node (lf 132506789388457) (lf 8560235096289913225252) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 113810124955783) (lf 3252619) (lf 113810124955783) (lf 113810124955783)) (node (lf 2007221) (lf 9150548940839411433544) (lf 2007221) (lf 2007221)) (node (lf 981902380739748034) (lf 8559982881516640485388) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 68727597867093) (lf 8560235117180634153034) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 2080612379) (lf 7526983234382605828120) (lf 2080612379) (lf 2080612379)) (node (lf 8523341855) (lf 1157509776025010188) (lf 8523341855) (lf 8523341855)) (node (lf 16711885001) (lf 135249460641806) (lf 16711885001) (lf 16711885001)) (lf 68727731871803)) (node (node (lf 1319071) (lf 9150422816960100646942) (lf 1319071) (lf 1319071)) (node (lf 127008023060679) (lf 11006148641) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114587355) (lf 1108013059601661974) (lf 17114587355) (lf 17114587355)) (lf 3326217))) (node (node (node (lf 13624254603) (lf 3293515) (lf 13624254603) (lf 13624254603)) (node (lf 846773498580074636) (lf 9371765743541136310324) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 52232104534087) (lf 1044909887320145928) (lf 52232104534087) (lf 52232104534087)) (node (lf 8255266891) (lf 9076680881059448520742) (lf 8255266891) (lf 8255266891))) (node (node (lf 97316511015053) (lf 3441021) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825655833) (lf 9372081008709192351820) (lf 3825655833) (lf 3825655833)) (node (lf 14832804051) (lf 135249326424076) (lf 14832804051) (lf 14832804051)) (lf 1135043461982748852)) (node (node (lf 102815008776331) (lf 6862900449926877265948) (lf 102815008776331) (lf 102815008776331)) (node (lf 96718788214909369626001440) (lf 141296773808142) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003542139083) (lf 9076743918260092289038) (lf 138003542139083) (lf 138003542139083)) (lf 1135045110511911098)) (node (node (lf 125906229502117) (lf 9372026940224896368670) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135754527527676485877828) (lf 17248600134) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1826977) (lf 8560036932408750424090) (lf 1826977) (lf 1826977)) (lf 3277079)))) (node (node (node (node (lf 13221568645) (lf 3326245) (lf 13221568645) (lf 13221568645)) (node (lf 1384489) (lf 7896134297435675148328) (lf 1384489) (lf 1384489)) (node (lf 8560226109437932765320) (lf 1157540566109143108) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443580645) (lf 9224317877447106904090) (lf 16443580645) (lf 16443580645))) (node (node (lf 86321394720901) (lf 3514795) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879702701) (lf 9371909859828724056118) (lf 11879702701) (lf 11879702701)) (node (lf 5436465225) (lf 9076545756577952743432) (lf 5436465225) (lf 5436465225)) (node (lf 17114734767) (lf 115462277578826) (lf 17114734767) (lf 17114734767))) (node (node (lf 12147990661) (lf 8043483056850111528976) (lf 12147990661) (lf 12147990661)) (node (lf 12685107355) (lf 9298239996915272777818) (lf 12685107355) (lf 12685107355)) (node (lf 135804250415315) (lf 7231817309306648477710) (lf 135804250415315) (lf 135804250415315)) (lf 135805189939383)) (node (node (lf 103914386186381) (lf 8043744272225569259548) (lf 103914386186381) (lf 103914386186381)) (node (lf 1728707) (lf 1107974028549603342) (lf 1728707) (lf 1728707)) (node (lf 6241869909) (lf 1044925280483049494) (lf 6241869909) (lf 6241869909)) (lf 17114816703))) (node (node (node (lf 40133852274697) (lf 3350935) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716168335497) (lf 7822230229749414133804) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410416439435) (lf 1157559258746617938) (lf 120410416439435) (lf 120410416439435)) (node (lf 15503777959) (lf 135250937036836) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603766799) (lf 3375473) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864357) (lf 9371927876426256826426) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948553) (lf 9002956938666584981512) (lf 16174948553) (lf 16174948553)) (node (lf 16174948529) (lf 8560181070686570725444) (lf 16174948529) (lf 16174948529))) (node (node (lf 5838725143) (lf 9298239956233342550032) (lf 5838725143) (lf 5838725143)) (node (lf 12685058221) (lf 9127075848) (lf 12685058221) (lf 12685058221)) (node (lf 8120901717) (lf 7305658328797149446158) (lf 8120901717) (lf 8120901717)) (lf 136905641238745)) (node (node (lf 105014032031887) (lf 8043564129339985739806) (lf 105014032031887) (lf 105014032031887)) (node (lf 7822338331541218279556) (lf 141303753916438) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16980353181) (lf 16375513110) (lf 16980353181) (lf 16980353181)) (lf 3318163))) (node (node (node (lf 92919001391241) (lf 3227975) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288703013) (lf 9298140892434703007788) (lf 3288703013) (lf 3288703013)) (node (lf 112713566560397) (lf 7453124191697502322696) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803241) (lf 9224480012531250675748) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7600842263877932630150) (lf 3408249) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443154597) (lf 9298276015816687157320) (lf 16443154597) (lf 16443154597)) (node (lf 1744981) (lf 91268860657676) (lf 1744981) (lf 1744981)) (node (lf 13724936103172250681428) (lf 9224471026222716846154) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 6107144219) (lf 9297870665461944008728) (lf 6107144219) (lf 6107144219)) (node (lf 17114325179) (lf 17248124940) (lf 17114325179) (lf 17114325179)) (node (lf 1794139) (lf 8560172033800502018062) (lf 1794139) (lf 1794139)) (lf 114248139091603013227069530)) (node (node (lf 1351717) (lf 7822338308443889827870) (lf 1351717) (lf 1351717)) (node (lf 8486466157489772093634) (lf 1157559255659610148) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 14967038111) (lf 90170288537626) (lf 14967038111) (lf 14967038111)) (lf 3293453))) (node (node (node (lf 909811796654784651) (lf 3195219) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 97318524477583) (lf 9371864822732938641460) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448523) (lf 7231817306008113594376) (lf 14027448523) (lf 14027448523)) (node (lf 8389484621) (lf 9076897053841562697766) (lf 8389484621) (lf 8389484621))) (node (node (lf 114910844559503) (lf 3473791) (lf 114910844559503) (lf 114910844559503)) (node (lf 3825541145) (lf 9372026966613175435342) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771141) (lf 9002956940865608237068) (lf 134704738771141) (lf 134704738771141)) (lf 9298276040562678857908)) (node (node (lf 837756402579759242) (lf 9297870667660967264284) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1564833) (lf 747675606019481614) (lf 1564833) (lf 1564833)) (node (lf 138003676356819) (lf 9224470993237368012814) (lf 138003676356819) (lf 138003676356819)) (lf 68727732084797)) (node (node (lf 1026919682362613892) (lf 7600878305864728363048) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 119310502125765) (lf 14093533217) (lf 119310502125765) (lf 119310502125765)) (node (lf 1810593) (lf 108861986488346) (lf 1810593) (lf 1810593)) (lf 3473689)))) (node (node (node (node (lf 1351813) (lf 3309863) (lf 1351813) (lf 1351813)) (node (lf 57727112241189) (lf 8855401018067335692328) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 1157536168196784198) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 9076897047244492931098) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552868493) (lf 3228003) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686313) (lf 9372026953419035902006) (lf 11879686313) (lf 11879686313)) (node (lf 7583965261) (lf 115457848393736) (lf 7583965261) (lf 7583965261)) (node (lf 17114456239) (lf 137452510462026) (lf 17114456239) (lf 17114456239))) (node (node (lf 98966516727940) (lf 7526983229984559317008) (lf 98966516727940) (lf 98966516727940)) (node (lf 16845856923) (lf 9298276037806919712880) (lf 16845856923) (lf 16845856923)) (node (lf 135804116164807) (lf 8559982882616152113166) (lf 135804116164807) (lf 135804116164807)) (lf 1117028512710705334)) (node (node (lf 14832607389) (lf 9298140883638609985564) (lf 14832607389) (lf 14832607389)) (node (lf 1459212463857270853) (lf 141298250317846) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241820701) (lf 882796790993436694) (lf 6241820701) (lf 6241820701)) (lf 2105473))) (node (node (node (lf 1188989885655154697) (lf 3473729) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 128104984289445) (lf 9371765739143089799212) (lf 128104984289445) (lf 128104984289445)) (node (lf 8634058123378647646346) (lf 1157560359734657128) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129453998121) (lf 8560172045895129923620) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1216014782356914191) (lf 3539313) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12416622757) (lf 7896125307828606435400) (lf 12416622757) (lf 12416622757)) (node (lf 1728595) (lf 78074720927756) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 9002956971651933814852) (lf 7852679251) (lf 7852679251))) (node (node (lf 10330573028833030774806) (lf 6862891440528599253016) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16980091053) (lf 1157533965012746248) (lf 16980091053) (lf 16980091053)) (node (lf 8120901657) (lf 9076545759876487626766) (lf 8120901657) (lf 8120901657)) (lf 9445854497302006923448)) (node (node (lf 999903581619609754) (lf 7896026205547059920926) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1630279) (lf 882794047985975322) (lf 1630279) (lf 1630279)) (node (lf 6376087583) (lf 1098986069003108374) (lf 6376087583) (lf 6376087583)) (lf 3482023))) (node (node (node (lf 6198790635083801870468) (lf 3375433) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 4094009357) (lf 9298276000423524368428) (lf 4094009357) (lf 4094009357)) (node (lf 990906280989769924) (lf 9076437670186895654920) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9150666052579048063144) (lf 115459861659686) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1187857) (lf 3506553) (lf 1187857) (lf 1187857)) (node (lf 11437512784544570728470) (lf 8855419052257054507084) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 12544200349672429731908) (lf 8560036924712169029644) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 139104933028053) (lf 9224471042715391262824) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 50031738740763) (lf 9371765728147973521432) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819226783) (lf 1157536164304470028) (lf 12819226783) (lf 12819226783)) (node (lf 67626341195803) (lf 9002902898769591320590) (lf 67626341195803) (lf 67626341195803)) (lf 140204713140459)) (node (node (lf 160532187676709) (lf 8043708244528061857822) (lf 160532187676709) (lf 160532187676709)) (node (lf 8486466157489704943750) (lf 11141390374) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 778329) (lf 8560027925209495666714) (lf 778329) (lf 778329)) (lf 3244303))) (node (node (node (lf 42334217707533) (lf 3424597) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745419407) (lf 8043618185729653817398) (lf 11745419407) (lf 11745419407)) (node (lf 122609439695047) (lf 9002704737087451774984) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389533741) (lf 111063828348996) (lf 8389533741) (lf 8389533741))) (node (node (lf 7674566190327676371080) (lf 1135014318145765392) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416639145) (lf 9298140914424935563348) (lf 12416639145) (lf 12416639145)) (node (lf 16443416773) (lf 9529638926) (lf 16443416773) (lf 16443416773)) (lf 66528440148023)) (node (node (lf 981886983952621706) (lf 6863008536317934354460) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1548449) (lf 10805690382) (lf 1548449) (lf 1548449)) (node (lf 138003676356763) (lf 882790193923571734) (lf 138003676356763) (lf 138003676356763)) (lf 1153060609606975708)) (node (node (lf 161631833489447) (lf 9371765736944066543656) (lf 161631833489447) (lf 161631833489447)) (node (lf 114912455614601) (lf 15570108449) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105553) (lf 134150754304026) (lf 2105553) (lf 2105553)) (lf 3391773))))) (node (node (node (node (node (lf 1138823) (lf 3359007) (lf 1138823) (lf 1138823)) (node (lf 127005875314855) (lf 7527172394363048755240) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455598217) (lf 17248993398) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892581) (lf 7748524308352129875994) (lf 1892581) (lf 1892581))) (node (node (lf 1207006484530167821) (lf 3359067) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 7583703087) (lf 7896134305132256542774) (lf 7583703087) (lf 7583703087)) (node (lf 13893197967) (lf 7305649318299359805448) (lf 13893197967) (lf 13893197967)) (node (lf 1639371844128178220) (lf 137452107808836) (lf 1639371844128178220) (lf 1639371844128178220))) (node (node (lf 679959) (lf 1117010368419266646) (lf 679959) (lf 679959)) (node (lf 16711622837) (lf 8855419057754612645974) (lf 16711622837) (lf 16711622837)) (node (lf 47834326425623) (lf 1044913185855029262) (lf 47834326425623) (lf 47834326425623)) (lf 13798705064518622036022)) (node (node (lf 10478164982626875817996) (lf 8043618171436002656284) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1450145) (lf 891790796242821134) (lf 1450145) (lf 1450145)) (node (lf 9224371956933029675210) (lf 1107970178647539734) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2089087))) (node (node (node (lf 13355786375) (lf 3522857) (lf 13355786375) (lf 13355786375)) (node (lf 89464347826477860678565896) (lf 9372026945722454507560) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1486246156383649867) (lf 1157562556476244038) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 15638257863) (lf 9224119724561060380708) (lf 15638257863) (lf 15638257863))) (node (node (lf 6346382602072256233604) (lf 3211625) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174686353) (lf 8043735281518988918842) (lf 16174686353) (lf 16174686353)) (node (lf 14027448525) (lf 8560172030501967134728) (lf 14027448525) (lf 14027448525)) (node (lf 1144046262184165550) (lf 134155988795496) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 2080579607) (lf 9297933711458680799248) (lf 2080579607) (lf 2080579607)) (node (lf 4094009373) (lf 141300800765985) (lf 4094009373) (lf 4094009373)) (node (lf 1108004270019068102) (lf 7453223274187839537166) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 66528440393785)) (node (node (lf 34636696870927) (lf 6715371534432717832222) (lf 34636696870927) (lf 34636696870927)) (node (lf 125907840344261) (lf 141300532297750) (lf 125907840344261) (lf 125907840344261)) (node (lf 16980353243) (lf 1098969576328445974) (lf 16980353243) (lf 16980353243)) (lf 2105599))) (node (node (node (lf 110510650499207) (lf 3195205) (lf 110510650499207) (lf 110510650499207)) (node (lf 6789194545579406164104) (lf 8855355984270085161004) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 42336231399437) (lf 6124949611188743929864) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835915977) (lf 9002902910864219226148) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 96217938927759) (lf 3342709) (lf 96217938927759) (lf 96217938927759)) (node (lf 16443220149) (lf 8855365006862502707272) (lf 16443220149) (lf 16443220149)) (node (lf 6107619411) (lf 6125012663782550487052) (lf 6107619411) (lf 6107619411)) (node (lf 66528306159669) (lf 8560235114981610897478) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 119309428007049) (lf 6198817661073102192664) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228309023) (lf 1157560353292206088) (lf 4228309023) (lf 4228309023)) (node (lf 14564368585) (lf 115458251046926) (lf 14564368585) (lf 14564368585)) (lf 69827377979451)) (node (node (lf 270365) (lf 7896044219945569435678) (lf 270365) (lf 270365)) (node (lf 179226167328839) (lf 1157540563290570778) (lf 179226167328839) (lf 179226167328839)) (node (lf 8523603999) (lf 1107996566926999574) (lf 8523603999) (lf 8523603999)) (lf 3211529))) (node (node (node (lf 7379454317793767399556) (lf 3162443) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 96768634421388) (lf 9298239972726016966702) (lf 96768634421388) (lf 96768634421388)) (node (lf 990906280989720716) (lf 9126985736) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1925227) (lf 7305793449980110340134) (lf 1925227) (lf 1925227))) (node (node (lf 82209907429036952849072136) (lf 3277179) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16577454263) (lf 9372026965513663807564) (lf 16577454263) (lf 16577454263)) (node (lf 14564368595) (lf 115458116829196) (lf 14564368595) (lf 14564368595)) (lf 139104664461525)) (node (node (lf 102814874558603) (lf 9372080980121890029592) (lf 102814874558603) (lf 102814874558603)) (node (lf 1056831) (lf 1157560353560641548) (lf 1056831) (lf 1056831)) (node (lf 121510733439179) (lf 9224281842053018107918) (lf 121510733439179) (lf 121510733439179)) (lf 138004481663163)) (node (node (lf 99517145063557) (lf 9298140884738121613342) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259986953) (lf 13154656324) (lf 57729259986953) (lf 57729259986953)) (node (lf 1827033) (lf 7231871359099246788634) (lf 1827033) (lf 1827033)) (lf 3490065)))) (node (node (node (node (lf 9463472261) (lf 3227941) (lf 9463472261) (lf 9463472261)) (node (lf 1035923583082487942) (lf 9371846801737359360040) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128107668906121) (lf 1157533969039278148) (lf 128107668906121) (lf 128107668906121)) (node (lf 1892547) (lf 8560235090792355086362) (lf 1892547) (lf 1892547))) (node (node (lf 95118293049483) (lf 3440993) (lf 95118293049483) (lf 95118293049483)) (node (lf 3288670225) (lf 8855401025763917086774) (lf 3288670225) (lf 3288670225)) (node (lf 14966972559) (lf 7305658325498614562824) (lf 14966972559) (lf 14966972559)) (node (lf 16175161519) (lf 134153707094086) (lf 16175161519) (lf 16175161519))) (node (node (lf 14295474329) (lf 7526956208386795044880) (lf 14295474329) (lf 14295474329)) (node (lf 1531963) (lf 9298276023513268551766) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215151126) (lf 6051225688587089690638) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905775440055)) (node (node (lf 10537361549) (lf 9371783744745506291740) (lf 10537361549) (lf 10537361549)) (node (lf 1614019) (lf 945844441963970574) (lf 1614019) (lf 1614019)) (node (lf 9224362949183415074970) (lf 891802890870751254) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 14093889002893308837950))) (node (node (node (lf 891803995215036551) (lf 3391797) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 128104447402149) (lf 7527055302971760164908) (lf 128104447402149) (lf 128104447402149)) (node (lf 113813212455051) (lf 1157560357721391178) (lf 113813212455051) (lf 113813212455051)) (node (lf 1892519) (lf 115459727441956) (lf 1892519) (lf 1892519))) (node (node (lf 7527046286980775231620) (lf 3244397) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1523892) (lf 8855419042361449857082) (lf 1523892) (lf 1523892)) (node (lf 14027432137) (lf 9076689871766028861448) (lf 14027432137) (lf 14027432137)) (node (lf 13577380161131920359472) (lf 137455329034356) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 47830836387863) (lf 8043618164838932889616) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107373) (lf 1157503178686709768) (lf 12685107373) (lf 12685107373)) (node (lf 8120901719) (lf 9224110705267177717774) (lf 8120901719) (lf 8120901719)) (lf 136905775554793)) (node (node (lf 52228882882575) (lf 7822194193255813709854) (lf 52228882882575) (lf 52228882882575)) (node (lf 125908377247941) (lf 141302814277654) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832803997) (lf 13556596758) (lf 14832803997) (lf 14832803997)) (lf 3187075))) (node (node (node (lf 92918464454789) (lf 3342661) (lf 92918464454789) (lf 92918464454789)) (node (lf 8560118009301034123400) (lf 9150539918246993887276) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912724082885) (lf 6051171642093026263048) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835899561) (lf 9003056033251550101540) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113811198697607) (lf 3277175) (lf 113811198697607) (lf 113811198697607)) (node (lf 12416622757) (lf 8855419050058031251528) (lf 12416622757) (lf 12416622757)) (node (lf 117661972979906) (lf 6125057699778824273932) (lf 117661972979906) (lf 117661972979906)) (node (lf 68727597867061) (lf 9002956974950468698186) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 32437673631771) (lf 7822131139562495524888) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325111) (lf 1157515273583230988) (lf 12819325111) (lf 12819325111)) (node (lf 14564270233) (lf 137448483930126) (lf 14564270233) (lf 14564270233)) (lf 69827243696219)) (node (node (lf 1319069) (lf 9297996769550045495326) (lf 1319069) (lf 1319069)) (node (lf 118210990497927) (lf 17248321572) (lf 118210990497927) (lf 118210990497927)) (node (lf 14967070879) (lf 1108019656671526934) (lf 14967070879) (lf 14967070879)) (lf 3178765))) (node (node (node (lf 10403045515) (lf 3342667) (lf 10403045515) (lf 10403045515)) (node (lf 1433647) (lf 8043618184630142189620) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 1107960283042856968) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056427) (lf 9224254833649393369126) (lf 2056427) (lf 2056427))) (node (node (lf 114908697059469) (lf 3506557) (lf 114908697059469) (lf 114908697059469)) (node (lf 8120639543) (lf 9150548944137946316878) (lf 8120639543) (lf 8120639543)) (node (lf 134704470319301) (lf 137448349712396) (lf 134704470319301) (lf 134704470319301)) (lf 1135043461982617780)) (node (node (lf 120407194820747) (lf 7526983236581629083676) (lf 120407194820747) (lf 120407194820747)) (node (lf 1564861) (lf 725164211931660302) (lf 1564861) (lf 1564861)) (node (lf 121510733373595) (lf 9224317870850037137422) (lf 121510733373595) (lf 121510733373595)) (lf 1144052309766652090)) (node (node (lf 810742502202318980) (lf 9372080983420424912926) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 99135754527527676485877768) (lf 13556596769) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1810649) (lf 9002758790178584969242) (lf 1810649) (lf 1810649)) (lf 3375385)))) (node (node (node (node (lf 1155205) (lf 3162407) (lf 1155205) (lf 1155205)) (node (lf 26940786663461) (lf 8855364989270316662824) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262138234951729288) (lf 1157552660737228868) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241477) (lf 9003056027753991962650) (lf 15638241477) (lf 15638241477))) (node (node (lf 112709673787525) (lf 3539297) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702697) (lf 8855419040162426601526) (lf 11879702697) (lf 11879702697)) (node (lf 7583965263) (lf 107761266884616) (lf 7583965263) (lf 7583965263)) (node (lf 16174932143) (lf 127556905664586) (lf 16174932143) (lf 16174932143))) (node (node (lf 14295474309) (lf 6198817656675055681552) (lf 14295474309) (lf 14295474309)) (node (lf 16845873339) (lf 9372026973210245202010) (lf 16845873339) (lf 16845873339)) (node (lf 135804250415303) (lf 7305604285601620901902) (lf 135804250415303) (lf 135804250415303)) (lf 1144050661371723990)) (node (node (lf 121506572230797) (lf 8855401011470265925660) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 1157560353694859278) (lf 1613893) (lf 1613893)) (node (lf 6241869901) (lf 1098968476816801814) (lf 6241869901) (lf 6241869901)) (lf 17114783967))) (node (node (node (lf 40134926016521) (lf 3375425) (lf 40134926016521) (lf 40134926016521)) (node (lf 128105521160359) (lf 9150395803058917769260) (lf 128105521160359) (lf 128105521160359)) (node (lf 8634058124478226456770) (lf 1157560358258262098) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1908841) (lf 137449960325156) (lf 1908841) (lf 1908841))) (node (node (lf 43432789811215) (lf 3457393) (lf 43432789811215) (lf 43432789811215)) (node (lf 64325524299813) (lf 9298239979323086733370) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027399313) (lf 9076743914961557405704) (lf 14027399313) (lf 14027399313)) (node (lf 1153054011328954544) (lf 9002902928456405270596) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 47832447049751) (lf 9372026932528314974224) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058205) (lf 10805641224) (lf 12685058205) (lf 12685058205)) (node (lf 5973385241) (lf 7453232281387094294542) (lf 5973385241) (lf 5973385241)) (lf 9445854497302812360920)) (node (node (lf 122606218076303) (lf 9297942726354516951070) (lf 122606218076303) (lf 122606218076303)) (node (lf 8412634141899923931268) (lf 10335035418) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376087639) (lf 16509747222) (lf 6376087639) (lf 6376087639)) (lf 3350935))) (node (node (node (lf 110511187435657) (lf 3260743) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288702989) (lf 9150666019036560490540) (lf 3288702989) (lf 3288702989)) (node (lf 121509793849485) (lf 7748272096877392019464) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789159081) (lf 107763280150566) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7600842271574581174410) (lf 3424633) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1499191) (lf 9372062992111659581512) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 7231871351402665394188) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936103172250681396) (lf 9224480033421971603530) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 50031738724379) (lf 6715371531134182948888) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292335) (lf 882794047046451212) (lf 12819292335) (lf 12819292335)) (node (lf 67626206978123) (lf 9076680867865308987406) (lf 67626206978123) (lf 67626206978123)) (lf 114248139091603013227069498)) (node (node (lf 29140078370853) (lf 9150503881753393463326) (lf 29140078370853) (lf 29140078370853)) (node (lf 7896134315035445444742) (lf 1125990077601628196) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 17114587343) (lf 7231862351899992031258) (lf 17114587343) (lf 17114587343)) (lf 3326221))) (node (node (node (lf 1155085) (lf 3277139) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 9298140896832749518900) (lf 11879702695) (lf 11879702695)) (node (lf 14027448519) (lf 7305604282303086018568) (lf 14027448519) (lf 14027448519)) (node (lf 8389484589) (lf 9224471006431507546150) (lf 8389484589) (lf 8389484589))) (node (node (lf 97316510998665) (lf 3506559) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639529) (lf 9372062995410194464846) (lf 8120639529) (lf 8120639529)) (node (lf 14564368581) (lf 693632409685639182) (lf 14564368581) (lf 14564368581)) (lf 2023543)) (node (node (lf 981871590655615114) (lf 9371657643955939688476) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 2105535) (lf 747686058359308302) (lf 2105535) (lf 2105535)) (node (lf 122610245066907) (lf 9224480000436622770190) (lf 122610245066907) (lf 122610245066907)) (lf 8389615709)) (node (node (lf 1026919682631049348) (lf 7896026211044618059816) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128106595147973) (lf 14094180434) (lf 128106595147973) (lf 128106595147973)) (node (lf 1777873) (lf 111061009776666) (lf 1777873) (lf 1777873)) (lf 3490073)))) (node (node (node (node (lf 1613957) (lf 3326247) (lf 1613957) (lf 1613957)) (node (lf 57727112241161) (lf 9150548923247225389096) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033081294923) (lf 1157540566243360838) (lf 50033081294923) (lf 50033081294923)) (node (lf 15369543845) (lf 9224470999834437779482) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049477) (lf 3260771) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879686289) (lf 9372062982216054931510) (lf 11879686289) (lf 11879686289)) (node (lf 5436448785) (lf 127552476479496) (lf 5436448785) (lf 5436448785)) (node (lf 1144046262452797646) (lf 127557442535506) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 116558702772356) (lf 8043492064049366286352) (lf 116558702772356) (lf 116558702772356)) (node (lf 1126004373065261210) (lf 9372063014101892137072) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804653068487) (lf 9002704740385986658318) (lf 135804653068487) (lf 135804653068487)) (lf 1144050110474928310)) (node (node (lf 8117414157133615939724) (lf 9371927859933582409756) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 178125984563269) (lf 270358) (lf 178125984563269) (lf 178125984563269)) (node (lf 8389369933) (lf 891803990382395414) (lf 8389369933) (lf 8389369933)) (lf 1056895))) (node (node (node (lf 1188989886728896521) (lf 3506497) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 101716168319113) (lf 7527109346167288709164) (lf 101716168319113) (lf 101716168319113)) (node (lf 8634058124478159274122) (lf 1157562558757945448) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66527500509225) (lf 9076680879959936892964) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 96216999387275) (lf 3178869) (lf 96216999387275) (lf 96216999387275)) (node (lf 1515701) (lf 8855355999663247949896) (lf 1515701) (lf 1515701)) (node (lf 50033618231379) (lf 7305550241306580729868) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255365235) (lf 9076743947946906239044) (lf 8255365235) (lf 8255365235))) (node (node (lf 84628054252200188107210760) (lf 7526974227183351070744) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091037) (lf 1157536164036034568) (lf 16980091037) (lf 16980091037)) (node (lf 14564384981) (lf 9224119712466432475150) (lf 14564384981) (lf 14564384981)) (lf 9445854496202495295672)) (node (node (lf 8191210140627843104910) (lf 8043600158137004769310) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 47834058006599) (lf 1157532866709061658) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376054863) (lf 1107993268392067094) (lf 6376054863) (lf 6376054863)) (lf 3514795))) (node (node (node (lf 7379382255801213173892) (lf 3424585) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390243469) (lf 9372062976718496792620) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 9224011622776840503304) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855486620552901755048) (lf 127554489745446) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9346855575561) (lf 3539321) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639143) (lf 9150566957436944203852) (lf 12416639143) (lf 12416639143)) (node (lf 12544308438262711230546) (lf 9076545758776975998988) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139104933028021) (lf 9224480056511715786868) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 6107389979) (lf 8043618169236979400728) (lf 6107389979) (lf 6107389979)) (node (lf 17114325167) (lf 945844441829752844) (lf 17114325167) (lf 17114325167)) (node (lf 67626072694859) (lf 9076689875064563744782) (lf 67626072694859) (lf 67626072694859)) (lf 139105067163867)) (node (node (lf 1315079681447624741) (lf 9298086841542593069086) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1646665) (lf 17248337958) (lf 1646665) (lf 1646665)) (node (lf 761937) (lf 9002749782979330211866) (lf 761937) (lf 761937)) (lf 3375377))) (node (node (node (lf 42334217805837) (lf 3473749) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226767) (lf 8855337975369133785142) (lf 12819226767) (lf 12819226767)) (node (lf 13893198023) (lf 9076491713382424199176) (lf 13893198023) (lf 13893198023)) (node (lf 7583932461) (lf 115461874925636) (lf 7583932461) (lf 7583932461))) (node (node (lf 7674638256168252850316) (lf 1144021519950659638) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639129) (lf 9298239993616737894484) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406084) (lf 882783596853772302) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 65428660084791)) (node (node (lf 1286173) (lf 8043600157037493141532) (lf 1286173) (lf 1286173)) (node (lf 2105533) (lf 9530515470) (lf 2105533) (lf 2105533)) (node (lf 138003407855819) (lf 891797393312530454) (lf 138003407855819) (lf 138003407855819)) (lf 1153060609606975676)) (node (node (lf 161631833538599) (lf 7379535391378320605224) (lf 161631833538599) (lf 161631833538599)) (node (lf 128107668906183) (lf 17248878696) (lf 128107668906183) (lf 128107668906183)) (node (lf 1712289) (lf 135250265948186) (lf 1712289) (lf 1712289)) (lf 3440925))))))
set_option maxRecDepth 524288 in
private def p34430 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc00650318f521e9c55087ab153e2a3436687ad153a0e241bf8b650cfa1bd45ec8a3ca0531e9c3d68a9d094a1eac54f853d039223fc03b80e90fc21f8c3f287b90f761ef43fe87f3107a224409f81b11302024400641b18f521e9c550879d0bd60e2c1bb85a10656178c0c5836d0362052c0de89c2a0371e9c3d68a9d0f522a842fe85f30cfa19ec51e8a85205e40a480d846700ee0274052892d1302072c14985a10656405c3f087b90ffa0632817c7a70f562a7c2fc838505f24084816cf7712b940ae049800ca0531e9c3d58a9f151a1ea455086cd20522d0c5a286150dd540a63d387ab153e2a3429a87a915421b343ce872d11b61ef441288d70f761f8c3d68a9d0cf62a1433e8a3d0bfa17cc1c4837f203e405c233826d074e102c0ea8c3b044e1bd40f089fca02f01dc04e892d0396405a813c3c5204b0e84811cf0310a1408617b82f913fa016c4ae501f85220a4c4fe8059125940762fc83851eed406e3d387ad153a1ea455083a5203319ec5425017894a03a280ac5631851404e46a901191d623a2807c5fd07160e2404e8102a01b1b3429a859b0e5a402e26f8fa111a9402680283a2a00f188c32e47af8f5e202c0ee5005909e400e40a81dc9eab3d540fe500190262136444884c9fff18d43094f918f4e1eac54f87ad153a18e4541863b13fa016c7c881228ff31f043fc4ffd809a014c0064f1d8c123c727fdc5a103193fe61cf8ff78c0a2114353c8e111311a96353860d0d493fd618e82b09fe7187478e4adf8f5a1eac56f867b16253fc6315869e9fdf0c740ba4fed8c5a0f727f5c7ab0f4e18ac38b4fe980d6003278bc4471e2d3f9e2fe85f90036003c20d47c591c21f127a7c7a90f4e1da42c18f58903f207c7a783c49fcb0e241bb802d00560a027f1c06f00193f863d687a70c0e182434f4fdf8b5205a40cf4fdd8caa1cfa7edc29d03c2091a7ecc7a30a5e16dc2f143dd87220f727e1c4af1f853f5e2ca818c9f5717ac3d38faa9fab0ddc2f581be9fa7059c0064fd18c2e0eea478c06b01551e2e2f188f10f153f3e2f1878f11e323c44454fbf839e16a47df4fcd905e0aea7e5c1cf06620d3c1c64fc9899e16227e3c61903e93f1614a82689f870e942094fc186a23e8a7dfc5cb0c013ebe1c784a90b963ee47d78601085a151c1dd46b78f5a12d435b4b598406091a5abcb5716b20e327dec5eb0bda0e327ddc7ad0d6d3ee62d185a507753ede21684909f6b20e41b64faf89523ebc3004fb3885a118a7d8c38f07713ebe1fa84909f5b0e441e5800c9f57124433886a09f5301ac0534fa78f82225a7d2c7bb11ad16562f187fd11d6223225fc5950b6e12fa7d1c203050114b60e785b3014a067a25fc52d097e178c26e888d1f4323ac43d48938f7e224c2f14f9f8bce1242478c8f311e13e76127802d08313e6e2a6873c9f3317bc20d4f978c2e0ee27cac31b05ca0ac232cc6590e7d3e4e4aa86cf12a53e4614e833517b307841314bd797ae2f641c64f8f83a23ddc2fc838c9f1b063415d87ff11b220c27c5c6290c253e2619a829d07193e1e2a384af074a106a7c2c5b10f092f765ee8bdf07193e0e17f811c9f0300b40064f7f823a3df47984f738cde3dca7b2c38f1ec93df62a58f769ef70b2408e4f7983a2153c0a44f7783a205227bac1cd06a606e240cc605103207ea3eec7dd10a93dce31686129ed70cac7b54f718c56184a3eec8cd0fb93dbe3c8862b0e3d3db6337861287ab0e441ea478f8f3e1e3a7b5c7a10b420db40c688391ed323ac3fe4f678f4a1abc1b688b7117220f27b2c4f109a13d8e46688e49ec30e3c1fb83d49ebf18743094f5d91e62202456c8e111593d6e3d788ad0d05299616a81f6946318ac38e47ed91661fb2502c7a914622992501c38906fe008400d826c93ff1eb43d58a0513fe18e45014f599eae2eea42cc88910b13d5e0828ba49eab3cac40b4f3380d23cca7a9c66b08552c263d687ab16113d4678583c28f6f1edc40f4f4f8f6e216a3edc8e30fb53d362378f429e971eb43d5865b0cba0f7c10a83c303f62164444881c9e93188c32d4f47803a003254cc7ad0f5618f431f8a9890eb21d41e34b098c7a18fc5844f45802a3be243ac85311c621d27a1c66b146728cc302486b919a21aa40ac7b710293d061c9801b08aa0eea79fc7ab0f520b3437648739e0621ca79ec11b001921e644488789e77181444f8877916621da79cc3f70cb53cde30288199032238c44d4f35843a076a799c01b00193cc600e81249e5f11247944f2d89de1baa795c8e110151f3e47087ce9e5319ac793c7b508513bae775886a9e4b1eac3d484f30dd53c8e02381009e4303ac0118f1f80d2035257bc6fd15ed3c763d587a91e370b2c3764a33914221b42154a318f5a1ea45198a309e33111478bc4291e2b3c141cf486d911221b23dac86d0c0a1ed44504f1380d23c46015800c9e1f10ac786c3c71e173bbc4344f09888a3c1e21483a31e0b219c781c8e110893c063d587a70a3a1c5a519c7ad0f5219fc3408a66946328cc33d8a309dff0b6c0fe4efd801e184477dc0691df3008c0064ef780d2003277ac44507453bce30283c71de3226c777c8e310a51ece3d9889d913a18123d8c7b1103207fa776c5230e2d3bae466889c9dd3238c40c4ee797fe08745e74ee585d23b8e31987189dc30e241c282010491) (ReplayFast.packedGroup 6 0xbac2798eeca02f405c4b150198f561ea43d38b230dfa2c4280bc7ab0f521bb408c86ea9ff71ea43d387ad16420e241bf826d1f9b19fc53049638002258c166812492c700043d587a70bf217ac1c2837709e60b3408e8fcd203a009c29189630c0e1c5c17582ac96771eb43d38b3a9f9b0e241c2837f06ee00947c74f8d8c7223fc60b8f8187ca3082775c7ad0f56198c3d38b1f12ca289c569863f00722d0a59dc67b15d71a0452d4a958c2a1eac3d48a9502321bb2573c7ad0f5617f42fc8389070a091c20986290cb50ea627e83a891d71b3c19282b90e5a20bc47588d4958b29d41cf4a9f88160eda54ec3a314eb40040ed4a4d8f5a1eac31482390cb9284e0198b4283db07b44ae8f8093b7003c006499183422e420f6c7a70f522bb43d68ae703da2a72499cef10c0907b63d587a715d61eb45738933142618ec5ff87ab132207b43d68933200d26463d587a715d61eb45738933142618ec54180190f522bb453a81f50d9e187430c8c3a926707543d387ab15d61ea457687ad15ce1e744998ac50a7218e433e8a4d03c229d4367832505e61cb47e688d492c71eac3d486ec92671e9c3d48aed0f5a2b9c59d87a71322016c4b1805912661eac57587a915da1b3c80b49918f4e1eac57587a915da1eb45738eeb1506006403b81d50f561e9c57587a915da17f41c5838913b624cc0808069153e264405785a10656078453a82f3038e3e3254fca830f4e1ea457687ad15ce026454e49db8f4e1ea457687ad15ce2a7c3d687a715ce129414981cb150601dc0ea87ab15d61ea4576879d14ea0c94179901712c60aec41788310f721eec3f088390ffe03941b689db1ff626424edc0b30f561ea43d3838b031e043c7ea86ef13b6069c5e54fcd8f723f3280bc7ab0f4e2bac29e82f30f522bb419287ad15ce129414981cb150601dc0ea879d0bd60e2c1bb82bb105e1ee43f087f11072039409e836d016606b40e089daa01f14f40a04f9d8bfa17e41c48385009a3e727c8c02d049d3e063d387ad15ce1ea454e8aec9dd71b3c59dca75153f078454ec67d14992a1630c87ad0f5618a4117865c95070dfc1c487a70f5a2b9c3d48aed0cfa09a45264a6d8c0a3bac2134a3d805200324fec39f200207624e1c7fd11d61fc24c0c7bd116d07ae1c4837f130207ac007826c93030e241bf800d12ba0784030808b04d125761c4837f04c9199616d8b328cc719943038662925b1eac3d3862b0e3123fe59e8b3b07c62d0a432c8b910c120f600c800c8f83008437ac01504a10e9e1c483850492093c0098ef883631eb43d487a715422a7451e87a70f5a2a743d48aa120321e9c3d58a9f0dea257417c81c9074e2a0c29c87ad153a128447f87c100ee029404e8981125a0a4c80b87e10fc61f943dc87bb0f7a1ff43f9883d112206c409f47c191fe1e9c3d58a9f0f522a844e186cf14da1bd44ae82f90f5a2a741d38a830c7214e425085fd0be60e241bf846704da0e5c0ea81e107e227f44328291044e1f0441349c38f4e1eac54f86f512ba0be43d68a9d074e2a0c31c853909421ea4550879d0bfa17cc396867b11b62a143de886111fe0fc44e1839708cd23fe3d386f512ba0e9c5418031006a403c49646f591fe1e9c3d68a9d0f562a7c1d38a830c7214e43d48aa10f3a0e241bf8f811f22044c0878a6d13020c94179872d0dea235413687b903aa3f327c8c8ff0f4e1eac54f87a915421b3c0898a6c9f031e9c3d68a9d0f5228f45504a8d848607ca4e1c0770f4e1eb454e87ab153e0e9c54186390a7212843ce82f90e5a235c3dd86f503921f8c4c08099125a0a4c07446f580ee1e9c3d68a9d0f562a7c1d38a830c7214e43d48aa10dea19ec496809d150923fe3d387ad153a1eac54f83a7150618e43d48aa111fe2a3436689c31f02280c51ec67d14793e061dc8f970c3630ea4e1c7a90f4e2a843d58a9f151a1eb454e83a7150618e447f85fd0bf217cc1c2867b150a1174233806d00ee19f451e809d01460294496898113860bdc17c89fd12ba00340248f76874f1e9c3d68a9d0f522a841d3901887531eac3d4861b0dd50e9e3d387ad153a0ea44fe83a700621ea455085f9070a19f451e900f125a00cc8164a958c2a1eac3d486ea8a5f005c00643a9874e00c43d387ab153e1eb454e87a9154223fc2fe85f90be60e1433e902f147a403c49683a908ba119c20d841300da01dc05180a50c6e260429786f50d9e29b47c08fda8a5f1e9c3d58a9f11fe14bc54a83cf00191bd63d487a715420cac2d087ad153a129414981cb0f562a7c3ce838b0de9270e3d487a715420cac2d087ad153a129414981cb0f562a7c3ce838b0d9a14d437ac72d11aa235c3dc87bb0ffa1f8c447818b01ca178c0a581a901663f544e143a98f4e1ea4550902f0f562a7c3ce8397074a2a3436685350b360ea431b872d11aa1ee443d84e087531ea43d38aa107521eb454e83a7006219f451e88ff0bfa17e41c4838506fe1064127802d205609a21d3c7a70f562a7c3d68a9d0f522a842fe85f907120e1480d86370c7627f41d3841b04a219f433d861f147a2a140f083a514da1bd43678b44874f1e9c3d68a9d0f522a8480c87a70f5a2a743d58a9f203618ec4fe8059125a016c4ae8053009a408480f88ff0bfa17cc1c5837f2052119c23183a5074e40c47c88a3d00f2260481ac19f2067)) (q (ReplayFast.packedGroup 6 0x2c84485838506fe06a41b4832b064a0ca44d18a7914b6063c08c852d013207b449b849f15d600c401a803315a6289c7ce8fdb03c23f44328802d15cd06a63d387ab0f5a2c7c111896505f214f403b87a916421e741c581a90bbe16842cd859f13462c040f6818f0232029404d8a7914b624dc367828b11d63f544f688d70e5a18dc575803500662b4c7ce8a2695d707240a080e9152b1fcc46c87e291af072446b88dd0f761efc3f1883b0fee03941b681ad027923ae3d487a70f5a2c843d58b1f023229e436789650bf200ac01180291f861c545698a95006a2d120d4c7a70f561eb458f822312ca0be429e879d035200ac01180290e2a18dc475872b0e5a1bdc36282091ed523ae3d387ab0f5a2c7c111896505f214f40e480770f522c843ce85f90bd60e2c1bb88d511ba1ee43df87fd0fee063409e89a3031e06f44f6812f161a148c25e900d11d623a6580811914f11c562fe85f907120e1412784191dd508263d687a70bf217ac1c283770a520bac5868131036106a63d387ab0f5a2c7c11189650a7a072403b879d0bfa17e42f985eb07160ddc0e089ed0352082438a812f161a414c248852315ea20e447484cb09e22c5c22e81ed083e305c5c68fd7167602dc4d18099126d23a600082230f521e9c3d68b210f562c7c580811f0d9a063c5e581a1172520e62fe85f320623c9430d845c8e2b1e9c3d587ad163e088c4b282f90a7a072403b87a916421e742f985eb175204f47b587f10d8a1ee43fe88e9031a1dec4d18741031e16345cc8563162d08263d387ad0bd60ddc1c581c113da1eac58f822312ca0be429e81c90f522c843ce820908aa1c54586812f16da04f43f887f30f721eec826883b1346063c052809b1732296c49b81a705160db238ac7a70f5a17ac1bb838b038227b43d58b1f0446259417c853d0f3a17e482985230a5212f437b87150d8a13cc394900b16011c562f585f90f4e1eb4111896506ee0e2c0e089ed20a614a437b8523000e1eac58f82f90a7a072403b87a91642242c3ce85fd1ed604b40d888390e2a134482a8fab041600bc018814120921fc43678aeaa0ab1e9c3d6890b0ce210fa829c7ad0f4e17f41c5838907a6009c1e78af502022b4c49b8035016e2cba104c7a70f5a17ac1bb838b038227b4003822312ca242c3d58389070a08247b5812f161a414c21c843b107218243068027005a0f3c775865b049d414e00387a70f5a242c1e988390ce210f27b5c7a70f561eb458f822312ca0be429e81c900ee1ea45908bb3027a1b3436787f116022bae53c87b902321ff40c689a290731e9c3d685eb06ee0e2c0e089ed0f522c843d58b1f0bf2148c265858116021b345e58b9303422eca0d4c7a70f5a17ac1bb838b038227b43d48b210f562c7c2fe85f90b7a17142e08b1715ea2c341e985230922132c2c0842d160208243668bcb03522e4a419c6190cb520863d487a70f5a2c843d58b1f0d9a1b3c580811314f11f86479883284470e241c2837f06ee3e3c00780770f5a1e9c3d48b2112161eac58f8223001a0124025903d0086008c5138663141e27b449b82f716522ebc5c8828f035a06847b58bc9031e268a1a0c58b0e821dea111c38b0f521e9c3d68b210bd60ddc03481c113da088c4d18091011e2bac0f64223838a01a401880770f521e9c3d68b210f562c7c3ce838906ee1684195818d0ffa1ee441088390fc2296c8298a2705ee0a241b68349068e0d0453481b115720a040fc82a90446075c53c50538f4e1eb402d805515a624dc14590528fc31ea43d387ad164216840e28077031a1ff43dc87e100d200c41c4837f06ee022c049893703da127c0748285051e29a45138281045a0992829c7ad0f4e128c0e387e10bf20e140748031006a41467bb89648b2b16540c5504f8f5a1e9c2fe85f307160e241bf845f086601c4039842f162e03fc0cf8fd515ea24dc4d189ed016e05445b8504d8bfa17cc3fe818d00ee119a61acc2317661eb43d385f90bd630d4291904b8a0e2c32824c2f90e52411e0a088dd208b22543fb4a3d80e228f201bc63d006d3e063d687a70c5e09f4350418d8656063260bc7ad0f4e12742498af491ff3e0447f8c0f07ce305a821c7ad0f56085431d866318753c761648122941f1eb43d38a0f0c723c72507c7ad0f4e283c5694a138c76284a81ac5f307160dfc81a811ea0831fcc46c888ea07f135408f47bd8f7a1f9281ec5f90bd60e2c1c283771eee008c0e0503b803e0eea7e8c01f1fa140e60a089c30319232e47188caa06f01ac7ea50318f561ea41668fcd03da257459d4fcd8c3a1bb27c0c8ff07d63e0278dc5f90bfa104c3d687ab0f5218543318f1b15cd2cee3d687a90f4e2cec7e68b20a05f0acc3765029802e405e036800c9f1b040c49b4f1d8c7e289a4b1c61d03e9082600483a9202e40a44b1902d1f1a07b41c48385205e094412782091e3a3d7a617cc1b088a30ba817c5fd0bf2106c33d8eea941f18ec507502d8f561ea4087810d0ddd00de01b8b42a0532a544b14f8d8f521e9c2fe85f907160e241c28f8d005604047bb893912ce2a54810c7a90f4e1eac59187ad164217f42fc841b15b218e401a8b429f1b1ea43d387ab16461eb459085fd0bf2104c54a8f8d15b1405e0128027202e181c80d501f8a52406280dc7ab0f521e9c2fc85eb070a0ddc16682ad0dde) (ReplayFast.packedGroup 6 0x6244858385001a00a44758f1d048d06263d387ad0bfa0e241c581a9020624dc10485f9070a40c45a28189144e00cc82842098f4e1eb407089a30f522c843d58b1f0d9a1b3c474418d80de3c420c4c7a70f5a17f41c4838b0352040c49b859f20621ea459087ab163e063453c86cf168a2d9406f8b930be606a41bf838b0f4e1eb407089a3033e01bc8188b6503da242c1c4826d089a00740f28c19001a0eec278802b186903860d487a90f4e1eb459087ab163e17f41c58389070a0dfc1bb818902063e3c49b896501c207b403d8b2d0066289c8188b650d9e29e459d818d87120dfc5ec40e18be603840d485fd08c506263d387ad00620824580818912ca1ea459085a106560ae43d58b1f0a7a063215dcbc108922d320c4c2b901c21ea43d387ad16420cac2d081c703521eac58f85fd0be60e241bf811314f206243ff87bb10620aec0ea826d1e590ae607081a90f5a1e9c2fe85f30bd60e2c1bb814b037a27b40a7815115722c5c2c48b9d12ca208441c84f116ca3064616845f088e07b2104c0e10f521e9c3d68b21065616843d58b1f0f3a17cc2f5838b06ee1b3429a8209029606f44f68151162e16342c48741097a1dec47687bb10fa137a104c7a70f561eb458f85350f522c8436680e1065616840e381a90bfa17cc0c487ff0f7621f4270839708be07b4818844d16c906360e382f90282270c0c440e18f4e1eac3d68b1f04122c0429a87a916421b340c680e100e6052c19585a1038e05fc485879d00220624006811f0ffa012402587b9144e283c46a82f70e5908260c680e10f5a1e9c15c8b170b0201cc52d81a90bfa17e42f9820909fe119c81842098f5a1e9c48585f90bd60e2c1bb8015001a008c01381c10a4627b4586812f12ca208427e8c34831b1eb43d380e1029606341048b00831b1e9c3d587ad163e0e241bb837f070a3e3c4b282f90a7a17f41c581a9020624dc3d48b21065616840e3879d0bf21b340c681890f721ffc3f888d50f760504396887d006a18dc2708ad3072e106a104c7a70f5a0e241bb837f070a296c7c789650bfa0e2c0d48103126e038415c8b170b0201cc48585f90bd60ea400685b70bba00cc5138f9d051619242918209161a04bc4f645dd8f4e1eb42fe8389071606a408189370bf22cb4111807b1f862a0a2dbc7a70f5a0e241bb837f070a3e3c4b285fd071606a408189370bf217ac5698eeb006a0a2c5a0852320962cf21d4c7a70f5a0e241bb837f070a296c7c789650bfa0e2c0d48103126e038415c8b170b020ea45698035020e2d021d6c84507450ea63d587a90bfa17e42f983ad083613fc08d86150dd90ae607080730f521e9c3d68b21065605fc48587ab163e1e742fc85eb07160e241c2837f06ee15541d485dd0b7216f42db8af513da2c340e080cd090214a437b817b001a2e640088f8f12ca1c5417c86370c4a1cac38c88d505521ee453c882f0d9e0ae21d4c55501c201cc0bf81770296107452d87a90f4e1eb4590832b0b42071c0d4890b0bfa17cc0c487fb0f86221c2b284bd07521834104800d003a007c2338262841317ac1bb838b03821eb43d587a70bf240f4015802912ca148c38b8208875317ac1bb838b01c201cc0bf8177038206a43d687a7121617f42f9843d087e119c0668341803e0032070c1a90f5a1e9c2f5838b06ee06f44f68341162e05442de8b4d075225943d387ab0f5a2c7c17c853d0f522c8419585a1038e06a43ce85fd07160e240c487fd0f721fc444681410bc600c40708f8c87531e9c3d683770bd60e2c0de89ed02a206a42fe85f310422f2c81883a908cd0d063d487a70f5a2c8419585a1038e06a42fe85f31692305c4b2882103122f2c40190310f7e23bc1a08466982f296c3d387ad06ee17ac1c581bd024e27b25cec7a70f5a0ddc2f58a5b071606f44f687a916421eac58f879d0bf217cc29e82f9025e04b458681b1099614942c586f70e822e7436782a914f12e7619585a10ef6404c394426386fe0e24131859e9693041452d4341865616843ce85f30bd61b1430d8b590681296e0d48b490f4e1eb40d4837f0712305c1368a5b04b62e727ebc61f07713f562fe85f307120dfc0398f6b84d23cb6231859e982f075460b87b9105e1ea43d387ad16420cac3d58b1f05760b2453c4f2580e2003215dc6cf05e60aea0c6c7a70f5a17f41c4838b0352040c49b887b0ffa1ea459085a1038e1eac58f85f30d9a14d40c684e100f60e5c2338a82982f1e9c3d681c70f562c7c3f88c1712ca14f417c813c982f1e9c3d68c1714f220841668bb29dcb2c3437e81b0982f1ea43d387ad16421eac58f86cf056606a42fe85f317661bbc8188ba989fa119a5ccc7ab0f4e3b92412c7f5117220925c6c1c92071166e3d487a70f5a2c842d0859b134604645804b598f561ea479648d78a5a14ba328c83b06d914b61c58069206d06a60d487ad0f4e242c00b852d0019167e59d81ec8a5b01ac7ac449f8c2e196a1b4c7ad0f4e17f47d586a486531eb43d587a707120e14311865b0c1218645ac86a0864b0e241bb8fa28517001c00087ad0f4e1eac2f5838b07120e141bb802b005a0704127824713da189c30c90530cb62c347d6812f15ea02dc5b64223800e00043d687a70bd60e2c1bb8fad00562bd459781c1016e27b20d4c7a70f561eb458f822312ca0be429e80770f52))) (q (q (ReplayFast.packedGroup 6 0x198c11c801100be00342fe8389071603fc3d687a70bd60ddc03687bb8922125e14086a486531ea43d385eb06ee0e2c0e089ef0f5a1eac00880470cc608e402a893917021ea43d3838906ee02d41408a6a808f1ea43d385eb06ee0e2c0e089ef008a24342fe8b9118422ebc0d08bc9001a01cc19440458f521e9c3d58b2301c21e741c585f90bd60ddc0238ad9094218e429c84970062009c0e089ef008a30845d787bf12ce010c0248939145a0a4c17b86af116e22e446d87bb0e551efe0e287a90f4e1eac591853901c218e43ce85f90bd60be40978b110a521bdc823872a808b1ea43d385eb06ee0e2c24b81c113de0714013803101c21eac591804715b218e425087ad0f3a0114331893900920a4c4b386af0f521e9c3d58b2305f214e4070863909421e742fc85eb116e22ec45c889511b61fd4431872b027e0fbc3ddc6f70a1a1eea24bc0e10f521e9c3d58b23008e2b6431c838b0bfa17e41c48385020224e40a48967006a01345a14329985612442378af8809b1eb43d583290cc5011e3d685fd0bf2125c1e580470832188c3fd8faa808f125c1e580e10f4e1ea40238939094a0a4c0e587ab16461e741c585f90bd60ddc018804d00960704516896713de18ec17b853d0d5e22dc45c88db0fea1cac09f86f70f7d1fee3d687ab0bfa17e41c483770832104c30b8fa30cb91fc63d387ad0d49125e3d487a715f2125c02389390f5a0e2c2fc85eb070a0ddc0a481c112ce27bc05b8b2f00661a941928a2c892f038424b87a70f52011c49c829303961eac591879d071617ac1bb8031009a070451689ef0c7602dc35780e70fbf22ec3e1c8950fcd011e1c585fd07123c8a022c7ad0f560e2c2fe83890202011c022866281cb0a4c25280e48f7f04bc3ddc529162119263d587ad1e9116f63d587a70c4a1c5a2ccc939142628b2296c7a90f4e14b4035806913de26445e44565801a022c04683a987522982238c2f705f228b402d896687531ea43d380e1044719fc57640938f521e9c48685fd0be640c40498f3f0c0e182430d822320521172049c0930f521e9c1c585fd07120e1400085dd08e200b40158027048e040449c86490c2a0ea2238c7a90f4e17f42fc8f3f0c0e186c30a841115b223fc012901a86c72a84145c71b0571024e049828b1e7d0296008800c812740c43d487a7121a005c04980a5001906e630a81878c4a184a052d03103721e9c3d4809d127202944d2801700ee0e241bf8363083a038425281cb0f521e9c3d58b230bf217ac81e89ef08e22be42168b1b0b3216f40a881870ff620144798843110e225c2b28fd9097a2c441e9852288e303842528293039602dc2e280e50fbe23cc438847086c7047416a8264837303843d387a92062027449c84a5052602944d28093002e01dc486838b0bd60ddc3df81b9029614bc3dd861506c61f0c57c8185038227ba3e1c7ad0f5617f42f584910c460f2c32d4363871617e41c280230056052478d84fd023d06160e580b70b8a03943ef87e511e622e4403880103660d8c0c247bb8f521e9c3d58b2301c20e2c2fe85eb07120e141bb8649006e00940118249092207045168af913de18ec05b8b9083731eec0dc47bf8f561ea42fe85f305aa117427e86ee8f771ea43d387bf16360e2c2f583770c6e1eec0de89ee8f7f17cc2f588390b111eee07084a50526072c3ce859902a2061c40187b9912a1cb645d86ae83731ea43d3890d001a1ea43d387ab164603841c585fd0bd60e241c283770c9200dc0128023049212445168af90c762e440dc8715816e27ba01bc0e10f521e9c2fe85f907120e141288419145a00dc56c46498f521e9c3d58b2301c20e2c2fc8389070a00b40138249029228b450989668bbb187453245b781c21ea43d3867d00f226922cdc391002a0fe41db44e18be6119a22fc61b16b10ae63d487a720320ae458843b98c4e106a1d4c7ad0f56189c32e42b982622ed2111c5fd0be6088c30942098412267c4c7815d12ed082610489d102a22ad2145c38906fe187413642238c36119a104c157029e27a20d4c61b0c250456316869e81c31eb43d385fd0be60e2c1c4837f121606a407089a3033e04540088223205a40c41048027001a01bc82780ff07f2017a104c37f035217cc1c587a70f5a03844d1822320620454008819f121617f4104800d00e6118a104c7a70f561eb458f80e113460824111902d12ca072408a80310f3a14f482486f70bf217ac1c28377004a0bac2948ee48447045410481a907161e9c3d685fd0bd60e241bb82230046009407f8b93038224dc4f680b5050229a2111c37f035217cc1c587a70f5a03844d181150022067c48581899faa003208ac2090352045415c8b64822b06240d485f30f521eac2fe811517521bba08ac7a70f5a03844d181a90be604548168189121617f408c83a9044640d423142238f4e1eb44b285fd07120e2c0d48103126e0a2c5138eeb0066088a1d4c7ad0f4e06a42f980e113460464580859b022a1eac58f902d12ca0be429e81890412242c3ce85fd0bf2119c1cb861b09c20ee443d84190f7218dc46a872c822b1eac3d48115022e1bba15cc1890f4e1eb42fe8389071606a40818937041217cc5a280df17260ae400f846685731e9c3d685fd07120e2c0d48103126e08245a285f306fe03844d1819f00de40744b28033144e) (ReplayFast.packedGroup 6 0xcc17582011459024e00b812280a3011402880370f521e9c3d58b2301c20e2c2f58389070a0ddc049863b145a094402c805b1272259c0e089ef016a02dc5358af91dc20f241b14093808a1ea43d3838b0bf20e140498967013e0522049c7a90f4e1eac591853d0125027e02280370f521e9c1c585eb06ee004402b893903822ebc4f781a1016e2f2457c8fad0a5a3f52049c09f0062177c049409f80a21ea43d387ab164603841c585fd07120e1408082510b31024e3d487a70f562c8c17c8b2901c21e745a1814105221ee43fb4045806e0ef43d487a70f562c8c0708ad9094218e429c809f07de218445c87f502c22ca4022896705f20502022c7a70f52011453d80e10f562c8c56c8639013e058459484a10a7200dc1de83ef10be2364447879d071617ac1bb8113021a07045d78b05134a27bc0d7859d0bc5011604f80e10f521e9c3d58b2315b218e40b08b4300a20044594809318762f4c2508539006e0ef41f78863112a20fc022890d0f3a0e2c2fe85eb07120ddc17982b7001a07045d7852d13de06b407f836d052624e20b0c7ab0f5a00dc31380450f521e9c48683db0cc6038456c84a1164614e41de863907de218445c87f510c6225445d883f11ba024c1c585f90bd60e141bb81c113de07140b0851d030a2d140a48b4712ce1c9c0a041858f521e9c2f58377071607044f781c500a201143d58b23121a03843ce8385002208e4006895d05d62984550828d05de0d1c1b68b3b04ba0c9c12c8aed134a02445a741618f521e9c3d58b2301c21e742fc85eb0a4a1bdc395836b0d5d027e3d487a715b20e2c2fe85f907120e140188101127200d40a48966811f2e4c5c88723172d014602887a70f5217f41c4838b011e040449c81cb006e0ef42fc85eb070a0ddc0a481c112ce27bc01a803315b228b404f83c915f21fc405b8b6d025a2a841008280813f1ea43d387ab164614f417c8093070a0ddc588812f0b822ecc09e87ef11e6220428886f70e4640645d78aa1150a0baa028c08f0f521e9c3d58b23071617e41c2814912ce14f417c80e10f4e1ea42fe83890716023c0808939094a0a4c00e80450f562c8c09d8aeb00a218dc31c863b20422b640c48a2c80a31e9c3d485fd07120e2c04781011272007401b8045168601441fb8160811f07543d487a70f562c8c0708031011e0a440c2805900ae28b44b3863b05ee027c0e4853d104a05020c2c08f006e0fe42ef82910062007402287a90f4e1eac59180e11272061431d8a2d00b6259c17c853d15d6058603b87a90f4e24342fe85f302c2119c4d2807b15d906163d387a91272072c04785df052200c40ea87ab164603843ce86af116e22f445c88430fea209c04f8a2d00b6259c17c900e813f0bdc113408f806200dc1de87a90f4e1eac59180e10f3a2b6425086390a720fbc43188951176023c49c82930d5d023e1c585fd071203fc01b805101c21ea43d387ab16462b6431c801d008a2434006852d175d01463d687ab0c4e20ca023c6311e0100de04787a70f5217f41c4838b008e040449c87ad0f56027c01b8617030a18a432d87ad0f4e1ea42fe83890716011c0808939013e00dc04786170f560614314865d0c6e014407084a505262c8c3ce85f90bd60da43578201116e2a8445c82ef04c6236c7e18b050a6a1cac37b901e830b023c3d387a90bfa0e241c58047020224e401b86170f5a1eac1c28247200d027e2fe8389008e17e41bb809f08322a14311828106d1027e02887a70f5217f41c4838b008e040449c87ab1646038456c8639013e2e445a180df16c5027e047861f0c91023e02887a70f5217f402387ad0f5617e4209808f15b223fc30c8f48811f17f43d487a70be6119c7fd8aec80a301143d487a7121a014446b89ee80a301143d487a7121a005c80b87a90f4e01444d2807701c217f41c4838b008e040449c84a5052617ac2488af91eae0612028c0450f521e9c4868051001a028404f83a880a31e9c3d480e1011e02441118a60808f1ea43d387ab1646038401880470c7218ec56c8a2d0522016c02c896712720be429e84a515d61e9c3d480e10f562c8c023863915b218ec51680591272016c02985fd0bf218dc208804500a2062603b87a90f4e24340b089a50b6e01ec5308aed03c20e940914161871617cc1bf8189033d014603b80e10f4e1ea43d58b23008e18e456c863b145a016449c84a500b6259c29e82f90392014c2fe85f90c6e10441488031008a24341c585f30bd60dfc0a087f311b21f8c0738051001a047c81a819f0922058438a8af880a301dc3d487a707120dfc1d285e0808f1ea43d387ab16460ca423883290522011c20585df0f4e1ea40288939039600c42b288950fce03a43df88bd1086209c3fb87ab16461cb4516805b201e259a3dfc0e10f3a1aba396c0770f521e9c2fe85f307120dfc11381d508ce17861368aed00fa29822b2c3290bbe0a44070879d0e59014619480450f521e9c486838b0bfa0e24028856501fd177e01887a90f4e1eac59180e1071617f41c485e10bbe129424e893915da03fc02c8057013a026c03b8a2d12ce29844d282f7064e2e32023c5fd0bf20ca42088015008d0a4607087a90f4e0a441498a2d00b224e2194c7a90f4e2b64018838b0bd60ddc0e089ef0652259c3fd87bf175d1fee3d387a90652011448687ad0f56)) (q (ReplayFast.packedGroup 6 0x1e0e3d487828f031ea43c0477f8f521dfa3bec7a90ef90d8e0e9836284c70e3c1314225844a0db441d882391b2208a420c36d0bc63e9c4204837906e0db2421c36d10862102473c62d091a239601583dc91af01a407580aa91ab08740fe48cf8cda14142af8f0e917b11141cf48bb950a019c3d687ab0cba293457348b78552047245ac273116a20a6479882891470f0c44fceef1019226644c86048f6b1ed42158555113e134e1ca84d28fff104400a8418893f127c3d587a70ffd227e2808ef29137408c1e248979e1610aa1d6c85111c20eb244ad0250785221e811839e8ffb1ea43d387fc9103019c3d587a70bf217ac776487f87c621f626b83a0908b0f8c1cd482f8a1a0f1a3f3c82f0e591f8e4de80b71251148616482ac893f1eac3d3849f15ee06c224fc6f90e022a2a033c62f0c5a1f8c24f80b30a4217e42f5862b0fce019a3f1c49f016618ac03388450fc521ee1c585fd0712040400780fe90e3270405b892a90c71c8c383486193a602dc498474b8f5a1d2c430863f0c762b1a430c7ad0f562bcc31e8ac8905f20bc373485f843e07f2429c581087d2116290860d10731ea43d3857f0ed11f9e29487e6906722cc46748319166239a417c7010f7d14863168520904b009c00645218c5e1482400c02500191ffe4008af08e971eb43d5874a8ea31eb43d587508ffb16143b447ef984e1fbc62247f58f561fd2290c62b0a42301a3fac7fd144618e450646e78f561b9c41245218bf217ac290838506ee0bac3ff82ad05921eb43d4895d105e1fd45ef482f94762a3c33e8a92904f111479447ef8a0a30e2373c7ab0fde2c2437348258fde2b3431d8a0a90170774353c6050d4e202a410c821202a2f1a410c5610abe2f0240fc7ad0f52038458a8747155d1fee47087fa900f3ba442348059fee0e8a401c8e310a60f1a3adc75b0f671ecc47247fd8f5a1eac5678b130c7e28820efc21d03bd1fee405821d03b11fce3f987fd18491fce3fd87f28fef1ea43fb876a90032a1c37d8aee8fff1fec3fecc1f0a122e9a3fdc5050a1a2eaa3f7c7ad0fdd1fde18e8f588bbf1eb43d587a90bbd1fd616d8ba48fe730dc2838bb48fe321641e347ef943a2c24565472d8f561e9c0708a0f0e5a18f456b47e78c1e160426947e5913e18123dfc7ad0f561efc54c8a7f0c762a023f1c38506fe0ddc18f85648f7f1eb43d589f913f618e44f947b99e6e07f224fcb810c5e18b4315862317fe127c30783a717da301c1c48377070a0dfc5ee87ad0f5617e42f58ba50a520bac16d850d0ea32a3c4fb863b15211d2e50b8a190c722822396c7ab0f4e283c515471588d210aa373c639143d1abe6208c3708be306a324c8a30c09178644d86048bbf2c74512863f15a116f63a9874d006d16de3a8874b006d06b60d683b68b33183c303801b076d159617582b089c311145df42bb883a0aec2b184e08ab70f8c1cf452d947e1d4c522451194821d1c52a44e188922da226ec2c91e61127e24f806700de3d62250cae115ba19f4522449f80e63d62238c6051de20f0a033c60d0bfa17ac033862d0921019e3d687a707120ddc352869f0c5e0a02032c0670002019220bc1c705ea050220ac6e70c250fb614f80fe8753050c091436b872a05f426985d503810526024814886c712e41538100865310542fb841685e70cfc3c142ef894e3eda15cc4af0b4a1802148c7a50d5d0a360e881c085170a7c1344263802a185c54f425d8bca17a423142238a8217442548600835f00442fa85e506a606f40e0816d1df1061600e8fc681e30e5427984d0809b0be429e85e3208204f201cc02301e208ec0304037807200dc3d487a70bfa17e40c280230056104c56c804d11fd06160c28017006e01a43d487a7121a00320c2c38906fe0614134859e830b17f42708039806e007c01c806900e217f42f9838906fe3daa01cc7a90f4e243401c800c80b7207c0fe403987160e1401b85f9004605240148039013e185c3d687ab0bd60e241bb805b05d6189432e85bd048e148c16484f10245016e3d387a907160e1401b85f9004605244b38039013e1eac550828b0f561e9c2fc85eb0a52189438c40398f521e9c3d58b23121a03842fe85f9030a016c01c86390c762b645168ffd083100e602d81850f521e9c486801f001a00dc3d487a7071617f42fc8389070a008c0148b430832093c0a48ad9145a00e44b341ad801a008c20c405b830a00dc05987a90f4e1eac59180e1071617f42fc85f306fe01a4037819f134a071c5ff86390c762b64516841900b200c4148805b1272259c25282f90a7a039c3f288b90fea05020c4c463076906161cb80370f521e9c3d58b23121a03843ce838b0be617ac1bf83bd0056062456c84a10c7214e41f68b2910be218446c88b9111e21fc0c28f33001a2d8c03780711792067c61589a50306178c2ad8b1b0b1212f427884dd1609061600a8021030906261fc87a70f5200dc0158185004224341c585f306fe3ccc006806f033e0e141648f7e830b1ea43d387ab164603841c4838504a228b431d8bfe813f1eb43d580518c4e01161fb849e806f2e0401b838b0bf20e1402280510806052404f4161802e3fa204fc7a90f4e259c3d387a90bfa0e241c58037008a01442018101127217ac1c28377038227bc05a80b714d62be41e48b110b7a04bc15c8b331542) (q (ReplayFast.packedGroup 6 0x221e44383c2a06f07b43a28428a06b0c0439e5031833e0cdc0914fc98bde179c2a585451f9140b62d790298662067a810c5a30b19407e01083b6a03b0cec134501b871a0b7c11b8210a03300b410950158a8e14fc1ea501380363ec25c2c8a111392e0e5c18b850c0119063918640a01f0a64081500d8e421c1a805c505078d3ff6305800c9ff7174c2924baf90d6109a5d6cbaf175a0e327f4c7d710dd3f7e16482ae9fbb14047edc4d5099d3f662c184d29faf11740564c17888a305a7eac4690d513f462fa845c9f8f0e547f44fc3872a3f8a7e0c1bd01b53ee619a829507193ede31683d89f5b1dbc3b585a71de52d865b08b5f07193eae39186449f4f135c36d4fa38e461b5a7cec4b11f753e6e224844519ad3e5e1618a5a92cb2274302886b10b225927c7c83310353dae3148f6a9a2b34541f28c4c9f1b11bc2134f8984a607ca7c2c50507893dfe25583d89ed708bc1074f5787d622f27a5c2cb05590fb625983ec9def006477b4f49855e1d843794f378c0e0f62799c62707b13cb6016802b1a712c862378b209e47135477a4ad788162b5a78ec44514153c6e0828dd89b1b04146c740b1820a3632056c0b1000602b278ac4d1099e144c5c64f1188ee2bba787c76f0ed20ccc3c24f0d8402198a780c7930a513bce19c87849de31a5c3314eed8c5e100c11c83d907b6083c10885130d2e198c775c3010e753b9623b83fb07b13b8600f84f1076a1104214855509a1375e27884ce9af313ac268496588de2592622ce0f020a37224b2c965078530e6034852e986b14a42694c27888a309644e860510d6213460bc4290aaa305a610c5010789305e26884d50745285e16d81ff0e1209bc50b4bdf8c2e0fdc1db4a0b95721814234884d14152f662c184d0979713c426784d1076a144c1f98b8c979318b45474bc78c4e2b1a5dfc501099d2ece185873a97570e545d4c66f174f188c3094b9d87be0eda5c6c5690aea18025acc541099d2d3e2b48b4d89da13425a4c5ad09a12d0e27484d0967b13bc2674b3b885615542694a7b913a1814435884d14f52cb626283a2965303b40534b23820e35e2590c933105d2c7e3028b1b88de1fc258bc1091bad2c4618e88f2961b04246ec4b0990b20f12582c10719f12c060838d8e95f319bc0d44af78c5209dc57ac233041d2bce30a861295e300541fc8fb095df0fcc1ec4aed8c4e0fdc1ec4ae78436076256cc1071b3d2b5e00a88e895a7129c1db4acb8c4e2b2a568c1071b192b3e16d81fe959b0f7c26a88e895970fdc1ed4ac992660f12563c66f151d2ae62228a6c956b19bc5484aa19fee22f254fc617003623a41db853f0b56180254cc65f0cb60c2c549c5430e752a463118a8f871e185c3094a8784362062541c3e307892a0616b82b094ff0c3c1554a7b874613142144a7987ce0f12535c42708d20f641ef88bc94d3008430f825314d208540f94a69888219fc1db83df0c85299611681ee8db31c8c36c4a6188de3c342134a5b862e0aba4c7c61f131d29362598100948b15440914a3f820e360a51dc7930d3d28b63178277145708a41074a2788b60eea512c3590381288622284d70735287e22480df0109287615986f094330b344c84a138956284a50bc7870d51284e1528fba941f08840ec4a0d84fa083a505c3d907be0e7a504c26f0d561a8a4fdc4451e2a109a4fcc84911421a224f9c06b003627be1c7800c83530e3c0d449ed8e4627a62f088cb0e0d274e33783910c5a3d7a4e8c2d70a41270e0848de893830b244c849bd820e369a4d2c7710d561a0a4d1c2cb1321267e30f80210775264618e82ae931f00840fb496788de0f14785842692cb109c1ef8441076d257643983a291e701ac0c7817a91c700647f448e1821237b246cc30f0561233617d82ea9187041c6d248bf88de0f1a45cc18f002e04920c4c38f031101360e4804c9167019c7d548af80ce3d2a429c07310a5105e29b841682930c240a443a980220ea2453c7ab1fb922261818f88906b0a747e046598f561962395c7a30e55062e0e3818a8f1b1e7c3c647298f461ca2074c1cb01d105060e48140827b072409e413f839204fa3bdc7a10ef51f5e41a87d68f9b20d43e647d591121f523e5c8890f9520ae45c882a91072364441410b91e6042a452c8b31185228646688ae8fa723343e9489191c6229a3e3c8e30f8d223e47088be911b23844524605914218122f1c8910bc5222e44785e2907f22342f147e99116178a1b6c83f06d9042e3f4810a92731eb403387a70d3d24de1c78f32836707140d940e78396039a146c5d505190bbe2e582ee92631eac7cd42f38f520bca1f6c1d307d924ae0108fd692530cbc7e24039802600e22eec01d0bb903960e580e4921b0e3c81d436980ce0da2485c38f1fa123be1c78fb891db073c7ef48eb86063f6a474c38f1f2d20ee3d48f848207074c08140fd83a603f2080c1d302010ede1c783b681ff074c07f419f839e067a21dc393087507060e681c0837b07340de43b5871e0ed21ddc38f0775133e1ca84ce899b0e5426643b3871e0eca1edc39107b50f5e1c883d687b30e441ec44d1872a134221bc393086d10fe1c9843e88730e4c21c443d872610f23c2c7a90f091cfe3d5873e8e7b1eac39e473b8f561cea39cc7ab0e711cde3d58736837707340dd41bf839a06fa3cdc7a70f35) (ReplayFast.packedGroup 6 0x6c2788fb0816b023c3b981eb07be1eb43d584410d02062c52b80b514060eda05ac38906fe09947f980b48317023c0f580e10e8a1d042f985eb06fe0ddc0c5814b0b1a0c7c40f418b8c6e0f7c0f58441011e1a0431f84a30ee619a407087ab0f52062c2e184e1088a06cc8178c2c89c303846158c10836718dc1ef81eb0882023c340863f0946038427087430cd20fac222844d183a2d7459f880b072201ac0138f4717a1062e31b83df03d6110404786810c7e128c27085950a72126c3bb879d107e06cc7b4818a8b2b2c942228b2689c313845e044a38f5a0edc5018b0313e1062e3a083df03d6038404787450eee1de431f84a30ee618dc03387ab0f52062c1f58445183a30b459f86eb004e419c1ed418b81c2019c3d687ab0f521e9c6088c1908921bac0c590670e2e265c37c8c2e8947110431b87ad0fea2664581818b089a112460841b3811e1ddc29c879d0936224c31f84410ee607ac07087450e820f7c31b87ad0bf217cc2f581b30946161c3fa8b03185e1be42928b06894718fc047844103d603843a283df0c6e1eb42fc85eb070a0ddc1ca84a302ce05ac3fa8b03185e1bec37c8a97160e0bac29484d1005a045c00644a38c7e1104047877303d603843a287470e820f7c31b87ad0f561ea44ff881f160630bc37c8aad20ce1bac5548399183106ce46e88f701c21bdc39483650f1d023e33481eb01c21d041ef86370f5a1eac3d4879d0be617ac2ef8b1d0a72023c2c38b150e9216f42dd882111322adc0a588ad0d061a14220849b0b2e2c0c0d986f70b2a26840b184a313d516560e3832700fe1652251c79d038a0d347e741b38f5a1ea42f580e10f562c742fc8c2f0df2149458540b5985a111460c408f8f521eb40f5890900ce184c31b83df0bbe19ec3a085fd0be60e241bf83770b6e2adc18f808f016a1bd4134846314b21f0457240b58cd20f7c1c4838511fe09441cb901f0d5e11047ad8898811f1ea43d587ad163a0f7c03385eb07120e141bb80b5049e09440168ff307b2123434d81c1104a023c5298a66816b052c3d687a901c20f7c03385eb06ee00c401383d9091a1a6c0e0882514ce27ac49a834b0b8e128c05a8285036516de3d487ad03d6242403386130e8218dc1ef85df0f562c7433d86690be617ac1bb85b70b7a178444c8b15112222b42c686830d0a110412988351452009c1ed83d920ce123434d86eb03822094502808f14a727ac05a8934945318dc1c4838504a229a459c483587be177c31b8389070a1f0447f8a6904a11f0637a87c100463f0c00a8c1d08922d6a3e0c7a90f561eb458e80e10bfa0e241bb836901fe0a0449a820100fa2a6c37d8b668deb003c77e8fc7064a0da233dc7a90f5a2424334874107be019c3d587a70bfa17e42f985eb008e1c5c309867b156e16dc2de8899162a22b483386830dea2bfc1cc8c1d11fe303c2248f4d16b63bf45c1467b8f56019c3d38719008e0e241c2837f06ee0c7c5cc82a90492093c00981f704d23f1c77e883506d107ae0f586390cfa1dcc33d87c10e8a300c3a087ab0bfa17cc2f5838906fe3fcc1328a531492117422f85868f831eac3d3838906fe297c1328ff3180507ae0f586390e820f7c31b87ab0f5217f42f985eb145230a4129867f15d2117437a87c10b0e2c6455dc55f17f51f0626a85fd0be61ea43d58ae908ba1f041cb866d08be2aec3578899111e1b546014abb8e82019c3d587a90f4e0e241c287170e32419c58c85bd15760aa45cc81f7049130a63d587a90cda1d0431b80670f4e17f42f98c2915d21a2422e88a1072e1bd444e87490d5e2c648338716985311042228be916071f041db4adf88d21a92404c88f113107860f0826483d718e431e874107be18dc03387ab0f5217f42f9866910123074608845d07220fac59f802707b607ac574867f07322c0c8338b190e9219243f28815114a076436a8bd11fe630b20f5c7410f561ea433e87730cf6292461681ed0e8a2b7c83381eb0ddd202631c83df0c6e30a43b98809185a1cb427e86f4985330a4334863907be18dc51487e5114a1bd426a86d509fa30b23e0c389070a1f0237ac38f20261bd2614c6c30d7630a2404c7410f5617cc2f587450cfa1dcc616845f0b0e294c50187bd89fa3ec20d9c1b301ce1ef4404506d843a07ea59ccbe907d62ce2514c3df0f561ea42ef863d0c7228a2835c22d03e541a6010800c8fff17f42fc87fea0cf17cc2f584cb0b0d0e6e7fb839aa0cb1edc455506385ae418615982aca0bf1dac3b4831d0b1130a6614845f1859276e01389da8d5f1aec35f86c30d5d41765cc905b80ce1eb43d3838906ee0a04243869e986f1ae435e8881186d4016802839ea0b3019c3d687a708fe1a7a82bc8590785218e35c8862a0ab1af426b84c8a0a7009c1ed487b804e0292412c3910bfa0e2407f810110f601ac4125051a02220fa04ac06f02ea0254068504f9fee0e82826d04d0e111c16382904d90661f9237ac5fd0be60e241c2892b0dea0622815c42d0b0d028e051902aa0973d540ec50498bc222443224f519ea2109a823cc0d18061aec23847cd8f9a216a820c22d207540f60b9800c98571d0c3a28a32983b30ac60e83e318211d3e3a1889c8e931d243a7803696b70e241c2837f06ee2d8c5ad83e316ad40ee012820e874f00a41d3488787c6221a81cd0230785))))) (q (q (q (ReplayFast.packedGroup 6 0xda61c2837703f23fac17585eb03821eac1c4837f17222eb461e849f05b606c43f186f910e102d60fc80b51fd60f4c1c4802b0f5a1e9c1bb8496816b0e241c281f9004e093c2fe802b020202841bb82eb06d20f4c5ff808f016a1cb43df8c070bd60ddc0e087ab05b61bec4308b6c86d30e241c281f9004e093c01585eb06ee07045ff838506ee07e417580a1011e1b9c3f387bf176a2d1c09b821f1351080e32e820306d1033e35f860481932acc0a7899c814303240508bf28193032400b80c91eb201ac7fe86090f5a1e9c03386a10d3e02842fe85eb1fca033c24844238d763ca2064c6090f4e1fdc06441e58f5a1ea425040c98d360dfc1c480c904da02842fe85f308c61e9c30480670f5a1a7c23487ab0f520e141bb81e508462f5c5b4866b04b6109c5258a490ffa219a211c773014217f42f984630845079605085fd0be6118c0f6837f0712032413686090f5a1e9c033869f08d21ea40f285df0cda16f45e98b6304b6109c525867b90d61d3a2dec37f071209b405085fd0be6118c3d3860900ce1eb434f84690f56185c30a8bd518322d9412d8427148e29244338f2b1e0607641cf83df2085079606480a10bfa17cc231842303ca3032211c37f071209b43d485391495079633680a10bfa17cc23181ed0c121eb43d380670d3e11a43a2842310ce3cac1bf838904da02842fe85f308c61eb43d58bcf0a72291c524863b03b1032605085fd0be6118c30487ad0f4e019c34f84690c3e187430c863903da03240f28c3b188619ac3e0874314d907960f280c9014217f42f984630c3e18e433d87c083d319ac53641e58c3e18e430c87a70c12019c3d6869f08d230fc33586bb14d9032630c8bff03d2079430f86390c3202842fe85f308c617e445980c9045a106c2de463987120e141bf8377089211145ab45bd903e16f431c8824819318243d687a700ce1a8434f860b11ae033c0648f4691af0e2430487ad0f4e019c3508377050122ce10a861d0c3e18243d687a700ce1a84137869f08d230643358445084e21a44338ee91e063d5c5a2822d03f62f8a440c00f11ad20f643688129073226441acf2b03b520963d587a915d219f45244821888e29b240fc7ad0f561ea45728ae30d9e29ca3ffcfa511151fce01682108f831eb43d587a915ca284431d8ae8886b01ac0c780ae8143182482c8bed0f4e019c3d6869f08d2028444087f3180e0f1c42c87c10d8204245dd84350c0a19a4606463d8c7a07623fec6cf0f5d1fd61f184708f8302845fd479d8aaa1d623c7c18f02491d2645086868bbf30fc30a8c42886b18243fe43ad875a0f1a1c5c0231f8502867f0838b086a1824050836b1072182c2fc85eb06fe0ddc2ef80b3063e11fc1b4905b0f3a0abc158852904163cf426745df8c1202841b58748871718240508fe10bf217ac21e807109a611fc1b4905d0a510dae0398581087902867f085df090e17f42f98fe1085a13441d7846709a610bc305860900ce1eb43d587a7071617e42f5837703820dac0bb80a11fa60f4c29488b30e32082c82d45df9fc218243d685fd0bbe1e3c3a480b320ba22ca3cec0670f5a1e9c5cc905b0d411d267f087491fc2121c0828b708f1f177c2f58fe1085a17e461a4749890e2db237ac9c7137204c44a545df8c1241621d3c06d08aa10ea0d6c265014d0386047863700ce1eb43d38bf301c20e9c2ef801b17da1bd434f866f0e9211040d68c0d0cd61aec5c0846f08e11d26335874917021d2e2378f508e931e9c03387ad0d3e19bc352826f0cd618dc13e8389070a0dfc1bb8c0d17ba1aec3b9889d1032228410a8ee71f121a2237acbed0bbe03845f9866b011e18dc2fe85eb08d212440d684411ea106b6034801b071e17f42fc81ac8bbf0e9c5f9808f0bfa17cc23185df08d22fb4335869b1ea1177e03387ad0f4e1a9434f826f0cde177c34dc44916a9177e31b85fd0bf216f43ff84190cd6177c33dc7731819177e1c4837f04d21eb43d587a9070a0ddc5748a4b15ca18ec29c8c0d20d61aec40c8bdc874f3cfc60140e197e63cfc04786370f5617f42fc85f308ba10441d3850101c2306422281ed15821be47f58c4081c317f42f9845d0bf218dc20880e0874f023c2fe85f308ba17e431b84111e7e2fcc33d83a701c303842dec7ad0f561ea41c4837f157e2b0c56085df0d9e18ec52185bd14e10e9e1ca85f90bfa18dc208866b0f5a1eac1c4837f184630642228abf1582177c4b3863b14862e4c503826504d201a41d3883c8cf717e42fe8637082217ac33d8c19088a148c55e467b986e19ac2f086051dde21341e28c1f1442303a31fc7ab0f5213f437545df8f5a1ea455f867d158516f60f08a068b773d3c2dd408f811e019c0f5808f0cde16ee3d487a70be617ac82f408f811e30322dbc66b084d165e01683da816b18dc05a874a8b2b0d343c64539979e096c5aa44a3804624da0f5c3951ed906ce009906a8317132c29240b580ce0e241c280b481c311145f440b587b2009c7c8408f87be1eac3d4874103d60384334808f0e8a1d0c3b980b5031606cc2518f270dd630b2251c7ad0bfa17cc22e88991e062b7407080670f561e9c26a90670e2e2b6c37c83a3183506ce25184fd0365138601583d8894717f42f98fb10766006c23141b39e4e30b20c5c7ad0f5617f42f985eb16262b8c2c3846308ba) (ReplayFast.packedGroup 6 0x6f23c5c7111dd51d462a1873c831714fc0c5474f8cde188c5794743866a1cb619782ae8cb30c2c32c46ff8ba60d6c389879a8dfb0cf43c146e7843e191483281fc8d5f2bcc3c2469b833219ee00b811c8ccb154439f463f8c3207c231dc57f09a118e62f885ef0bca001c0008029005a148c2fe85f90b5218062d784d08bfb16942d584d08bf302bc054829f020117ce2f7819b0bd713b42efc125023e0c147bb45bd8ce201b422b843a806f00dc80d45bb806e3ee22cfc037179514e601b8a9e8a5b00dc78a4511806e2e3215cc0370571088e01b8222894300dc7d7449f806e3efa24bc0371111117e01b8fca879f00dc300438d806e0e321cec55508d210fa1cdc81503b50e26220838588d210ea050c0c913cd019e0a8898c806f00dc1c980a100ce0dfe338861286d30e8c42688c4864b0acc36d42038db6400c46341ed94ea0e820f2c22d042104be22a8262816b120421f409f88c6006c22e408f8b8e0d343c540538996162201bc369006e3032023c0eb00bd00de01b80b517e611140f285fd0be6014c047809f08ba1d043d485eb180e011c2c3839b17f500de0f287ab0f5a019c050808f0cba0e2432d805308060e1401b8247013e04ba0f2c08f00a6027c1018be8816b023c01b87ab0f5a019c05083890cb6014c5f984450ee6300c2fe85f3013e11740f6874507be19b43a080b50f520dfc13281e50dd61354833839d07ba21242348bae806f023c5428ff3064a00dc101c08f17e61afc05087ad00ce1eac32d83df0cda2a8201bc6bf0f561eb403380a1011e197410a865b00a6027c5f9866d0f521e9c60c8be10ee600dc2f088191dd209bc0fe86a50e021bec10143259fe6023c54285fd0be6014c04f845d01421eb403387ab0cb6100c32e874117e61ea42fc85eb064a306c60c80470ee6161c27f8c150abe2b8458a8b1915fa19fc3688a5511d629da192cbf3011e18dc029809f01421eb403387ab0cb6197410a83df0bfa17cc22e8ff3088a0c942fe85f300a6023c04f845d01421eb403387ab0cb6100c3a08bf30f5217ac5a38b45008e1dcc2c38b410737157c5704325888a19b445e884710921f1c4358041007e40dc3d687ab0f522b941928ae881c30be429e80e0864b0be429e84a50526038639582911302236a047c05301c2011c603832501c22ffc050808f17e619b43d587a90d7e300c22f86eb17d21354222839a8797087c0fd4377804207ca192c05301c2011c5ff80a1011e2fcc33687ab0f520e241bf86bb0ee6301c3918ad50bc21f9444888a50c8a3e8c10a82b3064a07c40fa8fe704d10c963d587a907120dfc1328bcf03ae2972101c3c9161d0386101801717e619b45fd86c30abe014c05a8bf30142019c07084d51e4e110422283bb17d1080e2f987410bd6161c5f985fd08c60c9410186c30bfa17cc2318bf30cda014c05a806706ee18e407080a109aa24321bbc66d1e4d080e33687a907120e141bf837716c21124101432595762fca101c42903da19ec570412f9732306a070cf3b099214041ee8469146501660078fc680a702840708bff00b2014c1b482030142019c3d687ab0f4e17f42fc85f30bd6197432d8243064a08541ef84130b1a0f2c137812f08d21a7c3338bed03f6207442c83c50a023fac1e784d30fdd0f3e1cb86af10310f2e3d687a715be04be5f9836900b2014c19280a10f5a019c3d5865b07be2fb46068bbb078619ac2b1889680b3080c0fc87ad0f4e17f42f5838906ee1eea029c37f0712099410181f9014203845f980670f5a1eac2fe85f3070a02cc029812f0cba196c02c82470062102c22e88810c7214e45178925148e0a1c25282910fbe039a029c20301420384137805317fe02844578bec80a7080c0fc83890142038405a80670f5a1eac3d3838508d21a7c3088f5900de00345ff865d0cb6014c12343698cde16ea02cc0a100ce1eb43d58389070a197432d8059048d0c9603780b50142019c3d687ab0bfa17e432e865b0486104c15dc38f20d1080e2fe85eb07120e141bf83770406124415d866f1f022f7215dcc0d064a028409785fd0bd6080c24880b507120dfc1b48a85117609941c78937057601bc1a042bb8bfa17cc231874117e61ea42f5837f06ee0c7c2c6859f0a5a0aec288436987120e141bf837717b90c9609785fd0bd6080c24880b507120e141bf837717ba028454288bb126e14e2101c203025f0284097420387120e141bf837717ba02843d680670f56196c1ef8bf30f4e22ec35289390cde09f43338bed170211bc31f9046816b028403387ad0f560e241c2837f06ee02d419280e117ba2ffc0148202864b02d41c4838506fe0ddc0168bdc816b028403387ad0f561e9c05a865d0cb60da401583cb064a1a921b4c0a10f5a019c3d580b50cb60f7c32e821517da2e940d88c071fd624b428082d700b506c628682db00b502d605080b5025f03845ff40b583f22fcc2fe85f90bd60e241c28377004e00ac7bb81c10202093c05a83df07960f3c7f582eb06d206c45b68b2f172e087c16d89a713ee04bc4ab41b1870a0ddc0fc8feb05d606c43a880b7043e19945a340b79356285405b892283630e141bb81f905d617e47bb81b1092e2ccc5da866b043e1bfc37e9048892f0b6c09b8131168e087c4a341b18f5a1eac0d88a8913ea18ec54541b183621eac43886f9180d)) (q (ReplayFast.packedGroup 6 0xdf43a08783039a073c188836502af05740ab874d12e90d963a085ed06ea1e6c37b81d3039e1d4c1b287290d3a054448984a50932262434989828e530d9c29e82f90bea0df43a0878300ce1e842ae855903a6070c0e785ff070e1ffc449863711ba3eec394877510821cac0a8891305262622395c1d3039a246c14989ca86cb17d41be87410f06019c1b385ed06ea1e6c37b872b06c91d4e0e681cf139a05444c54067839a073c033472b83a6073c34e81510692244c4bd84a50d2a262234ec1d3039a246c252849913961a4c4e24367839a073c0e8893d02a2252a1b2c36506ce15742ac81c30a7a224c46e872a86231d042f6837501421e6c37b85f506fa1e0c0e981cd038617fc1c381d10d3a3eec4698311139224bc559895f15622abc3d0832b05f214f414987530ff2210c0d1813c8623074c0e681c306220c4c453814f13ca279c48f877713c5234e0e981c3039e07444c3899d133624544a0899906220c4c3bbc7a105f214f414988430ea7237c395c7730e511a763a085ed06ea02843cd86f70bea0df43c181cd039e18dc3a9831106261ddc34e899b029e279234ec8a70dee074c0e181cf0f460be429e872b11a6236c46f87e11302210c4a887ff136a053c2e285c1034a24544c9899505ba0a1434e871312f126d60e981cd123e29cc14289e30d2a26d24a8c1d3039a25440a7891f14e612644f1869313b925460e981cf122a29cc24c89990d26264a3bbc5f506fa1d043c181cd039e25443bb899c92a3053c2d089e6914f07340e781d112a2053c4a047ff8f460be429e87ff0e551d4e0e981cd0386073c0e889c9125e2acc4c3895f15621e842d082f90a7a1cac46d88dd130229cc5578693154a171424c8892829b17fc1c386551f7502860e681cf041217d41be87410f06028445381cd1392073c0a68986814307340e787530e8e0282453c1cd039e1d14033c067139d162617482ad05d219bc3c88a9b0c5e1c647fa8f6f060e2d945b18769063617245b388a70dc6184c1c98009072a162410985f504ee0e325b3c5c9060e150c3178211041a000401682770a460e3426587ee96cb18bc337879105d22d8c18d8a9b0e321b7c453820d04ee0e342fa8ef2914f18bc17487910e323dbc2a1873f0cde2d8c18d8a9b131a193c45382330c263fc41c68fbd07260e442ff849096c70ba41584a9b862e2a6c19c82aa96c32ba467c41ad870e0df40e781d303592d7618a82ae96b7183c5abc0231fc52d562e48522968f0f8c5644b4582ca2d062d4819e967f1d3c3cd4b39860e1b9439f4b338a9613fa598cfed118a3eda597c3db09520f7233bc6770db50f0681283c0964f10f4253843e964b0b0c1574b1d802a0ed258cc5a508c52c561fc9052962713540924b0f8bb61e6a585c58109a5289e00d8a26960f0abc17d82b09607115421c43b98bce17a41ee83b907ad258e3398f0e91670d3c0fb88b312c51efe25385fd09a61efc2684aff8ce210fa57ec31b05ce0ac2574c00f1df52b963128a8e95c7189c1fb86170cbd2b8612d81d895bf1e447f84add8596258a439c4d710e6415256dc3df042a198256ac1d3039a00ac24080d295872e3c2c08b6e95832cc410d8b9a957f1cbc3764abd8ee61aec55dcb850d112ade30a872f0cc12ab612981dc955313540904a9f8e321a2c32d4a9b862e1daa54bc2ff04212a5618182fb042122a61f58723074222a432240d985920612029c5a30b92014a06bc0d7000e0362545c31507192a26201802707b12a16156826b865a0ac2133c26706f609aa53bc38106f20bec13481ee94eb018c02e8541096e0f3a539c293094a0a42295c2f90a7a04fc54a80e68a4f14ac2f3852694e30e3c1c885ef0be21042534c2fd052e08041274a678bb60702532c6b9209906fe0df8f75056106fe1ac88af037e173c269459988aa166252fc60d0426084415682b106a20a5c18182c7071929662a3853f07b5295e38f87190a2e1cfa52ac25f04c20e32439c873074122a642688a893e301c4240843a92570e441e489f1203e16ac4954a5387ba1a8c352866f0dfd292635b8f7f1f752836014862f1419291e33884870875290e2a18736945f12dc0804a29845a004c01286190c523dac0fa81b3144308441ab82fb0b75285630f81f49427169c3c141e78002079c1074a11895e3e6423347ab8c5e1eaa503c7830de528162e687650f35280e2eb835b0f3527fe34f89f78d5227d614d8fba93e3088c2e8892b0a7e0f3a462c5c9118926e6828877a93571f1c42383a08fb31f3c3ec49a787d60e7a4d0c4d309a214fc29447c1805a1f024cbc013045a255a4c6c0290c5e09f410949678b560f3a34dc2d30d35255e0f9833503e9251e117862903e600041084465805a0f72230c4650be2118249cc01314c924d638c871f125b150c39f492587ca0e7a491c635203123fe3f1864491d70cf41c648d78afe134a463c239207523162a082b89177114c1fa83ce91670bf444048af86b217540e0488986a60702440c29d065e0e32438c22f0c521982430c3c9092120960e981d1004a004c116805c903f00740e781d11ef517762ee84fe8ffb005c08f47f7803e047a3f7c1cf03a2047a3f3c3e30c860f0c3f1c85911511f0631a83d88f7f14fc3ddc5d1079d1eb631587910e2d1eae35086a91426083a3d4c57f08791e9e1a985cf02e2) (q (ReplayFast.packedGroup 6 0xe8233bc1570ea634c43a684d50cee19ac32486050f6e21643bc477b8cd6305a3bcc4d50c12181c15682d703fe09bc6a384cf0a021c4c7ea83c68cef005c0928d03031e041468c42038eee080c33ac3a3109e212c40a88a50cee0772101c6790cea080a3bbc7e50c92201445288150db61a040ee47758cd6309a3aec1071a051d4e6a584d70e9b1bf46a2472b8dfa349a394c507168d1c3633c867503ba10d445288108dfb19ac37ac44510091b962af866d088a3c9a36fc6690cd6359a36ec55f0cda3c2236cca9d0d5f086c628469d8cd2358234ac1d1039e0482349c6691add1a463c885c08cfb11a413786a88ccb115c1e741578b2e055a32ccd01020a345a328c8c5087d055e15682af05ce0c3c328815709aa17143f288310b8d19463c889910b8217ce68d81051a09055e03686090be6053c21d81570b9611d418f814b0ade05ac56183cf002e04740a285f88be711042e288048b8f353c6a58d4709a21dcc3ce45c180da17020abc37b065e0cc40ab45c58cd2353a0abc06d0c1618240a7843b02ae02b22e0c57f067a115c4b145a1a02a13fa2cfcf771ef216762a283d48b2f041c67e4595823a3df40924591878e0e241d1458f85c20ab22aec389078d00de31480368ab30d3c545453d8c62295a04ac001012914ee3358ab88a6f00b477645318c5a294a295c61d1165143e30f892a89330fcc45d4465802e17ca21ac6bd1f4d105e35c8fa287071ae436c4367803e167a026c7a300990d9617e8a7686c319bc7b84047801e011a047c625011d093630d801f0f79092e126838104950d363378ade8693005c21a434780da2c0a0c5c5c903150cf633987a8865718644a343278c3221c2191c62d1dc90c461ca8852829307440a442f98a922ce217ac07115a90bce31a846485e3189c54442ef86c22c3a176c36114cd0a4631a8596851f209451442878a9a1962142c30d0cc909b62a1878a844f0d5450242098b621bf20f0c61f203d070e2da82f283570fac1d041a7867a06962d6878283470e447ff4183952a0ab20c0c5910bca163a0afc50d078905762d3878082b70a541404159850e0a420abc4ad020203fc007800d015e009c17741538c1a181c22783b7095210ea0a8c899111e1b6a0a7c06d087905363c8876e827f09bc06b413d8a3a134a09bc48715fd04b635f8a3281d313bc2684033839a073c0bc80331771038e1be8387103e0992064d03f0745023e30a872f0cb5019e2af8f26806b19a455e4033806a057c0194035806607340e7803502aa25b201ac15b006707340e780e3139200cc5578035069a0d24104869514c500d60e780e3130e07344e489010bfe0e1c0198aaf1f76023c064832b0b4207444af8035156214f417c80e903a624bc03381c3025a08242e3878d11ee23e4449884309320a14552869714c504b60e9892f039a27240e186950d26298c55282850b8a126442040e58b8e1652047c37d0bea1e0c3a7878480670744071895f006a2ac429e82f901d2073c4c381d3125e07344e481c306fa17d41c38293094a023c06487830f0a04b40728323064e06045378a4115d600cc0f08a00825b24040e8895f03a624bc0e689c9039e0d340d381a306920d1c104852b14c629f40968031006629a450040e5826e1294149884106da060c3e1904501ca068409e4137852604da047c2930a7a0be4195808f026f06ac0d2836d208a04f2047c32b0b421294149853d05f221040d1804c806b03a4071890103a2257c0e7898703a624bc0e689c900ce17ec1c181c306fa17d409f803505ea0bb41788a0114fa29bc0a68137155e082425285c7029e1e1439d865901921bdc55185a10a76023a0a7c1d112be073c4c381cd1392070c36286e50dbe2a9c064859d0a6e26e2074c0e3120207344e48067039e0df42ff85f5070e1e943cf87a116562abc10480c90eba3eec34886ae806b038c0ab813f029e07444af81cf130e074c49781cd1392019c2fd838303860df42fa838706da3ed432887c3208a00d480888231546054c5008033082e2a9c0a887850e7e032431b8653044e2abc0ea84a50cfa03a4520807704d9054e0718157027e053c0e9892f00ce05340a984a5155d055e48081cd1392073c1a68347041204dc53e413f839e038c4c381cd13920df42fa8323065629bc09f80c882a707444af81cf130e074c49781cd139217ec0e1836d1f6a41148088035154619640a88aa70b3a14dc42081a5027900d6822853b0069054636286dd019216843bd414f83a624bc147829314020534557413f8dbe1e1209bc5fb0bda0e0c1ba870d0e7a2cfc7754035806a0502071c15301c504c60fc82ea825b17b41ba875d03722cfa071c1cd039e05644b840a185621c4c26940678bda073c1ba874101421e6c0ae870d0e16019c07188a7025a053c4ca897f026e2e82096c1cd137e27840988ba081c707340e885f506fa1d043c181d30386073c2ff8387139224bc559898712be2aac53e87a10b420cac09b85310b820bb41a3877317621cbc7dd8aaf0526129442040678e8217b41ba879b0dee17d41be8783039a070c0e885590ac215740ab836700ce1e8407181510d3a1bd44e385311116220c28740e38f4207340e981c3039e25b4489897d130a04b417683470a62143c4428f5d0ef21fe441b87e901c604fa0abc1cd039e055a0aec0a10bea) (ReplayFast.packedGroup 6 0x135400b812501260ab415782df08be08cc57b80251eee3de42a888428f7b1ef46a348858bee14a2332c0af0966029a228c4510cc9220e23e85190771127e1f283c4851b039434a849f05191d361a7874c8a17181c285474d86a2248a285c51314b2133a146c69501ca0a34285874c9053209c693475d8cd60f94550450b899e139c2698017105214dc30485730eb90a3600b88290a6e182444184e709962214285801700d6063c0bd8177023a0d4c146450b8a16229e0828d129117158c793488580da1eee21f8b270f75220e04984d10a8a17241f7852890eb0d4410948718f221da2432c025042106ee2e781ba80b3009402c48538cd21dda421c6b30cc518e60128638905b181c0e082ed06ba1c64327820c8a6f005c276819b0249127e00b8829093e144c28c851d072e18840168536905307440e7811c8a6f0c8c29b8465079d127e0168607099e0bcc59784d309da29642e5849f079e074408e47ff8b56169426647bf87923bc23d4c51307fe0a423c7c32f01591d7641583ce8e4f1ac425786628e4b169c3be47078c12181c35986a30d42089c3df843c8d3b2bdc1c646958b2e351a33ec7910e3117ce303871d0e3215142e985228b8311fc21f8b3108750fbe17482ac82af0f941d04149960a34a20a0c5a30b5610f2072c14102ae03942f983ef0b8213541cb81488cb308740fd45f389aa357426b87251ab1052600b84cf0126049428c851303360f3c310847706460fec35882f102923ddc1868662828305043a645e38dfa358a285c6fd1a0507ee16d81fd1f1e218a0a0c0e502ae0e5c304860700da20ac0a084d503f611fc2de843f0c4217041b583d50b92142c1f7436b8c12181c1b545c189aa1a52285c3cf0a07144c26743ef87de126e3d48d6a87df135426b85f283f713546ae84d71ab2133c04984d10a8a15cc294414181ca348c0ab83970b820504280867d03f61a74680850105b6142c28183ef0cb2134a1f7cb87171618143248805109a1edc1d081fd0936086c10e83ef10ca112c2f141fb80da0e5c304860708fe10fc21d83d50c4211041ff864b08060e8c351869f108e09bc2e68ee903f60ae45678ac08d3b35642848d008cfb1824415806d0c0e2e546af847f0b7a10fc1ea862106d70ffc32583cf0b9a1a7a0a0c5c10cfa050425e806d0c120dac34e847f087e10ec22083a3108e3ba446587270cd21c1a393c6090c0e285a34ecb8900da182432c86938ffe10f232cc57f0d390dae304806d100a110421d836b08fe19620a0c609105601b43038b951ae6357c23f85bd087e15cc2bf83cf028235da33ec06d072e182433e85971ab211fc21d862108820bc41d18c57108e341410d8ee91dfd19f66af8d6d08fe10fc21d85550882257426445c18c1220ac03683970c0e34f45bb8d3508fe16f421f843b0c4211041d1884b19f621dc2e085010a120f5469c83ff0ae60f3a2e0c5551a762ddc2648d390ae615fc1e78d3f02831df428990150ee62bea072cd2302ae0504393875d01ca170433e8d6b0eea359233ec4d51086135433e83bd0e4919f66b1866b0cfa34122e0c3bd0f1d03963ae84d5077a1e3c0728d6b177e17046b586690c7635d22e0c6090c0e1f943028649106621643db83c708d2285c68440e5877a1d743c784d5108613543ae83bd0f1e20b430480e50d26215c41985c1105120ae036847508a210ea414c6690e0e13422e0c2db0e121e1c2e085c48d271a5403683c7078a11a41f285bd087e10ec2b9857f08a20f3c334882b18bd039641686930cd21a5468280e5078e0f1423483e51052315a072c85710b620cc3db80e49053005c03686090b7a10fc21d857908a220a41e7482d8c0a216441688438a0214342678d04905b1a5403686090cfa0f1c1e2846907ca16f421f843b08a234142b983cf189620ae00b8829828a048a3c7c4d50e4a35b23aec4d509ae005c084878f1a3d09ce41482728e4f13541de8d3b09ae34e4392c0171086133a1cec3a120463e120a0cd4b1a620e743a6885302821d722c8c3e5204d05060a085010a1a19a468288d71a190506334806d0c12164440e88d101ca05044238eef078e11a421f87079a0a15fc68641418cd201b41d184411a0a0cf468640e58c12181c16d8acf0e0e1c240fe826f06961c9439387870436085c13986a9105a20ac234904511ea20bc0a080e510ae1fb409c475d80da182430288050b221104280850d087611d4304814f00da10ec2e58d0516d6133c2b3875c90a701b43048b951ada214c334881f1aed214e5ca806d0c1218144028591088214040a7843b099e159c2b984750ebb139c1e7439d8eba182403688530a0a21c422083a3108e212c7778877078e0e74264487180da053c21d855508d221d42644853820e342a421c12309a215142e4852890471cac03686f90759207e2bf833d0fff1efc21f467d85b6182430386050c92299442c87b70f0e0f1c33e8ace8df3140446b84d31a5e155433487730fca229441886d50df21d521d6c6090b2218143348d2f0afe0cf421f844108d20eb22c8c60910b221342c847f98a92133a3a9c5a3079d19de39087ac82af19dc0ab87530e9a13546a1878d0be7005c092818f0be51fa637e8d648ebb1bf43ae47c3804e100c1ed47bd89ae1ea60838d088f3b04240838cf68f1b1474267478b83b61b443224779900e)))) (q (q (ReplayFast.packedGroup 6 0x27c24eec1970bf1276e3978716939f158c21441a78de2069c37649cd88a20f3c2b78438932f265c820822d036608440fa829506ae2a541c649cb891a0bc24e4cf6b045e07d451081f2938f2a542dd49c58b62119a4dfc48d04fa14c44c649b98de61bac1838750930719cc4c145c18ce217024dac6730c25267670986bf1c29266e75186bf1d4925f64be861d0c323b224ccc66b1e1126566f086191c3118f6226825b0c791ec6434826f0f61264e41687bf1ff5262e2f4845c89170f3c28884eb099911e62458479079d2626426886d14d5261e13786a28ed7161421e46e98dd21daa4c2c0eb0151260e2e385790ada1992348c6910f85171e21f85c70879260628b840107b525fe1ab828092f710fc4bd843a92fb391430a8e46833b0674090497b885a1f0446282f292f33fa4214497186021cfa4afc3530379225e2378897117d25462f381c0929708e45064947929618644a3494b9bba18546ef49478c3a385a49ece310c2a38ca497ce2f0c3a3a82495c25b2005248e74f86171cfd247e226825b010d23d647a88988f671ecc17b491b85423eea48ace310c3e3a02489c44d0ab5037606e80849203096c66a48f985ae263247bc24f03dd23d6781855a91bf161421f482987ca20a246ec7710625236e3348e0081bb037403048d387c6216c42783c30712156a45dc4e5099922ce390864483cb0ba40f240a781d6029a429c22d14190b3e11f82cf03dd10d63b9843490870acc0ed482d8c12181c4ff4829a0722492411c20f04260bf4128478b84421e2a3fec3e5078518f6302889d113221344508f2b0c7a0e7a3f7c4f70fd3102458e469d941e1a741cf41ad84420f9c395885103591d263a488488c7b18f434347bf8c12181c3c889f70699141e28383c68eef0854506435d86ba06f2395c3e31e563c0c44681d90ab61a7633f8642835b141c1e2414985be084a072c5e50bde148a01bc0e5035a00dc0a443878b96408201bc397058a188401686070c16005c006806d070e00dc172869c870f0e1c2fa85ff039e074c1128fd68d3b00b43038a950d3900de0168211056208cc3a680368d5f0f7c23487c08d2300b417882392076084413687be867b0f7c2808290829306b407282b3072e181c3108149067a135426885550d2220a435780070cfa1cac23482f107b20f7c3bb88991e563c0c0ed839f0436111462a472b8cfa28cc6a246af82920cf426a84d10aaa1a4441482b30e561ddc33e88991e561abc0ed47bd8d62198a3bbc8271a6d1b660c7811e8d23133c289851909a2182403685670e560c4433281cf0ff919960368451079e11cc21d433d856619940a482b300da0cf4395869108fe182421f843b0afe110454e821b18b6214c62f4691840634ea19ec06d0c1234ac5b9881f067a34bc334889882931ef434887bd0eee052403682b30c12005c36c8441087611cc2fc818f0f3a351a3bbc06d0e57182c4ed470d894e117236cc6d91a6118e621f843b0b9216942c545c788fa1142248c0a7149a02ba112c33504c9022600380170a8a150408f808900bd06b607281ad04490cde0c7858c851b0c1c39f41ad835a01b433e8607000e2a5400183970c420a342e384d5099e13442e482b31a46226479581db042a083c108826d06ae0b143f782e9071a14a414d85410cc50c461828706835b005c146860b001a009419b85c709aa133c31c81ad072e18842688311002e0afc248818f023e1c1e2a28f76892317242c68f95071a1824303858904ee1acc29486a30bee1242188c017051a06b41cb83110c4107b61f581ec8df33fdc0d541ed844207b236dc1cf03a6029a2e3c5c70d230acc332c7e90406348a19bc337066a1994348467590961dcc45286da8b8f171c6a5431180da005c305800d004a18244158691057e1824036881f0c16005c006867505621be418f838d0b020c440c7817704ee120c41687068df31824303827b06aa083432686a08ceb182430382e504160ba41c686b30d461a84241879a8b8f19d42e3469186f60cdc19a8101014d171e036828d056618246958b73103e34bc0a8c7730cd20542146c7bd0519126e174820c851b0a3424d43ad84ee0832146c67502910896072828d075a350c11285c70cfb19ac6a245c789aa13442aa84cf0a02181442c83c507323c9c6a2431383ba1a24450880e844b350c69183970c42352c26a84d909b6089433484d10afe16046908289820a3432112c2b3099e13442aa85810afe18dc1128501097a22643f286051e5620c442c81dd03b60f1c1e2828904320f8412c8b7f16f6171c6898d4f06261dcc42085c30ea90bde3b98758844b14045ba8b791a2234fc334877311321f943028f2b111e20c442c81dd03b61b5c3ac83c504b2095417b831307ca08921d6cd43051a03941d6867d0566080c3f4467d81ca0acc6938d2b0c12208c3358d2d1132223c41486db0aaa1dc43b988711a5d0eb614680e505660eb46a580e50ceb0acc10143ad9a5601b41d686f91a5a0cf444c86690d2234ba19ecf03111e0e8c36d84410ee60cf4697428d8f7a0a322f1c6070cf90a36072828d0e5619d42f1428d81ca0a346a38675820e0acc68487770e1a19d2146c06d0c1618246948d250212041c6878b61189e0f941d08895109a11a4302843f0cd2161469740e581ca210c146419b833602ba421c3970c42) (ReplayFast.packedGroup 6 0x74401985550852219c78180c9182225341548aa9074503264dd8bf117ce111c03b8b7d019200445dc80df166d00ce0e681cf03a200cc0bb8003116e25324ddcba11376303c0838bf6983b041c5d04a4780e2291a609c01117a126b623480d692d3041c609407b83a607340e789ad12d201ec48c4c1b88de415a5dccba103a607340e8891d024e243a3d7c7af10cd03260e781d117ce302c5a98bf10cda111c21488671e0603224ddcbb91741256e0828ba0929b2e840e681d1129a26ec093895a929b2e840e681d1026604a44a64c198022200260bc4d51e0d2ee60828bb8981f07340e78c0e982b1dcc1894c11839a073c0378174981f16040398176981b204c5734bbd820a2ef209fc469027d301e10d81da980700047d8483390ae20cc4314bff81c602b23fbc1cf03a213c43fb442588de22fc785842497f70ec42684bf38c522a3a5f6c3f711d12fa635c8f28953f18ac54f4be38b0e05da106c22f0c5208325f0c31d0b0600ca1bec3911ee50dd62f6837d0bea0dd418f858d00652f762ff8fd08d4f1b0c3534b5f820e2d7a5ebc31f055d2f461c98bd097ab18643094bd389ee13ec1e74a678c32299a5e8c0231e492f3e1aa831e97970af415648eb804228540fb822911d52f062e88524948b15245224207840e0ab25dfc4fd0c361bc25ddc6330e392ed6165861d0de12ec61f1902696cb111c783435386a62d92135c2e904d60fba5d7c58109a1126e319849a9693134c268853f0ba214a23c2c77f0f0a15a45a44bad800208140f7492d974a0fbc17c82cb125a133a5d2c73d0ea21fe25cdc211052e084a5ccc02d04ee083c1528530972f1dfc5098d790f052e5635084890f352e4e199831e97230c141564b8f8a8a152c2674b8d9dc62dbc5b1c543051906161178184967f0a8c0814a8d8c322a324bbc06b00da16324bac393206525ce38982ea92db0d3c175433b8676026414540a5804602924b5c61f03e5255614c86a492a73f4c816494f89722d8a086c10d173d25261658b3e8fcf0a7480e4359853e0a8c0f7410d821a041c5fa416f88523fa4041415d8c6a2092086c94300220e5408682af16ba26443f380f109a613445a68c0104da1e040ae816d1df222ba0aec1c7038a0574087896b12ea1b3c4b9415d839207147c98948821b0e540e481c5058a0b341548c01128a15dc2c1815d181205bc1ac8119021a133c4a7895504da1b344a943598392071c0e2893b12da25d40898747099e1bfc4bb416f80220d640b7800d004607024a2c2a909a6134408c817902f601bc4574943976e25060828b9e8e0f0bfc38347458392071c4a089430e8a25125c5c2ff1eed1f9e00881c7039607140b9816b02e2003408e804312211b6e10e87e6833701b436d83cf08a2066a3f3c8870cfe1f9a515c27514552e2617082bf05592e1e15682af05fa117a5c2c7cb109a01041d0813b09aa048a5c1c61509e6134426786510b922bec2944b81823a048c2d7819e96ff189c3094241899e2ae400e80d90592048c120870696f3168c2e683ce96ef09dc119820c96eb0b940de4a15804228523ddc1410f7510b62d2842d0b19163e15e858e96e716942c64b71859618740f84b6f85d218cc38f48cd856223341574b6d8ee6377a477c8ef0b152dae29385250a820f625b4c6a90d4a188c7dd4b6782ea2d961ac82b08b6b16d40cf4b63854e03fa5b0c00105960ab459fc52b055d2ce626780010c362b3a598c35705360e32595c22f0c3207d4000868f1ed52c3e11786290d1e083251dc62d091228ea062c0a9095a03142fc473f8f5a0d847b783010c2e1cfa349c60d0d251eee29f87ba90e319bc4384b058b4614fc2e483ce9607366c0828de4959f2b3c7d84afb948a1bc2575c44708512b7e0c780a895ab0bec18086ec959f0eec46284d0958717342694ac1823202ba4b3cfb1076e14fc4b34abf88aa0eda55ec25b03b92ae612180d89567187430c8ea69563063c2484aaf80e637524e6c06b1399171e03585c694a7006452949978952265a044c53f011126d61c989b4904b009441247358c4e1cd20f2c63303c9207e339881e800b18640024aab8c2a2afa526c615149926fe01489be930318c44c042cf803a0b3a023c023008d1dae039876a91bf01cc46f482b8ce220aa3e1c6270f852a9e00780eb00460182332c39300563c922e3c6650af6171a2cec54f0b390ffe1ff82b8954b063c0ba46658b8e15bc3324aa387223c4a550c06d0b812a760168635137e283454dc2a514912a2e40381aa807f283c03e803e951300740088c8694fb08748254a7788fe3fb24e4c61913911a46314869090cb18a411c886490f70e4443d4a6f9eee17bc0cf4a678486299600981f4800b001400489c885eb01c4240802b05e928f61c98a3c91cb120447244e1890213823b5c6730ed5237e33988de94c70f8c10e805a94af1c843304a5383ea07dc1158a54902320c440849c98c522722526c72f0dd50bde33482f694833a4c3368e88945314240fd4a21896e106a50ec66d1b71285e74a866d1d4922ce15988b30de1281681a86f09337266c500c6c30d823ac24fbce210d8226724f3c44d073d1cd61ff87350cb50bd61ec82f507b9237615988dc93cb067c09049e38e4228724f0c673087d265e2f885e9095e162c21c4825904a265a328c72f0de10bd617a84810ca2)) (q (ReplayFast.packedGroup 6 0x2fe31289da811b18a481d8025071e102c00a826300c212cc40080bf011a30da773c36f06f60a02772c6b90c0930fe3158c3e9d9311bc1e147b38cd21aec3d94e218c12181c21d843f1f3a169434f82270f2e1d942c54d6b95962bb41fb85bf8ba216fa585c4d1099e159c28a83ce8e1f1754585464786021c3c323430d8c361bc4379838f003e093409182af024a0c3419985b5183e3f4a323c6471261359e22689249acb0a5c12383710501358e35c87232091222e336888a8fe718d43f94a0f8f2219bc1a689ff0d6a3e72451c3e71146283a3e0c38d05a606442ca439b84420e6a2dfc01f076e3ec42538a528a1f1f0414884a70a1d124e2d9811e889704ec01e404d87c6207440b88590f96213444683c3078a01042ad8645092616fc225804c9a7f127c81189249a7b11344024839844220e269dc57f1ec934e67aa81da9a6f00b46bf4d3589a6133c2aa84d5133134be0bb888902f534b60358017031e23cc551888902ed34ae00b818f117201645f34d298d4630d408a4d279a4a18123dac46f0f6933e64268cf89a4b216442683c51a4314047ed83a09a3f133c60bc555182d346e335844511e91d2e222874a9a33113412d9004958b0fac1108ac48713216442683c307120e7a01fc2210f8a3cac01f4d178ab60e7c1f58caa818b00040624c4f8b02313c2694d1181de02a2680c56b16991e36278878c8beb17d42694cfb89e22f6244dc3e31136156a67cc86d0ef533de818811e98bf0f9c5844c4f8c1216040398c4e98b7151408f472b87d608843958851078903160c780c493cb024c4f246e98c120aa43744b9d8002001c1a3845508d210f41e18609173931562698c4f8f761342621c449006928be1578b070b750a6614c8a2e98830a9417e838c867f0cfc0924c3f8f2219bc3504b758bb60bbc4c88b74987b0c6c3b7835b056130ee013859b07f23cda61bc29901fd30d61af879a985f0dcc3cd4c2d886e10e43048003077530ae23f8671076218b427484e306ea0f3c003851914ed30a630b8bed1e722b8c000830b15262b2a539c34f11011f7e156834f055d039e53987df01cd00ce0198f4a92ab13cc26748938b86125444942a7854e2552611c2931ba9154618685511eed307e0258f78983b16ac25783ce8f1f0cc43c74c118aa20c3439d44a58e162a4a073c4a501cd303e715825b19c5302e2538fb290eb146c269432d865a0d441c6420783ee07d4155820710ea2202033c6c300cd2ffe361855f1465271e317814892d700840168635041e1fcc50a896b06ae271a5fbc82d07752fc60928be78622047a1dcc02d06461ea41e7851909120ee25f0c4e3079d2a66304860d15312f7600080070876128421e4bd38d8224cc7c249c989de27225dec4ad167d2ee625483ce9743174c34f4b7d89961bca5bcc5d10ba61aa25b0c3fb079d2d662a38b5896bf11dc1e74b5385421a8a149c25b1991039e14980e69697007c2788a549673160c7fa894513210bce31a82f3165e172c1e74ad38b96168c2718479079e12845694b378b9e17542694235846208d41c64b318ba614a20a6c66f02992c162538acf880a0eda554c5d1076e129c4b34387899e0e1c26949f789de295229cc617076e116429c452b803a14aa4cec9f70d862672550c6690cd63a72546c1091d15215e0848e2e88431af445f885110ae3bbc78188770bc20e8c210905494ab29542674a75895212d41a6474d85620ab43a6832d071922a610f88a89293041c6c540338066252252fc03316c129560198ace938f00cc4e349678066259a529c03317a523ae01988ea939b00cc59847bb80661eea4e4c03316711a4e0198692937700cc5bc498380662c121ffc03307fd171e01985c6800b00cc002497b8066294a4b4c0331391256e01989cc92b300cc4bd448b8066122a23cc03308f125360198982903f00cc40f4451806611421b5c03306d524fe0198aa08b8300cc2e04911806629522acc0330ab1243e0198a74918b00cc462452b806614aa45bc03314bd143e019850e910300cc4404499806612622ddc0330b750d9e01983668a7300cc29c452d806614b2288c0330a210ae601982b8844700cc11144a18066128224bc033092d0f3e01983ce871b00cc1c647f79baa1d4e0828d8a8bff3eb415745fb820a37522fac0330c0e0f742e58b2f099e142c3a945ed9b16041c71743b1889e0ec4001843a86eb00cc1ba83b1087610fc1d28b0507a90dde019837507622bb40fd800706ed0ec61f9844f08760edc0038f3686ef2c1421f437580060ec421d413780e204da17bc66b085107ee3138f6083a7187c1bb403380661fdc60e8bf683a319a430241cf802a2f4203fc609167a13bc26887670ebe01fc15841cd9266141a0cdc55f0851038e35d82f680ff1c44375407d8a1a07ea019c07d0066038c2fd85ed0bfe17d403f8466824f004c546407f802e066a03ecbdd006501ee27982cd0de500ce5d0807b177a00cc03d8ba117c225a203dc1d3039e256c03d807d17fe2d2a03ec07b0066038c5f081d3039e02b45af8ba080f72e84071807b089a049c03f407b80fa01ea03fc1cf03a224fc0e981d112b201e4487407d83a607340e7807d12de01e448e407d83a607340e7807f00fa2442064c815108500ce01981d3039e2ffc5a9403393760dd44dd8c0b17e219b45f38447039e) (q (ReplayFast.packedGroup 6 0x30fa5f8c38d122208ec0f74bef85aa3cc25edc02b1f6d2dee2f4867116f52f364278815108e3ba45e0c1fd176f418c0ed4baf805a18d41074b13831e3ea250fc58100e610e423e847309a2134c697853f0b5e0f3a39ac62707ee185c32d87350e621524614411187ee04421aec0d306ba03524fbc0030f9f186c4fb40878f9e3c0c04383a302fe2c4a41dc25b143d0cfe126801f076a16c4779833f10750fa61f083e91d8d2e7e2f385ef20552df621b843b00e6162a5bdc48313fd2d4615282489677321471e821f1c492cd60af8859019d2a5610d821d193d26ae7178e3309ae38a23b1c763142525a6010896892f317a42fb852292cf19cc21b4539803614e24a1c44f079d17e62fc8fde9283087469c493b8cc20a94123490d8d86226245ec43713060f72440c2ad0427084c158481b989e2d2a1d8c4730761203e26b902690133d2c81a8bb48fdb0f8c0af42139736084c54a832c8fd7185c5a547dd858a296a33dc18f0cf51f6e226825b13f20e8a3ecc4cb02d604823e8c071103d1f0e26984d10f0314643a2c4e9079d0e0e35c880907051ab600f861f0bf30b24221c88105590ae622085f8839719c453b862d000e0f5460e843a83931d8c5be41c789de006c30d8a54838b181c378416f899e146426880070a1610bc2b383f3079d05b633586ad08861a0a0b3c2db0f7104e635c8ca082370f8c6908a828223185c1ed83d9160a185c3e140bd87b62f041ec408181023df46eb8bf4810307240e580bd166a04440408f910fd5020601e8beb1efa2fd45cf80bd128602045f2851d180a14041ca81c9038a04e416d8a8117b6007c278802d1fa62fc2088c0bd166a02045f2803d17d604445e6821b04422f6c5fe802d022f185c6b54111842a02f459a808117ca00f45f58f7d17ea146430f802112d62f6c10f8bfd07ee2b8c0f084b112cd043630d84ef07662fec7d8408181022cd405ec03d17d6009c0868f7d17ea2e7c1ca81c9038e07140828bb700220ac4156800d02da059c81e893b02261342040c03d17d63df45fa8b9f0a3a301428081c9039607140828bb7010200b45ed82db02721fac3f687c5103600ec42f821504362ff406c8bcc81033df45fa8b39181200f45f583950392071c0e2816116a205bc7c78b4d01e213440888117023624ec5ae82ef0f021d1201ec7d117de3df45fa81cb038a020401e8b7b128202f43ee8bb70fb614047ec8869181219b459d403d807a2cd415c8b511efa2fd41ca8ae8810300f459a87d117de0ae45a88f7d17ea0e542378ae916f500f60408be50fa22fbc0e481cb07ca00f43e3884711791f4633882b916a201b45cf8f7d17ea04145db87bb8b02315215cc94305722dec0408be50392072c3dd84d50fa226ac59a47d19efa2fd43e4c395004600447f147bb9efa2fd40408be517b23024268816f9efa2fd40e381cb0aaa16045f784470cda05ba15cc9430f9202045f282b917de3df45fa858100e6134c33887ba8f9302045f282b917de3df45fa8baf12850ae60e381cb038a111c23780830fb202f2040cf990f9200540868c0116a224345bd8081077611047d8840907be3df45fa81c70396020c3e88eef078a0f0c280846f099a2fbc2b982b88103071c0e5861f179a096c04087d3101e41840ee490d98022d447cc87c9002a3df45fa81c70396243430f84d117a22f342aa8bef04b611243358979010124363e48f99002a2432600c7c9002a3df45fa839518023bec5bd4c018f923e6400a810d1efa2fd426884cf056229542aa8501061e186c60087b31812276c5f787cd8cd6225a3e4cf7d17ea2cd43e486170c3e2ff45e682210f9a14046eb47c99efa2fd43e48b5109e2006c486cf7d14aa2fd23e4cb350392071c0e58f9f07be00f43e487d3010611047cc890c9f3f3e6400f8fb09f333df42788bf49f2715dc43a47dd8396071405e87dd078d2ffe3368bfe8f9b07240e58a790f9a00ea7c8c7c500752d7e2448b5e8b7f009c58a85bf07b13e3e1c889751fc62fbc5bd81c9038e072c0e2844701061f443e387db007a02f41ef84691f6d3e2e336846f17fd26ae1f289ab00793e262d784fe9f030b341564f7f92ae09a27bec107173d3dee337834d0d520a6c4bf4f7585923f7c00682ad0c1622027b9c66b1935117e7b08bcb05920abc1568595069e2204198845f0c0e3d540f7820f04be3f127b4c2cd07dd074635d81d08be70a142f94f6185920fba7aec5c90b193d6e13d87ab06b6084a5d6c91117591cde52287368e9719ac3a54bbb85d22eea7acc3e31f092ca60348b289eab0bac114838c9e8f0dcc172824e9e6f2f2c1af8f3704ee0e34196832f1e8e080400e81ee9e9f1b0c3608ede9e8f2f2c79b8277065a0ab279fce7f1e77041c6d54f39820a36c279bc35f179609dc592cb2507193c960838d7a97970b7c5e54f158bee3e7a046c239011902d603880b4885f001c0018fb1076a181c21783d89e270004784c6310a3a3bf626984cf165f0f7459785cb0b4629641e745b5866205ac2da494d80da253277cc5cb094e0f3a778cc731bea0f9c6fd4eed8a9a1cea3e1c5d112cd166e30b80150f862b5c2cd82f10a7e16ac2e88b05079d2b4e1fb86270c2e14741ed83d500022fb456984d2986f1cbc32885ad0dd9001630c80051f152dfe1c88b7e93b701b440f4881869e07dc0fa82fd1101) (ReplayFast.packedGroup 6 0xdd421d81410af213fc0e585250e9e283a45ec62d1806167423f867107b241441d883a5117941463168c030b3a11fc80a894d14ee0f643389049181210dc45e857914ea2daa824c62d07b212bc2d584669807000c00085c08b3b11fc46f8671024604942ce894d033e2d042d98436974311fc3388ba10b9a29dc0038afe86ef11fc1fb861706ee300c5764bdd8ce22f72823c67115212d4e7e28b5304d10dde338847f06ed08ae0738686845308a4115838ca08b0fdc5ed433d9ac60cf44f648dd8ca223745265043888a1a2245bc615005a22dc57b82df05ca0e3416082af06661bca820c2cd055d084e003821291e3116400d88f08dd3182418d82b1055e0d6c3748faca07f141445f495f966e257a81ec2eb065a0ac281cc0271ff928de3308a36a06f19a43dc5033843a1ee2818c89303dd40be6648105198940b63039041059224e4815c929055d117e00e845e85e700b4179483385b614344198a82915720543db88aa976f211c4278ee9102a22ae10e86e7976e235211ad01304690326373864505ae22ac06482ac895b181c01383fd07b212b40088060a05322645e0c6491e561edc5e050258d7e19b432450238ae6159c5f084ce833b0b14276819c913f3d3c44f8a78873b135c1ce501f84420f9c47f8a78a03b009477d412b8256010280dc79120411da630487850ed14066558885a949f293c1564b5780222d5a7c4c123023a29647c45017979a0e82451c6db114527e628c84eb079d0c062688615055e1d8c18049bb843a2ac45e6811b90b6046a3b6c21d05b634e2345c2c114710dbe3358ef5088a27e205fc4cf09a618941ca8615037202fc39784e50d1626ec206865a862f0dbc1bd83170cde1db23c2c7850672296a0a6c14d10e20c5c3c2430d859a0c32501c6ff14052e563048607071a2e6413b820f18822e52501ca0307b9404e1628b5ca02311bc467500780e6207a801cb3d01d214047ffc555112d254e00380030c160b2409182af12a604725abc60b16ad25161588945055d3ff628e85f4974b003c7874ab18f6e20545e04711802e2ac2180c4cf055a1bbc180871117493fee30e8615059a03c44aa8b9b01260ab415785c9171e1d8c29487110ddd3fce427877a9fe3006c22c83b49717181c44043ed8a8a3e42181c3030659027604e83ec8b770c142dd473380862e2a38ec06f01b5198617e8303055908de304860d046e1ccc38e8fb90cc2148e2a085229e3f08d481d4b9185fe2e42062c0c502c12a960358aa49e1f0e4c80b4b9b89e213cc3104a5d97120e32528cf1f01ae00044af816301511efe3048f0e8e9b186c30b87bf0bee1cfa382c7230d721c120c1c02d1736060c3a64a4f8f223dbc1b086e30e3128e652d82ad05be0e323b6c2b10eda0abc19c82fb071912160a08547090a0f3a51bc245071928d622a8a468da3120c1e746cf946a1b3c52786d314b91b3e36886cf14a128d651c8a370d9a28d254bc5ef0a8a011c0c4430986122a5a7f5c45b07693fa62808b149fcf182430386a916f21c4c5b54fe58c0e0f641ee85411fca2dac53a89929fcb17a44c94be797ce04927f0c567079d3f6637686f30a9240d27ebc02719393f5610f83eb17093f4635d888a9f9f04146fc4fcb8a2e0f527e1c631005a3efe1f7821385d2084a7bec21b1a713dd635990069eb7169412e858c90c3174443042f38b462964179444388860aba539c01d0c320b247ef80d9055a29cc0fb4f5585a20ea2422c3e3108a3f741e24f4f8442076a371c6e316c5108626b8420953f182454f473f871e1cfa57dc4f915f527b635c89ec839711fc0e54f198cd63c62507c62b141d3d1e3178f5a91270bf47aa40c580d60312033c66d00cd1e7e3cf8892971b0ba45c648eb8c3e23aa788c01d1ee916fe1fc85be9df30dc47a34b7585d22dd2186c4fd06190bce01682f296cf0c645b3492d979624b25ccc62f173124f6559893c973f2e7c5fa4b13802e2c4a61bc6bd1e9d307630a8c3682bb004c0ae4c0b8b4a302a582c617160914ae16a852a977f18b47884a3b8cde28ea515c02914552afe1668bbe8b97006c55f442d8b9610b25bbc62916ed209600988248ca3185432841e5804a0792539c2fd14e52f6e2468bda8ec70ccc3b14bf58b4a3be25f5c5471839231e31488c69303009c4c04be59efa2fd201ec03d17d502060408be486d70fec1b54fbd8e5e185437583390ca13ee638e85d30e310d061c783408223189c0884fb592f2260a7d9c71f0e3203944bc85d50a860f3a62dc09b08cd12e623d84b91f3103fe29f8c5a80bf03fc02f44ab89561aa27d7c541096e0f3a5d0c5d117413e66069848f1f31243e28b83ce81ff0f3c2a280ff01fa0a8c4874fa78e1614a27d2c4a70d453e8e24388de9f3f37d42828df8897312e434f4f9988f60f3a484c3510b7523f648480e711f93e462d285c9079d37166e28dc708de342a653cb3b194e087464649a5949a26940474f8f8c6214741ea4b099612033a798c7c30aee0f3a77dc3ef05d218cc1094ef3855a133c518871f0c4a0be271ec791179d35ae2e485290bde1632690c56b09da1332614c191062a05d25f3cbe7099d0b0616082c707191f660078aa281270b34157895509e603c409080930fb216a48144c098ce615fc21b4c0580e200ac2e04c01822601925fec38d122207bc6208bfb852e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18b423f8c0300f2020c04785bd127e009c0368aff028236d425e81091af60b3432988b882830e5c25e86c50b420e94084818f1af5023e23f8671028201cc21d844115fe15542e08027010601e4316808f07be0f5428083ff07d6041c6d9895d03750ffe0838c668377050423f807315fe15bc2bd86710876020c1cb8079097a18b41c983ff08ce0f542fb85250b8e2acc309408f88fe19c40a080730876110457f856f0af615542e0802712b2020c1cb8079097a18b40dd829907fe119c1ea85f709621404292808f10e6167a14cc1071b6506ee1cf8847020e3ba44488d9b02fe319a0a0c079020e01e40848d7a810701e425e8141180611fc3168671053216741d883a70376020c2e486391306162c21785a907f20e922cec07920a60a6603c81070531145e28b8ca6853311fc0398aff0ade19c421d857b053236aa28bcb3b0b3a08847344499820e01e20ddc47f15fe001c53b862d07b219c40dd84368927041c6be408388fe18b43388a770106001c1bb843b06be114c14cc47f0c5a19c41d8837709320f3c1ea851705310e960928493023d03f60838d88810701e425e814108fe18b43388a7707aa001c4cb8aff08761694233407988fe01e457f807301fa3f3a03cc0790c5a19c41c98f5f0105072e32b8a9a810701e40a0808300e603f40038a770b92162c2f8847f0c5a19c41c986130c3220b437f8a850d9901e60a0808300e601e407e800714ee11fc31683d907be01b433883a50d5604540e586ff0f320ac4542831e874b112c7178ce70cfe11341d246cd8c5a0f642a08b6b0c261c2c37f86cd02291c2e15882ad1c7a0a3438c46cd85c227347f3408380f203f4041862d08fe4054338843b0b4a0e5c32984fe8cff096c67346538b82009c23f867108760504601862d07262bcc82082cd1f0e0ab41ea87070c720dae0b5811c810711fc338843b0b4a01e407e83970c5a0e4c041867f0b8e072c25884670ca60dac30946538ce218b40e5847f087612c40a08c0307aa18e41f686d88b8f11fc338843b0b4a1704013895901fa0e5c3168c050ca615ec2e383ff08ce0f5425886a3022a359438587268d033a943b98ea08cff020c338862d07262f52329c47f0ce210ec2d28959028218b460286390b160f542e686a9022a1acc329897f0e35171e23f862d0ce215ec2e383ff1f95112e3348ea4874b1d241cf408381fa020c74f435f8b9a2dea14cc14108fe18b433881cb09620682041c0fd0b82009c0418c9c82b723643d9408380f219c4316847f01fa25642e08027087611041d285a5072e300c60283eb134e211c3e38ee9112205fc79681051bd619fc351811503960d7c0ad8cdb0106037c225415b980a15ec338847f12b21704013843b0c5a114428b83d50532056c589467f86c612c448d8b1308cd0e966d18c6b1b920fac4d388471dd222440bfc3cb14120e92041c9a710921f4c06f808302fe047a281c807134d072e0a0847f0c5a19c43518115174230d20b7c3bb09a101e603c80fd82de11fc316901501fa001c57f85730996072a0b7c14108fe18b4338816f0bd2140c7db8f8f000e19fc21d45038bd2050423f862d0ce212d43518115099e147461a416f82de13421ddc5731fc105be2b9856702dd01e603c8db082df140c1e740fd88fe18b433883d914ee14642658beb086d01e623f862d0ce201e407e83b102de001c57f843b0ae6159c24c83cf0a260f520b7cc2b180611fc31683d90b8229dc0b781bb077503f60a0847f0c5a19c407e843b086e001c03685730ace0f6453b85410a3a0dd425a8d2881fb050423f862d0ce203f453b83d5000e12bc57f857307fe2fac58581a1834227fa07ec14108fe18b4338851d0a32144c07e8fb7000e2bfc7c8867f896234a207ec519118a2fac268407988fe18b403c80fd15fe001c03983d914ee380c0ddc62d06ee12642e98b7a81fb01e40a0847f0c5a19c42d280fd0af639fc1d8837709320f3c4ff83d50a2e068661a879b0d460dcc7ce40fd80f216940a0862d0b1617345bd83771c0501e623f8671087601cc701847f0ce210dc0a0843b000e29dc2e48b7d0b4e168c2d485f10c5a2dac0398c05037601b46018377187623bc5fb899f01fa186c3858c9d1a8e099c03c81a11c2a332c7088c2301be1dcc49340798d0219fc48e89d512de27644eb80790d9a33d2340c9af136226cc48c86cd01be33d233fc67f0d02277c49089eb017227d44db4375879e119c2e48436828311fc0a086710c5a10ec00383d9086e15b42bc8a770a820f3c6048a750a4905061ba82bf129a0504280847f11be0dd403689e113b61154220904920a34144829c107021235f2828cdbb1c070414701504993b6155416690491f9f3f3c6d850498b3e257626b895d20a9296e0838df8929b11fc3168c0302823c3c03689e1129a179c016882b0ce20f541ff89ff141e15963ca87650ac9167e0838db48b3b086c59d43a5843e190a0a0c62d08fe0dd42ce849311be300c1d28007028227842b68cf689270c142cf43a58b3a0dd423f88df180629dc1d28311092633da45eccbd04b6348a2cec47f0c5a009c178893f07b229dc2a084af07f20e9431d859d141e14922cec5e508cd0dd652d8374874b18b41ec83a520910506316847f202a19c41c9814086eb300c23f862d0ce20e4c2ce9015117a0506003881f13c2) (ReplayFast.packedGroup 6 0x384481287e5113220543db88a5115a1dcc0858c7908162b5c13184d508821b5434187210d56196a085c21b1dfe2f145e1821b150e2d0c57381db068a0b641418321021620da2dec5bd16da2bb46fc4bb38cda289a576c6bf1bee19b430b84ef01d22cf456b85c90a0216342fe83b307be289c5848c768b7b2db435f8df70cda166c3f58c790436300a216c3f70c2e272427785bd15da10b41d94b6d8c2e2d2c70a473596462db2022cae3008a1cd45d94b6d958e080c6ed8be11bba378c35f8df70cda169c6ef87230fca22945b684170daa0acc26a82ad099e0b5c60245a789de2cf407485a71eb92f866ed87eb04052b1e5638dfe8ec30b5c3b04ac7958e37546fb8ca7177219ac6fd85e1043a3ba45f04ccb85b629f2653caf9040530ee26884cf0ebe26e25eacb7d1c252b1e56382028c7318e459e4203840637ca521c66d0a0a033c43c8bd309920e64033420384062f5425e899d1bee1b9407e4a1b98760f6237dc2b305560c3c3ad86fb0e02288c5218a1a987711a45ff4bd597aa37fa616cf63118130ae6b584ce97ef383c70a821d204a1edc5fb4c25888a3e32602c50113d9300e2f08ee917ef3bfc6c04be19dfe35ea5eacdf7040637e44a0c9d7128238025d0c6b90d7e387a4ebc66d1c01250635f8c26840737cc79282028ec30acc4a042039bfe37dc10189d71baa1d845d04bbb888e30925d0cdd505ae37945d08bb98d7237f23b6c21d20511d866fb8de50ec237ec6fc876d05660c045db8f228ec32e0c1c886130eda0acc15787611fb12e8633585e11dd223546fd49d7840626246f989d716fb041c6c349d79bee275c3608bb91bf9275e16b86150cd61b0425e8de50bc2232c5be8df51f3e275a5bfc1071afd275e80689d693132dfc6ff4479805611e41ed42039bfe26246f2820317412ee626b86fc840737546f98f8104052e866f98df716fe37545c1cdfb1bea11142adc21d179a156a5bfcdf31bee2dfc1ca8df896ff1d3c6fc8dfd161719ac67c8ee4931337fc4c48dd516163792545ca8b05592c2e830876d9bf61db46bd42038d820ab41598dfd09ae080a4c4cdff16fa37cc6fb8dfd0cd61ae43028b0b088a009c4c44b7d87221d3a585cc731baa37945858b4384361ee259dc2b31ef92c2e6f282db1af5143e1f38bd283c3143c0f04a9f8e5e18cc1748bbb1f72148c54f468b9f2a1a2a459c6491132413c40a888d09aa22cc0ed4aef8a0a127a56dc01715451ab63568fde9567086c32487b9102a0b5c8308f4e8fc71f8c7c24a9b8a0a0f9c53c87e38fc63eaa54bc0210065249e00f8abf059a13f44934a8b85663cd2328c651034a2aaa53bc3e50739289e10d85e111323ba47958a1f83fa418c60341878c32061a503c22f059600cc52f8b71055e00644948f6a8bf300742fc49ff89a615543d949f589a6133c77985cd203525b6156896d055d27c61f1901693df004c01949e3a03e278c44f432b841a242419549eb89aa409a3b3c4d117ce1d9c4efc5a90b19276630f8b4a93af3bbc77483c515b607f23dec40d0f7927561668011170527363038b4a8c73147428c85130c3613bc2d38639079d27167cb838c936f2a2c42f4807803a00ca0d5c1ab100e0f2a23cc47907b126c6165861d1e963f6477c889306660aba4d7c61516fd265e28289ec92bb134c268850112b9260e2b48d7892ff009c1e78b5f07fa3eda4b8c3e30e95171e335847f888a11fa204c4090b8d1f362aa87cc92df418c4f6495d89aa2ec24accb231bb5152631587910f5a15241f9494d887a2c9c4e2477983fa0f8c3bc40918b6602440cf4233871a08cc17549438cd23a4a493c5510245034e0db80d288f3144c23c48d999fa36b42378dae8dc7193c371471f9b5a2a8c67e471787fa0f3a239c77d0e4a2d0a1f9c71712e21c7a1dbc8d917bd0ec61f984730762249c1db46d1961615cc268447586ae1a9221bc671086e11d436841a5866606921fac01f07e924fe00d80ae87eb375c278822307690ede30483b6879b007c2788dd7076a0fe400f83f509e214641da83f307920f343e183cf0b520e92493c001000610ec30683d890e701cc2c088730871243e4f88481121e18343e949218ace2d0a3f4c4e30fd12476338843b087a11d41dd43f589c60fd41d983b50002142a487c90f13e124662d58be08673040c39e8379060e281a081c1c506721baa04bc2a30966025c027810286a7035c1a981bc921f1834472433986721e0a477c015100123660008aca8e9300544f747458a7e1d120b7c5130a32114c0b788d90c121d220b7c51308e61e040b747498a32144c22988d90c1a23bc1f9874915dd23be28c851308a61e041dd8c2c91b30ec41dd843690e7120450f47d380e200ac1ae8faf07b1150600a85410a7e2a5a393c4f10e4d1d2600083b68b4f186c4dc85a701d11c9e00a83f90ca60ed42fe81888d270f3c34986cd0c2e1062366c01b09d23faa349c4e9144d18e61f98fb10766000431c465387e6009c5788b1d0c0e18e62538aee8a3f147c48745c7880e0f3a2e0c45309d230245dc83b68b7b0fdc08645a186ba040c80783731f81114e22989428b3b2d0c1e7458b93e2169405a45258882019a24cc86f1fe511fe28e8d1f027910be1768fb285e718d426782f309a506ee319813d0a3a0bcc267414180e61604349408f80e615bc21f40838932)) (q (ReplayFast.packedGroup 6 0x41c3488f591b051a46083879d12963182327c19d16fe06743278492880708e4463869108060bc430a86970cbd072e0168bdb137e072c506464f833a042c0168df70cd637fc3608f1c87831f741c6419d9bf237cc3d4819d0782042c1a8c2e91df609ac1588025063e09461b8837306a2094424d43c18f52042c0ce81bb078237d46fb82e907de3bec13589f50562219415980290a020c7c1a8849b042a076c4068eef117e34541e243c19bb2042c1ca8df705d23bec13589f5056221940008029179e140428d831f18e2343c38c835107ca11bc24d864f0c260f0426a87668f5306743a4c589021506766fc8dff1be606744a08df68e630b5c4f6419d9bfe06741ca87310c423db2398cdf702161d247fd87308eb7260c3458b5f17311d26016888105ae0bcc28087370e620c0616684f306011cde33587008e630e5430984f318751c066fd89ed1bf906766f9819d1312042c3808dfe8e07135437e47019bee275c7008df5019e1114426886d124a3e34639894b1a2516fe23787fc895b0f9459a419d9bf2042c2128691005a0bcc4408af707720b7c1728707033a0e32212c02d064626bc3d482f313f222da1a2c3170719080e1e783fb08f102fe28080be8217014c6f240fd871e186c7b8405380a61094101810b1bee1c0c07e84ad068a16fc591821d0e6219ac3dc82d705622a145c48bcf126916fe398866b071e382470d855f14663c9c2378d1d08921c021a2c38f0cd628fc6ea821d068a1ee416b8a4e895b080c57c833f8c3613f416690410fbe2e4c37942498c3613f41668f4881fb080c38180531bee0fe401383d908d22ffc07e8703004e080c1fc83d90b7e042c58a8425067e2e245a88bfb04910cfe4c083f9095a147c27d8b1d067e2fd4438470380a6080c6fb8b23124e19ac6398345144d190600f84f11eca133c5f3851b13bd178e4e489f70e91032631c851d027a133c2718735204101fe28e854880a71094101810b1baa1c0c03f8df9084a042c1018df700a619ac06485e3043a1cdc16b86410f711cde4fa8a850a2a1c2a39ac5cd07e5178e70d8e171c121aec2f08eef09e23d9426785010a360f142c683df0bfa2c72064cdf700a6109433580c90bc51b1e35d8ab28bc7386c70b8c7b0d76289a064c641156631ca029c10b084a080c6fb80c90cd637dc6fa814d0aaa15d42b484090a92140428a8053112e144458e8d1308f6283a2a4c549099d0326101810b084a0e3c6fb8dfb06c231cc3358ab3043a37f477880c90e421b1c2f182d71ef9043616b8b3a80ff0e3c30d86131bf2186c3e7807f01d22cf400a810d0a36145420c85f10b191c0e0858203084a1d6c6fc851d027a133c27183f30b9a152481046e58c362d2a212c6e50406042c21287030e622c8c1c786170c26199c6fb8a2701fa149457647318d861af470f47038ca6080a372c2030fd637e2212c617071e0d82101c425092610941018df701fa1b7636186e48ab7135c36e43bf8c0a213443c887d14660efc82a44259be637dc33584250e06376c70784450e62156c7034731888a1cc463c802711562edc4378a6a8e632edc7ab4703884a080c0858dd507962e0c6fb470195d23332212cdf90406109408546fb84362f3449244259bee19ac61384250c811b867958f348c83380435d8dfc884b41041668f8115560b9c5c943cb8a3a134c267838720422cbc7c790150bd2009c20d42039e4a080a1a2c6bd06890dbe10e8f3520c61ee21a2c1071b090ad633584d70d7a1bd2101cdf904060ad40f58ffb0c410ad6085820303d6147426786210dc21eb2101cdf90406042c6ea82b51bee37cc0a68df51bfa155433582dd18e6111424c8f071e323ca469a881515621b2c1ef850103ba08542128c23154e344a16ec21b07ca289c5588d25109e204c0ab86cb03b50ad608581eb027a15a47fe802b0a3a1e447b787ad1ef61cc45af4203840637e2141c4450cd6237426a836f20121dc41598aaa840718540f5410b9bca2b1c085820314ae2f520c0c6bb0c9220542f08ee907963d3c5a18ae7068a0adc15a8283106e1f8408382dc82172b1c0858735040637dc380873d03021bec39b90250f6e3bfc360866d0bc2232c486888d103209bc6c18d851afe190439188cf0a0a1aac38184690f0e1a9239bc21d147d1bee70f8e0d1c36141443b41818e6a1c046fb8203158e042c25e81810df61cf400f890b204a157c40a873714470fe40138a1a8e6f092c63e8c7b0e4608740ed8a2305661cda485cc811c3e386c58a850110ef19646c446fb8e6a1c041018ac702161cf4018824b043612f40c086c11bee03f433690250abe2d0c40a82d70df6076a39ec61b003e13f44938abf059a2bec7aa873c8eb7186c2df89268e03042c3608735158e080c6fb8a870e0203f4336855f0fca21dc2928c770993007c26445258a4a098a264c6c10a0a2c2456684c88e031b0410d80fd0cda40945a1881503b60acc16b86c10cda1f9443b855f05560c3c3ad870109921354033844112152a1e2cd8a8715db041c6304a878d822ecc07e4653849a102c493459d879a13c42df8b15004e194c28585191f221672085c73504062b1c0858df717ee295e19085bd89e230ac7b24321879a13c47b285fd099e14642c642d9842a295a086c4ef021a2cf41d985c916e5042e30b8df716da19b435f85bd0fd6) (q (ReplayFast.packedGroup 6 0x341c68589ed1a11072607889550602410416681c8817713c41b384590a5901363a6859110de013442b8679020a02ec6d9467987ce1f1a05dc46f0fd636ac10d880c809b01042c8874d10de215c082814b03f206fc33c824b009a13c426785010e7a3a5a026c3bd0652086c73e8e9707ca013445189a9017641b233cc7eb072a1d3c73e8e9907ca0b7437d8d250cf23032437c1050e9a1644020886f10ae191c3ce837d060201fc6da8db70d7219ac51348778d72289a437c10510ae086c3238dad072a1d3c3f58dab1b6a19ac23f8db70d7240a242bc10518cd20de5af8f8e901b40643fe44ab8cde1e4431584ab187d1d363a68591101a20dc0828db30aca216476488bf07c614046eb8daa906f1fac0828dab103319ac2228a610a0234d2406c0410c8d1f1e60d85648e9b1e742c88027169e0df428585f50a3225fa323c1051b5d092655f82491f02093432381a88e7f19bc1c7836101fa1cfc78a874c8f5319ac3244565843a15923bcc66b18491dbe3128ab68dcf185c1d9459182123ce22bcc6b91d45103622482f6828b18841be40b18cd63c7203ccad505d5010603c8041028a2abc40f4079828a34ec03c8041081a02c40a2857f0082134c268850109aa2ec40828d94881b051403c83bd07261d3c5d5857f09a6134429f840c80f301e40208d8c881b1da40a68b30828b10340208579028a3e8c6ed440d808215e40a2817d1bb501062068fa3081a1f4402085791bf1103620689db008215e42c840798af201e22c8c17d1bf110360be840d008215e46fc857f09a213c46f9440d82fa1b9c02085791bf215fc1de867309a6134462a8c3d0b22140426a853f0006001c6398bb10fba03c45a68dfb146e258c2e98fa7079e103424546e78082161233bcfa302f916160418df48af316147d18578821b26440868ff48baf041c6d645858af205f646f80730b0a19cc18e817d0bae1dba0becff5063a28940be45799e4a12f40a2456d810638aa207c3e5071105160208856808f103c0a280468acb204c40e86e680830424020810513b636c218bc6770c890106020856d062e01c40fc83930296007c3ee80a50ef2291c2438137089e15e45a08a53023e04941828f791f621594416456d808201c43d483930fa204240528e7f193a19cc10d83e507121286409881d143d01060208109020a34ec6d8404180820e860828daa862f19cc54841b98ba6258a020c7a9062e010408481b9020a16446d841b98212327408288d70c76140426a8bb118d904ee2268cc080831ea418b81090ce60e4c0a5813b037201042508c9c82771ea4339814b1032010610d83e51562216c42783c307420e7c23484d5088210ec4b380030ada1f7467b88ed0276049402082b30f8e2034603459191ae18ec28084d50b2120663d4831702120ef41c98819175232742bf88d70c761da429f8f0090330e4c3a74317862e04243d48f390b33235c31d81050a0213545d88db2862f042418b83930ce606e479c84a18afe053218bc1090f5219cc1c981050c4626d45798db10afe1da437488d7103e18ec3c983170a7e000c00384d5146e042c24583df17d622542348c08891701844a78662890b1af4756447d802e3c3a21fc3df1f55054e0a986070b32006c22a83a70942053a0a9c06d0c0e16647a083a702a612121e8c57f103219cc21f8b2707a211f424548198a2622ea3f0c4d309a214fc29485e50f26258a3d4c0830f3b04146d64779948e121c5074437843a2b821d7c3af09d210da39ec21d07ce227c831805a8e0308745e0890c89831cdc1a880910ebe1e746fc86c10e02130431587a8898318ac35e86c11c32387410e873d1f02381416b8a6309821de23cec7e10d8218ac3ce47e18c5a381a3e5c62f1bd51d7e048875f0e6e0d446fb87e10f9619ac3b647e18e6e25623efc3510e6e1f2e51f8e0e8f5318bc6f8479d8c5a382a3c5c62f0c5a37a239bc0910e6e27346f947499be21ae46f747379baa1cdc1a880911bee1d243afc62f1bc91d261de8b828e6f37d431680908e0318ac6f045bd888e21121a8c623012104ae03d80f120820ccc50941178a1a27b2085c73b1dd60c1c15640e58f9621641f38221025629e2048c10b01ca02441a88d7b022e296a249c5551ec90d463a48090822f1fac1a840919e4a045c04880e50b7a37e2216c50d1636033a08bc09101ca045c1908bd4822f042c07284930e0237dc048802d085a2c8c4eb8e011bfa1dcc08b8dfb0e4617843248899112220544478a2314361b5463983df0f151c06048833f01c9124e04884928c9f1a340d1449381ca0c846fc442d933a2e84216863881233c94072810b1bee0244249864f1bf11a465dc8dfe8c9f193c55a8dff0cd637ec6fe87231dca21646ea8d7b0a1a1cdc45f901f05ae263444080251899193e30d81a909de2cf407485750ebe150e29485430dd5124e6fa8091821603940488df884a32efc3c0852c812300b400f84f106ce0d043ee859d01222f9a0cecd871b0627b46c241018e0237fa072c6910c9e0ef40ce8493097a042c1748fbf055a0ac4542800700020094014831f179e0dcc1288b6f1dc6089407289790a860c44397845d020213fc0558cf68d231d24249464f833a124c08581071a6e3efa249c19d0c9e124c0858df70d222df23b3c02904ea2bd2348c66b0d82181442c903f15de) (ReplayFast.packedGroup 6 0x1cdc0828a5708050dae05b802d0c6a22041f982df05ca0dac263ca2d071a0b0c3a1893908bd0dae20e8aa1016e00b431a888105ae0bcc28081bb022a1cdc222810506d636da23bc6bf1ae909de1c682771e3d100e6df89ed1b790fce12380b686d727b435783398d7e3742125c2df05ca28b42ac8b24848f00b431a888105be0b9417985190a26404c1c68b9904ee11dc78f8402816f1a5c05b824700ff14742678631072219bc7b6807f1ebe2e6a123c24b016e10741c8862d1eda2ce419c8247084a1d7c30f8de6867318b434b86391cad092e05b8b3903921dd4123c83b0e921ae40828da6826b139c5af40b78d2e107419c86310192169c09e85770a3a133c2d18f09004e001c789863117121e344aa84e71eee36746998c8d07e62d7c26382ed1f1e12bc510824719ae037c05b8fdf05920daa05bc24b0a2e02dc09a89168b4f171c19c43cb9e12009c7898391018a091c7c743398d2e10741e587810f861e142d386390c360c2c59e84ef0a260ce23c0c3cb0cd61e0434b87d510ae155426884d31eca13542808e6d1cd625bc1c14857879619ac7938441079a395a1e5c69707961f0c3eac4f312aa144c3ea483b9be204146d447d586023e041668a04879717d461340c981920f2a2d3c7c30b4e1e123e1c7c31cea1afc73b47c38d761ae473c47859cde1afc73647818d2e04543568e688ec30d9417546af91323c0c53686af073d0f762238a0a87b7009c69083dd07b610045af45f58cda3992296c1eb177e17d4325852c8e9f19b43b984490d051a5e53986968e7b006401947118042044225cc44709711a5e31b81150d2e2f1c5a783b88d2f18dc08a8627084a107459c80908d1f2d7c34f465b8d82290a32bc22f1361170627185c08c9f01a452842079796081a1d7c4e3075d04ae180812a867f092419f423385fa08ca081c60702050b8e439890e846f0b8c11b464d80d61c42239c78508e5011631380448c97138c3c045418bee1502319c635030518067ca8a388bd716cc62d41cb8c6a072a0a9c01b02a5084e31982128b7b181c0c1456589963ed2298c4a910c112e633689ce80f70c0403d43b1889e0ec2181c2970605011e0ea8046879317dc25c42079716081a086c51302190ede56581fb076e0004244891917d90bc612d8c42822b045472f841d0c6a00b41798513079202442b282f0879304146d942f18c6a00b46a48e311d02220417282df072a12643eb901302c20e34674827710763c7c64f41158fd6045471182f1022a10741e48737084b04146cd43c99a62111420e8aa10792133c60b84d28793144c24c87d7079215542b58f1916be0f7c10043c98a32144c6968b4d19aa25fc41d8c8a85e3045472b424780d62d645108ade8403147428c851305e2189c7998007048d068e31384cf09a60f542a385770ad62d8208ac02d037618d44408a0305e6144c212810b022a0f240d186971e19068e1e48635175e068c326864e83472a643504115805a18d41ec81150c96195c0d1868f041d045601686350a62045410086090cb915c635c8e528acb2efc798856b0f8513360828da488070f3c2b58565000613321dcc63508060ee22b2c1930bd513360c98d2e898f0f3c2b584cd0b5e34ba123c4c70c2a091c35883cf061715ac6bc42478cb6197c1858d65048e30bc35244c7898e1ac41e7856b0c0234ba263ca990d4630d434f419780d617940cb856b1a5d128e0238e2e85a30b4460f440d99c22ba464b425199ce39fc2518c9c809b0d0473f4047808e013402081050ae1011e02680470082080e59c81050981011e26380471d3d01361288203008e01340208db3072a36bc206886f0e7a1594280884d099e135427881571b5510362b28859109a21b42de8dab1eca15542064251898e36c2101c2030e9e011c0268b391b5a00ac6d98bdb11ce123410e83df16b214641288dab0ec2331403487d914420d723b0c44704b627f23a7c04d0e9e00ac023848d1fca0df23a7c4c71b81059e36081668df733a45748c9e898f041c02084c7021215c626089910ec23fd2263c0471b65125e03788b685bb181c5784203808236ba023c04716720b72086c6270a32080a023cab5008e0b7424b810d1939125e1ff810d05b903762f08a331dde131c1e34047809a0b7437d804701ba339c15ac107198903760238991059a008c7fa82b300220b5c15a8e7f088e34e410a867f03ba401440983df0faa037215acf3b020e0ad46da4047802226440378b11031e011c07585710afa2d9c7d480a9079e125c2578aa68df70104364ce95069b041c6d742dd956a0b7402083a109810b7602084c1119e23741a6804d020a1b240e48c670cd60b746da46c9820a0e5442b874f0cd636d424c8cf904b61dd440a88b120861b240ee44a19936127e2508859109a1bec24f44a18436128246ec041101b13044068f38869b013446e834d0056189c77e85130a320c8c5a783ce869b2374313804d0056239c2468bdb06fa192c51d834d16d52376020879d0981233e02088bb8c8e130245bc38f1e8922ae2d2845c914704146e3486f98ce215e5748cc4901b01043e3c10909811e560838dcc85f721647724131a07e1b04499404d8cde010402684c1063a26448208fad0f2a1e444c88ff505f604c23a6c723203d1bee2808fdb02ad19e62868658809b01340828cfc86cf)))) (q (q (ReplayFast.packedGroup 6 0x1f64018839103761bec6778cd1043a1afc28541bb85ea011c59c84c1020a330a081c0531396040c0dd80831cb5040e02987d907221f5431081bb17b618b47b683df020617d45a685551cae3c5c66a42d98a06217a100c6490f6e0b6c77f82d913d102d610080b4868b2ef4068430987b638b205dc01f01760e9217ac05300e212042bf89e084030c2c02981410b0221cc08184791f0e134205ac0b5040104d672b8bbb19a9040e029802b026902d63068053005601c424080b50b1610ec1e8857306ba12cc1dd851309ca0f5c2a681028403014c038848105ea239430485190fa6159c27584390b6226e20ddca9d00a504d677e85190a26014c38b847881930c247bb4053810604d44ec805280ff0b6c81b4053826a29cc316807f019204d40298f130b1e18e42fc405380a63a6a03fc0c9037604d4029807f1b8d032606481f9026a1bdc100851684bb1afc363420180a619740ddc05316720802064c13500a60d14316825d037639cc28e8f1301920f541e586ae837718b41a2813500a600b40dd88811b8e092c100425d868a04d4029807f0cde39cc0168f4704b90d1609a86f7068a145c316813500a600b4440824b075708046d7434580a604d41be8b390dd237dc1dc825d805a091e5e583f2840304146fb4135826a08040b7c3b102de408c2694201840204d400f864b04b9080612380531672100c1d54135810604d20f6c1051bfd04f62c0807318a904d60298e2d00a60d141238201027a04d4358413d868a39f42b4813d1d363a5c28e8f09099e009c26a8c9b08ea418c0f6413d9ce239cc28e8f131e1204f4267802709aa32440f682b3055e2e2431845698c5a1cdc06488a28403091c02983450ad21bbc09acd01040204d426742018a26146410046ef80a61ac632387368ad3091c02983451d2e014c2b486bf1cb6087455090288ad3014c74e450b8cd240a21dcc1051b41091e0298daf020a091c39b434596721cdc358862d005a22047ca82df0a160ee457b85690689142e0a2837d005a142c316875b11011b1e35c8ed48d6304141d5465d810636ba23ace7d193626dc74b43b79dda19721d5cd91008e3682190c2b1119a1bfc23a425d8f9e0eac1db862d16961c9c27883cd1eca0c8430484cf17ce302c12e81a1096205ac34f86ff05611abe2fc86970c32163c31cc13d207218e20bcc17905611a5e2fc8517005a40b422f415da05a05720bcc8af02f11a3e7cb85f905922d3c30386e9055a067c0c38365112616547e2903b05d5192e05d84f1079a3d9419084cf0db211641f6459d839204aa1d2cb4f19f613c47b284cf17ce33dc2898b4106f23dda16ec4f105ba16720c3c2c9003a40c415640b7874a35dc35d8d7280a7014c05b864b00ff0e44337818700fd192e05b80530c5a07ac4e98b390c9637fc346c1051b6d192e30f864b1b562c2c6da464b820a1a443ba8df2816f014c20e862d016e3c4c2c78f09027a009c539863981920b247ef863182d616521d5cad30755171e76086bb1d8902de02980b703f2145e1648fdf003a0ab41a782eb06f22e4418f867b06c911fe0fa87e703ed014e02980b7083a0fee59c87370347011c3a9405387f6014c20e81a3075638a402983db08fd068e029851d12aa107402983fb075602dc2e381a2875718c41d58b4a834711dc7848027034511de3368e8683473a047418c970d8e3a1a09ac13503450fee0298ad307f636ac2e3805287f7014c28e8516874b1ae423b40538256014a19cc0f100f6404c509418b820a3662029c18b016e0fec19c8e35067219ac20e80531c650ce631683391d5a19ac75886bb144e167465143398c5a107455083a50672289c2ce8c66874b2a8416d83a50d721ee42ce8a94874b0e9435f8eae87f70fec71a83fb0c71014e0298d8a87b719b471b405385b61ae431681f90bc21ee446581051c62087c431805307b6320a31cc66b1c661ae4302884d10da1dec71445a78cda3ac21fdc0b703160fec3358ead1d52087475886bb20510fee316818b016e0e441fd86b90c42184c3338605109a21b43b6877b1d010fee31683910c42184c3338eaf0d7e0e9416d8db4874b1ee410e8ea683170e940c583a51c5238dc7198cf903a10e9602283b717920fdc000868d1e65045619c811484032d7c1e783fb0401062e0c58dab1b6e1dd419cc6b90671062e05b841d0a2e2a8420e862703f20e94082805303163a0c74382f119c10e9620e862703f20414029818b074a14b61e98eaf0d723ac21e9c6bf0d763ab21d2ca27177602c40138c488317146400b8fc71a5a063c01383d303160e9228bc41d09a6133c2d184e716be068c28b43db8a020f6a1d5c51d027a133c064856b09c60eac41b4517820a0d421dbc04517da0edc358864a87ab1ffc1ea43b7808a1ac41db44c78ee6410a1eac45d095e129c1ea4403820a1cda179c29d041d0b1e22f82c91fbe24e4197831e822b374c35d8dce816f02dc1798513005a18d44408697022a1d6c31a81bb005a22041798513206a0b7c1728a0308060dec1638a49055e0ccc7ec86ef0c1213ac3474403837600b45cb838d172a1bac5cc84eb16bd045605b802d0c6a220416f82e50d2e0e4408a8f6d0a5a18841f9ca2d13890dae0828db8822b02dc016863511020b7c17284c706d60fcc20e80b7005a18d444081bb15420b5c1798501022a) (ReplayFast.packedGroup 6 0x266436584848cb733247008dfd0cb3113401a45c18cd63a52274c66b1cf906e6274857f11ae06e42e0464b8d761ed2320c72f0dd63ef45cb463d989e0dfa31cc8710b5a1efa318c89f1a91101630b84048c0301cc33887ba8beb1dcc6a743cb90560f2c62a45d58c360dfa2e8c46f07ca27ea064c3e70191139631d84e511ad0dfe1c9862f06fd054e30681528b6318245a545a1971e3dda2c5c39518310b4600b84fd049a22e416886d88ae33a3c3728e7a8adb338c6078449182915a60bb870f1a5d021612d844d01090fae334822107d618143248899109a2054446869c8ab3088419e454d871e23ba256c62f15f10ebe0f5857f075e18ea21fc215087d1216495849888f3134c27284d0812b156404a41eb8c5e07aa152c7d10099072e7fb89a6819308847d5404d83960324026827d0c5e26342c482d709ea3a2c6d88ea31d2a143433581ad1cfe111469f889b193a231c74f41ad956a2be474f89ed1d4103262eb80291df6252402681ad095a0324118c6c109090326337802904fa1eac77d80c90f0e283410a898d05ae141438488c91e56210c3c3898d05ae09f4506860116ea0a8c06b846908f106b64c682d70c5e13d43378a0d04fa00a477d8af90d16147411882a50f561a8c3c384690a9a1b047548db71d0a06b4651454d80523bec23c8ea91d36346c74244ad809a28344c680291df63e543ee823288f3141438487f111a1107e33b83bf82123c921cece97113e326a198c3e307390bce77283bf109a037420f8b2c8293219464e404d83f201340a484f51e721592107c31f036f0cc42ca4149809a13d42a640c9820e36da04bc62f012101360e58097009a05240648e8a829313d450b40c980523bec0a48ea51b6232742568ea2809b025c014806f0099025e06481210052052477d83b304fa18bc506820f042a06dc177809710460a943508667020e243479581d904eb096c6624235993612b474d419187ce08843f140c9824203240a4c98d141a0b9411a412180de00a40b08017031e183c5b3888120260b7c1c6827505e62ca2064c0291df611e4037834104fa18bc506820f036e0bbc568809710460a9435286a108d2199c58081cd0fea365204bc98d05ca09f401489c7141a18bc77d806f0a3a08cc2ac82c5032205ec014827d0292165404b85870bde168c0648120841f01bc014871d01a22ef410745658f9602422a6c62f0212024229cc0eb001e017228ec6290ecd0ede1db865e89eb28f404bc62f012d035630d80d4812f01c4243827d012e291a1d9c1071b71023e04784670875035627a83b2812f00a406a8097041d14660128ba48a27190452b440580362954271840509a615dc3498459159d101628d84050a710b761f282dc8a17135c69e45038d7238ca275c3e51a4d10e61d183c7088211a421c44e58a0227aa246c55f0cb512060398c1888f31b0c3608e5488ef179c697447591be1dac2348441105111c649987fc880b10143a2441b8aca14a42ea817687f700a47f143db843e2a6a1ecc80f020e14146cc43d7971e139c15f89e487ab04f43fb43d19c5a0bd64a482f4879b1fa448e43cb8776139c368419387c6064a1dcc60510b22134422419383262d1a17ac7f70ce204f471742e387ce11c216ec3890c09080e21d8201888200d20d5c6bb1c8d064e7ee904e8317006c035845b13b905be2238a7a80bf00541fc802700a62c5402f83d882831e2c048410d8892019a02fc5d1017a17dc02f40bb8022064c09240b580a638ba02fc5450bde017a03fce2d0c3a3a62029c05300563c24029802b00fe24dc0b7834105ba0f347b2806f01763d6a03fc07f00a600ac3138efd021a146417a807f1396014a03fc07f00a600ac1c88ef70d2e2ce405a407f8402014c0158adb00fe01c4240888304060b8c23384b31422050203fc07f00a62b6c1dc81ab0faa062c74d8ced1d620f4c3368bba877301fc0298a9d1cc50806029839104020c8603880a48317011c59c818b0981080603f80530f921a3439b41ab80fe3a120a2c3df040102d6029802b07223bdc05a869680ff014c015839100fe3bdc34b805300560e4403f8ef7167202d600e868e80ff02d4029802b0c4e3bf4086851900fe0bd209ac6bf144d040e35f8ec2816b01fc09a87d500a62b6c473850103f205140818bdb16b2106c25a848d06421464041862d07720f2c0d583190f361a7c33380b510ee33aa0d5cb59083617c428c84b700a61cdc2c6895f09a2035c26a810504de06ac6d943cb98ce327c32c8ca0828b1f540a2414188f205041ae43a58d7e15c2081c3a5020504d603f8053005604d43138efd0a32043417ac48d040717c4029802b15b634042768b4d0b4216a40018be6826b020c0298135153a366a09ac203026a1afc35c82f4826b014c09a8a9d1cb504d6029820315b60f2c54e813487972a742fa407f80a6272c03f43b999a2362c1dc86bf040638da1dcce2d17760f6c59c81050ebd0bd63ea8eae837728746d741039d023a1c6d58e29043a1afc16d87b908ee020c73e407f820606ec03f82f5077a02d471b86bf0cd22eec2b68e2c816b096c1dc80b50d7e3aac6658db8816b096c226863d17762aec7558e970ee602d475343b981062a8217ac2f507f50ec659c87530e6d01fe08183a51d023a1c6d58e29043a1afc03f43a5808e38a20ddc10300a6)) (q (ReplayFast.packedGroup 6 0x196a080c08f00760a1c1bf81051bfe236c70080cf10b220bc2348671037e175430b83a7052637f4239810104ce1dcc09989b2850f00ec04780530162025c0828db711b236bc1968501099e134c26a85550cd610ac14388671b6a3c0c2568ef51b550cb645f885510d61de43358dab050e12b46da43239d0a033c74342878d721ed211bcc11091505264e487eb16c504c635f87b4811f00ec029808f1b59027e17482b10b1209ac1f7863d06fe0c7c71e827b16de3b8c371849a811f08dc098803b02920a1c1f782e9203a0acc047803b00a632642228485158a338c04f8e8c846f00ec0988053029208dc1438e7b00a63bec00087cf1d1e407464c82e905620c3c1f782b30cda023c3b9856d080a3a3c35d82b3171a3a343c38f4f10221d5a143c0531d2108de74985891d21052611b863d011d04c601d8149050e04c437b841d00a6041469a87371d26404c0958b971d1e1dcc1918ce301ff01ac00b818f1a5603fc20d432384b60842143c03b050e052216ec2e505be08147ba838c850f10740988053020a1cdc74980531cf60a1c67184f11a56133a143c0530892096c01a857084230e5c03b844d04ce118452541498076014c0a4863d1d110526047803a82631bdc59c8403016319bc029857f0c76276c46b83af13422d2429f85e50bd20dd2047c053020a37d201dc1311a8e02c4098808f0076052474a8a17042240742e88c9c842304c41088ea2829308440988148842308440988db0842302c401d850d050e22fc42a886b0ef102c60988e8b026202c40168efb1d4502c60988e8b050e084401d86f7133602c2143c131011e3a52108c1311b6200ec04781311d2a07e474581050aca0c7405886b920823a82098c59700760a1c1088107026240742c48a1d0ba2319a098c107026236da143c131020e36dc77d802d1b5908de74d8fc31d1104c6047803b046e141410884210262041c084809703760c748208db4846f041c6d6803b0d820844058c02d0c5e02c2108c08f0699080e082809683232ddc52e408f807606440ce8671011e3a8c1748efb203a0ab40038c9d05660f941018e9f16ee34641128ce70c9a3f3a101c39b11a505262c48ea2811f06446d886f7007606440ce820313363a94286808f04222cd45a383e502923a7a108c1910406112a047c50d0dee080c4cd8ea50ce20e5c16b81051bf201cc22580cf05ba2d1c4f48859193a3a7c390882f0a3208e43de8469011d080e33b8fce833b020c745419181ca107c01d81070322135c35e819d1b7236dc174901d055a319c159867502ad067653b8109033a01cc6bd419d8726306463341918ce218bc1c98db90d8606446da8af31b6636dc1f5901d18cd06460848d7b090219c431783931b6a2bcc1108c670a1e36ca072c0830bad00ee01d80e51cfd060e5bb838c81cb00ec79d408d9da21ae4767403f8a1a31aa01dc03b007e02346a3901d01ca04a40ce8db081cb009400a89751f9d023601f803b0306023422583bd032236c47b48ea5193a3a8474f86bb01ca1812046c03f1a8e00fc6d8803b007e060c046819d88963a8c4cd8b211d29023601d803f030619c42ea844b1d4a3a8c750808d019e2cd442c83df1f9e20bc2e5807308d219fc10141838c5e0e3c7b68589095a36c4046cc9d1d46248c0468ea081bb1aec4b2408d8a1a1d3201fc03b007e40742cb808d0252266c550810706460ef46e38dc501b9023604685d5004a00544ba85190c5e04a40c181091bfd060e61b85050306226408381091e560a4c0ec821504220b5c0ce41838212236a094c62f004a044201fc03b077a00fc094818303230ba430b8ae5046e2ddc54f8efb00020ab41588a85065a0e3424d835516de3b8c143865515521a920c1c589154216241f782b303061b0c1d94129807600fc0c8867d071e35146a681290c2e2ea46a7855f0d82181443c84c8832300ec01f8191020e36dc191c1311b5d06b62d38e9a8323199c3178aa11ee612b4547866b1d363a5c0c88e98807f00fc2ea867105d20ab4159858905562b940a08183820e05f663388391b6500fe01f81ad0baa18bc118860510b204240c1817d00e60684234900b1d520b8c65141a18ce22bfc21d835f089e06820d6c03f035a0aae08382218cd236e20d6c4ad0cee04240c1cdff1bf637f40c88c7282831b0c35e8eae825331442878d4882233e543ee888105be09da01dc03b0d29037e6a9810719fd017e35e86c1197100ee01d805f1d1502f62e781c0813f2ddc3268265065e0cd4155405f8076175a01fc61706fd00ee0168efb007e00ec04f8e7e807700fc0c18e7f0106285c3178e9f133622643e28ea3005a36c47e789f319ce017c64e830d0442037c750803b02520cf201fc03f1e76027e016862f07ee02f408883f70646020c2f78a59013e1b9a01fc1ad06fa041c6d58107005a020c0fc8109028227cc336802d0c5e019c4868a2314360f7c6d98cc5007e319a1bec1070cb906b61d981838b0a1b1c7ca862f005a060c16f81ad15ee0f020d6cf3f0c5e16241be8183095a0b5c365810712463a8c2e08ea1035a15642808b1519391b2e6d98db71b6a36bc335855913da3fa463346c78bae3a2a2c2c0830cee2a342c243a1874237ca31cc7910c72134208dc84f02351abe3358e2c8d4319a471b469d8cd23a1a34bc109199112061c984808d1f) (q (ReplayFast.packedGroup 6 0x50405f8263088204b455080dd092e0d4408486810cfe2aea05fcaa1025a02fa0a0c6531542011400f838f02822ba406ec12d0c2e181406e886d0316041c6d78263088214947c68d4e83173a4c2928e888283194c09682f5154202fa096c1411d4a1aec75040bf817e289c64e40bf869a2264795810718ce36d405f8db880a3157c02840dd9d4a3a2c74a8ea101ba351a095c8991e563a4c7478c99017f157c10d805190860b42022c083008a0bd40958051017e3a9474a8ea119ce19fc62140bf82560504550889901133cac14c821d15c20ad2028c2f5008a04ac55080891d4a3a7c75086bb1566014464e4089808a2a84028810905ea2a543168091003e2a8c09581410f720b5c2f08ee9031e062c0358089017e04b40b380670bd20ae205fcdb91dfe3ac2044cb890a7a0bb43cb8be280a321ec1fc8027003e18b45df8fb7162a12240448a531fd625fa022c37703f2007c5f684fb09ee0fdc1268bdf0b364114028837107020de415f8b8904ca0114258836308c62c4c5eb405197be166c17d80bf160a12c40fd805115c612940d486a485f7189c2cd83f70c2e011439d893a85f336b47478e8d1d1628a474841679b5e059c74d42f58d5a17b2171cf2708923342168c7b90f660b5c53f42938d5a0162143c6bd0a1509de029857084d719a4263425d86f20f5a11cc22d0cad08de029869281d3097407440b18b1202c20c5c5f1031508d602989a0842701a44c242038c5e09da0f6cb390671071e0208736837f014c4ea41bb8cd6410a0d4c0071ac906860298b488323008c29c4183802e1b620bec4b30bd500ee0ea803a809b013400341618c561c2a0a2c5f1079104c60838c6c80b30164691412d8b0e34b2095c33f061a0e44168816081ff0c742ff40bf96be147c0fd409f8cd234f202cc5ed02620bd402c8053072a027c31586af017e1cfc3378361035214041e88fff0c7102fe02c83d10d5e400c71b864b1c65027e35783d11c6a1ed4801850280b304c40038059013e0104711409f876201663508e29013e0e5402c862b0ce2184c62787f6813f016471b8e2d013e25c43a584450d7638c41f28a611c6602fc64140d58f6e046a05ac50d028a2cd204fc46f0a75016635080591c5a19c41ea4063872a0d84337862b0afe18ec31c841510e1016609580ff0f69001e01d8d2300c6014c02c803b016a027c71580b51c6a362c06a83af0d42001a06ace350a1a38b43579003117e0bec71940b580a62ce431e8e370d4238ac716846f016a3bec80e89c9190638cc3f586bb05c638c205ace2d00a638ac6c58b390d42035405a8e34813f18bc17483ef04d63bec04f812c82033b942868c5e800f19c45f9837f0baa03fc30288590c5e1434082882f1bbe377423489ed03420b5c0038b8a81ff0e9472a86bb1ca102d628683a5163d016601d8d2300b200ec0c1817d0306016401d80ff016a390a07fc183020200ec0298e391e36014c31e8e411672392c69a901306721dfc723877301fe334c607821081ff014c07f41838076362c01d810100c617ec59c863d061238dc71a842d1c590406080803b1a4505f66c980531b1d04060808059007638bc098c0531c55040601d8e290076162402c8e2f013e40741848e2d0ba2320a031c059007638ba02cc949007700ec031805905d20ac409883190201052635d8d5c82030fbc159901d05d209ac029817d020214040a4417d85d206420a4cd430c623142099cd4318a2278c6a440598076018c0998131167218f436f80531a82350c0a48d4509d62eec6288059197904c6098806319f905266a686bf1a9d04ce0318cfd00c600ec029813302622ce42e28d4f1a8635340678b3507be21b4770413380c600ec098863d1a8904c603188a6825b0ac471e89f502921c62074ced30d763b5a06ac0530616071c0748b3d0aee14a42fb8b5908c6035204bc05313421e4c3b4408f820a236a031c03b011e018c2c4901d013e2a8404b8daf18ce04b42e88daa825b16246dc83ef203a027c55082b31df627243f58db50d7605f204bc03b00c60ba4158826b07de025c18c812d0a02133c518830703060be2096c08f0076018c13583ef0566027c17482b1012e0c6409682130b122a8444b855509a221d408c8d2e825b407417481910739040626782f91461025e01d8063013e080a031c03b011e018c59c863d012e36e46db81bb026236ba04bc063007618f404780970202140428684cf09a63a6c26a855508de10ac4338f0309e23bd47424101812e018c01d863d1672023c080812d117e225c42888590aaa3c0c26884d51dea0c8a096c09700c600ec31e8b390c5e023c74e8e7d046a009444082e505be404c13b41018c5e0404249889682033a7474d8b3502021fac74b410187ce326c01285e311021cc474c409780c600ec31e8b391541018e01d8053050e040403180971b7236dc0dd88d91b5e158c096406382020a1c01d8db91b6e1afc0318501099e134c26a85670ae6088427884e71b560f3c69e882b1989018e0478101007618bc1438db71b721afc1bf82211612033c1ef8859078e0c0423481331b5618842758c67004a146411c8011046e018a099c4f10c2e007c7b283b508660682080c203011e040428681ec820300ec14386710c5e023c1ca81051bfe380446d86bf020237cc5a384eb1bf631cc57985190526) (ReplayFast.packedGroup 6 0x33944898e7c831713cc5f7402b9a9211141dc4027804e020c013818b05920ab416b85f90c323f7c18d89910fba00740ea801f1cfe24bc74f8e8b005620740ff81fd04de08540f781a91b6201464198ea2808b3f7c18d82c9055a1f740bf805104d100ae00f8e7f0c323a7c1f1801d10b221347ea83c3122632742348ce700da2fc41c08e20804f007c0c582c90bf2186415682d70c1600ac73f85c10bc23ba474f8e95088a217c0f48c9d08d2009c7db8fed08020ff44c9402b8b821814436884d1cfe3a7c74a8e8b0056244c0228ae919cd06ae74c850b19c906a67ef831b0fba2e24028838c831b0e440c6418b859226441df4189821237ec3948d7a830308540b3417f803a1d820b6c91103e505a6039838882cf0f8c315879102c20b5c7b787190a021c8447f8a8282c307f402d88170a02223418b414f998a244c6d940ff8cd63a5a06ec66b19c901461508c3e805700ac74a40459cfe1de46a3402b9cfe1d7464e401f808a011c0158b4b0c3e1fac00f84f10dca133c7b2805100b202fc2818e34817f1454288847b14ea283c1da4051808a011c0158b4b0c3e3d942ba85551a76181c27884cf0a021fac5a785b100a6007c1e886af0c9217845198f270f6e3bbc448846908820ed41ef8409078a39140bf8c868057011402386ad008201641c7801f00a200ac7f1880c80a31ab40288045008e38aa040c66b1d11014602880450d5a09242518081008e19bc5488041020e042426084971b2a36646cb83db18c5020633780410f2203fc3e3407580d211646884057987e12ac48d4051808a011c1494045808a276402284f1003e0e3c26884cf0b920374028805715d2119419b8be680af01440228b4b01ba2a8430b860709e2133c26885b1003e015c289901317ce05ac5a282b1055e0b5c37f82b309a215ac267855500a601d41e8808116b2088c20c84b50d3d02061da8189088212cc25384290f62035a03aca951a71015e02284f1003e134406e84cf0b9201443e4858d0b5204941628b4b1eb60ed41ef85f10c2e295c2a08aa10aaa1b94029805707a20b8c03a81ab1c9501d628083c502c22154389886b0e2a20b202bc04509e2007c26880dd099e172402887c90b1a16a409282b316963d6c1da83df0dca185c0188aa10a02181c2aa85b100a60e5c1c7805702b601d413b86bb1d2501d61e2885110aa216c446886b0f6e10a42158469017e112437d40578bc2020477783c51d11014606e80451696185c27884cf09a21724029801f00a201d45ac88c500ae10642f884b70b1a25dc56f4057808a13c426884cf01ba014402b80758b9213c400f83b51fe21b341f681830b19015e02880451696037427884cf0c2e181c26885c90b62007c2038531118a10242d48537023e0b1402b80ad04ca246c14a86a280a3037402284f1099e14045a5861709a21554372805303f2053c03a80591542014407480b7112e054e1e98e9280eb13c4267851500e901465138899152a01420a7c0dd008a13c426785011696185c26885c90aaa1b942d8801f029e15ac20483b50312110425384b100b22a84303805302a62a840ad842910d23ba40b3898720d9059e6a488971d19056e74e86bb1d31054e44c8f2b1e4e3a5c21b8ce4829f13c426784d10b92295c2c685f1029d037602280dd124216c40ad40dd808a206c49084f1099e13442e4801f19ee054c5c783bb08a603747bc83b481032b24040415b88aa0fd41d3415386f233dc0cf8305024901d62788053003e00bc2ef834100ea05a4268414f89e2007c2678f650a2a146c58c83cf076a15ac2d48075023e012c1a04141820a088206ec407089e0ed2047c08f0441020644c86e1010102fe10e906d1412190a044cb790a5102067978cf0808b1ab404080dd025a0bd4022808908963a7c33f87fb1131022602282f50102037409680891d5633bc10e8ae11e560aac44c40898cd2022448640519e562b84624404585ea01140288081017e0374096838f00da1154297814108963a9474f86811d4217843f2821d20663bbc559883105ae2e7464e85550fde1d541688db116aa1e1c14686790e363a8a0a0c05100da0e3c297845505ea011404080dd025a05040e781530c12053c2aa8107044236cc6dc818b1b69054e22a8bdd0b9505060fc8a35005d02fe06e812d1d263a2c7468669121a08747958ae119c6054c036845520660b5c0d4855505f20d1c21e8b890d3224d2040d04700a302fc55080dd025a19243db8899111e22b479583970102011417a80511d163a7c74a8bf90d023a8446a821d02da0b5c5708ab304a2351c7a68b1f055a12fc1924051817e2a8406e812d0c921edc44c8f2b008a0bd41c780510062050410e8ae103023a7474c8ce511aa2ba416b815b0aaa15846fb806b031e059c0bb862b085d060617a80bf1542037409688991e560e3c02280510062050410e8ae10bc23bbc0c0855f0352041c7a68cfd15d2125c34b41a99d1e062e3d9830f150240ca0c0c38f1d2633bc5748d4f08de141c6dc41419d1a3a5c755855f1e5e3d34095c6fb1a91014655080dd00a204ac5598c9a825703740a088991e562a54570839701020e3c2af812b020e3d340c5886f1b6a2e8c287818083172acc628414195663292028ca9511323cac74b8eab00a23a9a06ec4fd061a0b3445c833e817f011417a801f0ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x24f44b88d4a8057181442681a90f6a00aa095cfdf05920ab41a785f90c32009c0fc812b027205fa095c05700a6007c0958e7b0256009c02b85f91fbe0b24156834f03f2007430c836503560c7c6278aa1071a0d6416b808d00a60e5400f85951fa605ac0b1802f09a6140409f81619d0e1aec741413f8c9217843db8eef03fe04fc1e3412b804e015c2fc8fdf05920ab41a781f9003a18641b281ab063e313c55082d7011a014c2ca816b09a213540fd820f02c204ac65686bb196105860b086bb1d95083e37a8e8883f7134426a84d30a022574056902683570dec19788f6831719c40d5408d8c3a02340c541e98f6a3502046c08d01e2284c27982d50de506ae1ca8f708333160409b418b803a0b5423f818a80ff01fc5c041898bce172439a405780ae009c00e80330259015e02b801f1cfe015c0a7c01f1e75015e02b8083029d05fe04c831e829f053c00e803302fe2ae40c480519d163a846d880511d3d062600e814f02fe2ae416480270a422e2416b82e7089617843028ee9109a3a2c74f81fd12260854673891103dd05fe0a7817e83030b2400e82af0a422e24173820e82ff00741648c9d14e63a7c4e8812a82c307544be85f8829f015c0418057029e175c00e8bd100e2009c155801d0592110c3048605020e103c633414f80ae053c01382aa829f058455c85d70bc23bbc0a781071b6e3d646d9414f803a181442682c90a422e2416b82e70f7208540f78911020e053a0b0c5d7003a07e4017897514e6062209cc01d06f60de4169826111ed04363348ca481ab19a475740ad87ca327a02bc01d0066009c00e801f03f2015c2fc861905920ab4157834f01320c7c1bd837904c2066434d81ef09ba152c12784ff00aa16ac056409985920ab4157834f003a063c809867b17222fc42ca408d803a0b4c13081f680af009c00f85f9154218643038057011a339c74a8e9f088e346c3028e8b109a0f744d38fd6811b2a840d58445011a33ac2ad8cee811b019c1438eae80af39f473f8ce1021a3a1a022c55f16c9009e0fc85f90c12011406a80270bf21874022867700ae3f3a03fca6f0b29015e35e808c808b0114029807f16721e746fa40458bf2187400e801f008a0b243ee8fdf0636015c04c8c9d17e20b3c5c8823f075204742d7833b09fe151c0324099804e17e41648fdf06361f7430e801d0d7a32845f88b890461015e00e80270bf2186402b82c9055a0b5c4c881d502563a7c35e8109128d011602b85f9004e007416482ad05ae026409585f9003a0b243ee8fdf0636009c1568365071a264430e81f9008a327435e810918f9011611d81ef12520112095c85f1faa207204cc6190c3a3a7c35e8ea680af01fc2fc86190c3a009c00e801f0256014c75b86b905921f747ef8b390dd23ae45c481fb071a2e045c7805680ff17e4013801f03f201fc5a78161030205fc0f482c90fba2ce437482ad05ae026416483bd0c32187430586090c0e180c00e821f02722ba45f883810cc20b3c5c8825d0502047419d80650d6e104425486a2827304e4651421f9fbe0b241f1801d1712257c1c68bf112220d640f7844512e20a5c7a889ad18a107a603f85f90c32187401381d5167207a410f86b9128e04146e5421f932a04146e641e98bf205fc3ee86e9059207a4156418180fe2ce41d541618bf2187400f8e830bf2009c35c817f03020b2437482ad05ae05820fdc2c9055a17e437487dd03d300745c48bfc82c31f74164801d003e3a145c48bf1192e0f9c10f8160830317e430c801f1d0105fe2fc861900fe1f74374801d05920ab41b2838d16722e045c78fdf03f205fc02bc2ad06ca3ddc11d805703dd059e00f8e7c80ff01fc2fc861d03aa0b244c8892f011b04246fe407f825617e430c860b004e07e435e86b900fe023476c82c91fbe11144b882ad063635b416b82d9196e2ba40bf408d804e1af4095808d0bf218640b3801d05922e2457e8911030207ba0b3c2c913223112046c5f9025601fc22280270c3a186435e8e9f003a226c28082c90fba26445c082850f5901fe01386b90d7a04ac2fc86190c3a0074046807f05921f747ef8b8915fa08541c681ef04be015e4948056825717e430e8027003e04ac35e8e828257007c73f407f9d9a059c768402783f2009c03f867301ab15fc4ed88d7103e03c45a785f9059230f44a987bf055a2e444b940979a7a32fa03fc027003a007c2fc82c91fbe1f7418d81e9012e13a4335805301020ab416b861903aa01fc74b80991ee62fc42c781fa8133035442f409783d2009c16482ad05ae3f7c18d85f90c321f74029801d003e17847748221013204ac42f8e7b0066014c64c844517e23c9c2c78555012d04ae02987751d69026601381e90bf21784774822100ee0b2415682d71fbe0c6c30c8b39072a00740ea801f03fe07f43da826f042a07bc4888b9112be047404c812b10be088c01589ad0fe9088e2068d4082570e5448a84eb025508860298e8905920ab416b8fdf063617e430c801d0066007c0fe821503de24442c78e991d2e39f40fdcdaf10663a6a0f4c0271fbe0c6c16482ad0bf21864304860716721f7400e8b4f00a6007c5c0819f06ca2e3c26e838d09aa07a404084e901fe0f8c4ae88950a221d9423486b50d3d07a62f08ee9003a0b2415682d703fe07f4137821503de07e402241a99d2e) (ReplayFast.packedGroup 6 0x111c44380fe82832a8401381408557041c6b7414386f200440a14041804e0102086c10d004e04f40208141808e1aba073c90301ce23ea09ecaa10cce0aac0a0813d11b50aae155844a852f19a403e412988820da2086c297025218bc27a8007021a209428c902c821b04340948297057a0b4c0588c9c85a70ffc15ec667052e0b4c0038025051e0af2169c12909ea0a5a168c4f5000d0b3e6518c9f1932328464e8331192d04a614b8aa102523dca15ecf47048d0ae60828d9e852f0a5c14c8667054f109409e8de4853305a472e42978cd6396a149c79316f50a366f2828b82123972072c61f01c9066e0268e228287050c5c0405b83363e34745405180a2016a0e2c10718c906b636086bd1ce901ce24180730af62bfa0b4c1071b3503960d3898e80a3007c0288e7f1e76014631180e51d3e0144315805b02d2011c4cd40518c5a014402d80e502d23a2c10e860707c622cc023844a82d3016c0138e2f01cb039402d80270c5638d40e280e500b6014431586230c0e06b4754860d0c0e0f8c02390411f020b3416b8fd9069e2354199831f02d220720d6c047035a1e541f1821d133622ca0e2c0e50c5a18ac74840e580b618b431181c5051601f47468277008e0394520428b804e38aa0e2c05b004e0144282828b051a0f8c7ac902710a21354795888d038a19ac1e841c59e6a087415986450e420712145c6230a0a1b045a3829880fb009c71580471d25016e03e81070c5e366a028c05100b601f204fc01d013d01f63178e5c80b7014402d807d0c5e041c6ce41b1821237c203ec62f137a188c317807d1185027e164828a80fb18ac31783311cc5016e31780510c5a2b62028c62d00a239ec0288e8300a2016c3118e8080b7183c311862b0c5a014402d802700fa016471f83db190a00440118fe3162d01f6028821d0c56188c316807c80b7009c7598e3b1d763afc75e86791b7501460288ea100a218b402d81071b85016e013862b0c46016c719809f07c6011c10e8edf0362374204fc0271c9e011c76e405b80b6041c6e5405b804e3ab4246805b043a0f4202dcf5910a23cac28283e3004e016c1e882d71515014604f805109ae0a4c10e89f1043a18b4315862305f10a4e26b80270c5a18ac02c82931c9222a46438a8916b62c32149c0270c560f8c1ec40518c4618b43158050813f0a3404f84d909b6188c0138e4d008e3b6c3168ec70c563b6435c8c311866372433481d10ee60b6c286889d166a21643dc904d078e22841cc83e90432085c3c485c30d120964420409f851a188c0138e4d008e3b6c3168ec70c563b6435c860d013e33cc37e8ecd00da372433481d10a1a201442c855c813f188c0138e4d008e3b6c3158ed90d72027a022c66d00890a3631182988517181c22142878afe014c3f04285872a029213bc6c30e0109be35d8e3284c30f7c4f3422b889a08ac042425f8e062f9a108c77304210946036818f0b0215a2127c44104490936017847c81e3063c00b901316ce03c415f8f83055903c600b8595071a0acc5568b2881273e04078809312aa00443834249909a2164039858109a6134428084d5087108960c78017069202a407b813e81e34104166807b09e603c42da8124818f01b4063414988aa01b41e6414588161dba09fc265044a1cb2081c0270f8d03ce01183cf01e63e6207ec5c7027e040a065cb89072a30e403885810292404c0c784d311e621d41c681770a2a03b406580cd08a2193a063c671079502fe1ca866f06c218ac55a879101fa18e40c485490b06132c28a80bf0a22000c000847b09560514063835c847f186c2778640847b1df43928b4c833719b40cd40d380d603ac011848f01a5029e03480a68443339c2238e94843f0af41b282ac82db00640b641f38c3208f40f982a1076d083e2bc8ea083f70b2c1578f4b0c3a3f640d287830bde2022047c61f0885023630f808d0046023a0bcc17902ee2cdc44441e988f606a209fc6c5027d042e0858a930ff106260c4887482a31aec0a841b98cda158c78b41ab99de1aec67541a984f20a9c06b407d9cf63a146d58e8300fa3a020bfc671174d052617380ac827f1ae42e3412b86360ac41ad866f0bfd046e6bb83831ae102b618c82b0813b004c1218f7f024d023e121812714ce102c1318ad7013a3002046c0130486049c20589570516018202bc7cf037218ea02ac003103d01267fb8d6680570f8c05640278256015c7ef82c9055a0d3c2fc86190c12181c0138395003a007c0fc802b15d2026429b831f06f61a6c1308ee703de012402a8f0f0f1e11747ce8fa48057015c029801f005639ec00f802700ae00ac0468161003e009c02b85f900561a740958fdf05920ab41a782d7003a1ee410a81ef065e0c7c3e48c4f03d239f2015c057004e0234029802b0236023a09cc1491ac1046e74986bb1d1d023e01580571fbe0b24156834f05ae014c013801d011e0c7c19781ef042a250c3dc408f8056015c16482ad003a0d940958fdf069e17e4304860700a6009c627831515423a241c68445047629b40f7846916a500ae02b8fdf05920ab41a782d70bf21864013808d003a0754015831f065e07bc10a81fd103a1edc426808f0f7204e435d811b1d5504e66758913127900ae02b812b0bf21864013808d003e07543e48c4f154200ac0ad81390d763aac4b88d4e8273)) (q (ReplayFast.packedGroup 6 0x34146838d0b066233fc1648a1480af015c17281be80af06fc0228097000e0ba46828c4b1a1614143608057059200ec17482d7000e2f2c4bd8cbb009233fc50a88eb045e3f641b340578076187c30c811a808b001c02285bd05ca056402b8bcb02ba244449c4057800e00b422f4045800e0b2401d8007008a25ac10a81e107be00b4388813d01ca352c7e180570106358c0838d6c8107001c09e8fc301ca352c01680450e2207841ef896b042a015c0838d6880af00ec6858d631a0d01160a08253000e04f40728d4b00ae2f2c0a882e51222037c09d84d7020e32ec02280831a0504ee6a5813b006905460a08007005a1fcc0f182068283001c00e81f681cb3f0c016863517960b2c0a0815101ca2ed40d386ed14b216b42ee41518ea224c41484057827a015a0a0c2cb045e3dac31f873d205504f6319802d000e2f2c17283f2812f025c6b080070592264409e4097807635643618007028205446a8815902fe352c26b818702e6025a0bfc00714be117a0b9c22f0c3200640fa41598592001a0a8c0070042187c1648443000d050601d86c3000e004c085822d203a00cc6ad8d5f1a961f943b98723114a1b5420b84d7056628546a841398076181209ac03b1ff104ce0f0843f12d504be01d85e0823709645e94117831e22e433d854b09fe17942b78d2e81ff2aac60e8b5d13221e0a01bc6250c2a410416689b50ca1001600281331a95001608b87eb0076045c002811b1a6203fc6a786bb113222b40e880371a2617d4097802700b235040f590290492075c0dd8d44825f014c6a14037822e1fac08b8005006e046e00380b7845e050201bc03b022e18dc69881fd004e0abc1568059061e0b5c01b86bb0ee607ac44c889d0bc21ee44568f631dd2085c0eb875703fe00d4342834b093a22d40ac403781fe0a22002c03b023603fc09980b71a96045c002810b1a62009c0298d431a9a353c311812f006a22f401b80b519f904be220844504c6350201bc617006d046e08b8d450236411c6a0411b825e046c0998d4b022e00140858d31004e32f445e8658821b00ec086412f9a8a001408b812f021634c401380ff026602dc1ca817f006f00dc6a0411b81fe353a085c28f000d0016002811b1a61001608b8053000e2f2c0998629045e001430c83b702160c9c5ac84b508262cac587896905860b7208dc03b01fe009c02c8133016e289c6284117823634c400f81168237045c00381330042187c22182c3023605045c687990451046e01d8007022e008430f844314aa135415981331a9603fc0a8811a822f04d469880070a4200ec09c81351a6204cc6a582d705d205cc6aa8cff022e355a0b9cd4900760e5409a8d3100a604cc07f82e9016e1784777813909d6080c0038013100200941728a830a02134c7ef8173058d04e601d81351a6204cc6a580ff00a635846ad8139037e0b5c1748d5f113227b44478501032627fa0dfc521000d04d602982731a8504ce07f8053052634c401380591a8604d413985e309de2cf430d8501026504d607f82931a62014c6a1802700b206fc01d80ff052634c401380591a9e178c11f8c51026a3532149c007140e1874165892d055e3f340d286f0837f350424f81bf18a109ce01380591a8226ec6a4425987ca0f9c6aa425596ba281c17481fa848f0b2405840d9845e0362115cf3706aa08a424d42039896317462987ed18b107f615980ff1a9e07ae01d80531a62009c02c86bb0ee607440a888990c922274513885909aa223c3db8f6309a2133c36b85550a0214d43d98755061e0d0c15882d703d635441e281fd03fe23541e3849507e2085c139885c83d700ec0a884d5099e13442aa87b30ee61aec44e8f630eaa0d0c44c888f0dae14d43d185011e56074442c8053004e016426d81dd03b6096412a8219007a350c1b683c50f3e0f1a0c9c03b061e0abc15882b305ae105c3a38704830f00ec6298d510df2356a0a0cbcb1df60ba41f7849b14be0ac479b832b171904f67cb8bcb1f2a04f207fc0ff000e07ac59c86e917963e5c09ec20300fd043612d822a81ff035469840dd8076064a06ac027008e0162058c22d14c9020601384c080af0aac686405580fa396201dc0810106015c01d82971cb100ee01d808100aa02c4823869c8163015402b803b0c4602043338041151e395a02ac10d07ca015c01d862301020e4c3338af30162015406a80270d42086c24f844b179a21f2058c10d07ca015c04084e5021a010423a828c80af00ec040866709ea015a04fc7d100af0014003403b810200ec02b80830082396433b8df5021202c40ce40578102020c4a1403b807604f202ac6691cc900ee040810d0076014430380410fa215fc02a84d300ae140404f8059000e397c3958e568077020401d80dd0fa2015402c803300c60a1a06ec03b010219dc020810d0062066c7cb82991f2a01fe5e5845f003a14841648bad00fd00ee04080410076366c14980dd020e397206ec0630afe08d201dc1d5054a00ea040caa101fe19ac040804d16721ac2040caa10cce03fc040867d0052283406e862f131a0bf451589c481ff19ac0a08e5a81bb09ec7b58f46810302cc0038081154216245e58f971f2a03744888186810319ac55080b3010237dc4e08006810318bc05980071542199c7ca8005048e00240168f6d0102187c274864708de) (q (ReplayFast.packedGroup 6 0xdcc0fa80fb022610740c7806b002e00242f785f70bce153c02581c1165216ec150845d13e63ec406686070c121a8a025c5e70bde3fbc5f1400981f6044c0c78017040a0afc07d8113083a012c035818f02ee0394035818f02ee23cc00b85df1a5e00240d7898a81cb005c4f9845b08b2307c1e78fb111d217642ed882c809710740fa80fb02260b34078812100d6005c104857d0b9e2a94154823f13e6092443d803100962b5c6988fb10be6039472e424981f6044c0c780170bbd09165568fa8847f107407d81f5041217a445542098b4a0f3c2c3845904123fd20fac0fb02260b1415f82b30132063c035801709a22d9c2aa838d17ce080c01881f481f70b1415f806b031e088c5b3838d0406110400b818309da13c459c84d5024203c41668e610566107404c845d01f612bc7d48253053a01941158e271c4a1aec12f422ba01239bc09ec7730279089649f820304c9088e0788121053103c620e818f00d6007c078901316ce07f415f82cd071a080c11181830b5613fc2fb845c8447107407881fd0226007c809806b031e2d9c15f838d040608247fa82250bca17bc2d28222844b01ac0c7801f16ce11742f485f70b0e088e0bb8213802e08140e042098226063c00b82a911e62a942d285cf08ba28942fb82058062177a101c18f00d6005c10141fd80d6063c5b39013002e0ab433d82ff071a07f4101c0a9053e0d220fec06b031e007c0fb8177132222e42d1898b0b0d07de156867b05fe22e42a582af013201ac7bb8009006206bc112898b144903c600f809900ee0e540298b390b3a03c473d8e2902c206440f2822281e3026403580f1030622e426784d105660c442aa8031044a07d600680590882094c3d782f681e3026407841798196048404c81791cb5048604c8121000d032e273818f00d6014c2c0825109a6032c20d417989e6135459c806b00a6056c7448e2d093e03cc1278c9a81e313cc26a8b3900d6014c1ca80f100b238ac71b8e33014a1aec3ae8c8281e311141ca818f00d63bd4427881501e2050c69a855502f103c603580a501e1055e27884d500d6014c72c8e5702ae34c41288e5b1dea3c143bc41f389ae1af40794043886a1dcc46088a1012100360358b13008600320abc017050a063c5f384d50132014c72c8c8b1c46055c80080f083d70f8c0a3414d8b06053201dc03b06dd012601d8048839700ec0e541e780760f7205ac03b0169079601d87b483c700ec17941e18076349a0b7c03b02dd075e01d9032839b00ec78b41bb807634f20dac03b209d069e01d8bba832b00ec4cb419380762d0a0c8c03b144d061e01d902882ff00ec7c6417b807627b20bac03b0e5105ce01d87da82c700ec575415d80762082067c03b019d056601d89a482a300ec772414780762f4a0a1c03b1e0d050601d88f4827b00ec189413b80762d1a085c03b157503ce01d880481d700ec32440e780762262069c03b113902f601d880a817700ec34340a780761a0a04bc03b0d09024601d868880c300ec3ac405b807611c200ace5d002a016c5e8805880b7099c49086c50efa00ec35c8649102a016c48081dc80b71bdc36282b319aa1fac278881b0286096c39c86ce80630024574400d801e0024006400b82f602f40ba4009801600c40048f1080630e4c307803101220e542c84031872a015c0188395053100c6018805901aa016c0538395071e3cfc1ca83910d8e0ab404b82d7072a11bc05d80611d3e1b6c53e4061872a11bc15782ad069e2d740048061133614ea030c00f05c20e3407b824500c20f7c45c84d5112902ee04b81071f1636e204bc39507261b2202dc03b0062035402c80970c220e541c783930c1e0acc02d8469014e02ec74a8e7d1d3a09dc4868e97111e1aa435186b3086a3a64160835b015902ee1c8846f1d260e541c88e8b0abe1b0c1c788271cf5029e06a8395071e0e4c6a28d471a821b746a7405b807600c406a839507220e4c02d8e951d123a7436181cd1b5d016e01d803101aa0e5402d844114da0b34096405b86920acc01880590016093c01d80d504a6034c05d83950722029c2378e9303ba20f402d40a784a6035405380d2817700ec06a83951a8e02ec6a740d380760e541c98e951d3a02ee35381dc814f00ec12987af084d00c604b839500120e3c1c8800b0726003c01880b301d63c8406885d9014e034c18e81630f4e084c59484a7053a0a84104806108ba148c5f580bb059a29c431b88fd01ce1a0426284c31209034e04b8f21031e0e3c0058393001e05ec10985a50e19029e0048097001603ac06881b5001e034c1578b07071a065419a80a681a7002404b800b01d60344007831502c60994053409782160e041bc8265012e0e5402b83810502034c0758b070016003c0558fa90b66058c079814703220c0c5c3410b812e0e5402b800f02160a041c68315032a28bc053410b81ee0a5458940e59cb2398c8088e64812f0d5c05640578c16183c412804c808b001c022809700ae03940ac83ef027604f430e86190216352a09ec159000e04f400081f5040a0ab209ec00701ca117a09dc10700ad046e314861903e60edc14d81e6816f0b0c16580b7171a08ac158410b98ae35a46b6810180760402072c00701bf0b24041cbcb01620ab449c902d05ca244202bc045012e001c02b8013021608b40f28add1a96) (ReplayFast.packedGroup 6 0x3ac4296841b0ee609ac3a78141021e1b544b0825701c1029e04e8f9300ee113426a83a3109221ac0bf8005128a0c5418c839701c616dc234841d08c213b45c483cf071a1ad407a84bb07be11e204ec091089a13541d1884d167218040e88e9c81231134020809109aa0e8c426859d1bfa027474c8c4f200e3abc067818b1d590276226809109aa0e8c424886b0b3a01046fe8115072a05fc6a5806f09a614040528d3f194102462268091073e211c7778c21099d024622683e507c602743b8859d1d4e3284053809104a6096c0938e32813b0f8c020809d1162228443680a709a215540b1809f149a02ec06940a7916221b40208142813b010404e886d014e050e6fe84d1022b15542c081631d31029e1f183df089a010402984d1099e15542e48163014e027a05dc0bb1bfe37dc35f857f1c0102ee5ec8581035d027640983e307ca0f7c22680770b3a3a9c650809d1c66096c0ec8abd0176085415984cf0d56198c13682ac814f18540ac8542813f3a5c2c08dfa80830104212809f014e166405b868d02861ae4082859d1b69027e053809f022a050e08281a71b5d045605b80a70d1a1ae404f81051b5e36d440c80050a3a1a2a053c0a706d501060538027022a050c71b80411c59050e053804706d504560138499020a1f5c08a8155123e362a08ac4990fae009c082881902c6073443383e507c622b40868d8a814f052c25e8741022a107425c84470ac6219c456803d028606e47e884d50a660f8426884cf0a021724005858d08da164c26f8fa1107e1e943d080a6822b04540dd8027084906ee22681bb0ea6096c01a81051b6906ee03b8092822b04142ce8daf016e1d0408a8139109a06ec48984d51b66090416840e581ca325209ec13d070d070e1b88379063e2c1a0e0c26f1c6d06be74e86bf1d35068659b87a7046902de77d82e907de02dc025418f8bd222120c1c34501b505e672d87d11cc905de7b180d282e3014c7448ce50092326a0abc0531cb63a242508e2c827b014c6b581a082532cdc0de412580a63962090c803025d042e0738f2b04b611340dd81dd0da6042a08dc2e5040d026604c80531f11045e04c8f8881f706241e784e7171e1454522855281ef111c0f940f184b604f2005c00b078d03b666e80091bd903960188cde80d701ac3e140e389ce1342066c22f0235026604c8f76819717bc12e409f8ce6027a03ac01b00e9031601381c6808b00140224057872a015a060d0411f0214ac02683950096024c61c8006807b00f40298be4816b1afc05a40ad8d7a078a04ec2430c32188c32f86b3013902a60198e6080e701cc72b40999ef21514148407b906a039a039c6e51cc101ae0e484f300f60b340e18124809700a400340439a6213c47b284cf0a021f32006c15110b2057a005cf0b1ea5002604c81210012002c0298b390086396c2ce801f02b638b473e8e8902f2127c0c188b901d6326c1598815155a0032021c00b0b02032c268400b8016404c025400b8012048404c818f00d6002c72d901316ce38b473e8e95008e07f474e82b3057e0b341c68e99040610d426b81288017002c03980ec80170e4c0358017001622e433d80ad022e152c2f285f108ae2f44062895a801719dc096809908fa063c03580170566002c06680c11f5202a4129844101d604e440a884d03ba26ac1d18e288017026402c800b11e62a942e78a250561002e16282bf056619dc005812d0086063c00b830f06320e34101844101c606440758ca1102a03dc12240e381ca038c3d98e8681cb1ecc75240e389ae03ca005c677008604840c7806b00162a940bb830f0af6039407681171cc20acc72e8e651cae038c616843481db11f40c7806b002e0b3445c80f109f2114405440e580d6063c0bb856f0cee005c5e880cd0cf6165405682ff1f010336552831900d6063c0bb8c29002e0afc1c68203165203b45cf890901ad02b645c8b330cf5002e23e818f00d6005c00588b90cf6152c056811709fe030422b80a8815b11f40c78017208203c40b880cd1f51002e23e82bf058a0b34005818301f62c4c1a480c108ae13fc2f38a2501ca02b41c640e588fa03ec58980c10016060c166834908ae039427f40fb8016060c26a8121059a398416282b30cee002404c825304ca080c220822b07a1002e09082cd01320b1415f847d0726063c0358017183e03ec13280cd06e6080c14e82a10f4e10c40058bd10aa2198c31082b10c2618ac17540fb831e01ac00b8b13001a03042488f7701cb0dcc4a84043831e01ac2aa88f302ee0c5418c804b00862c4c1a480e508fa115c06080f1057e0b341c680f701f6060c23b8f7681f71554479806b031e05dc27f85e7111103c645c867b055a152c39940e580862c4c1a484b30aaa23cc18a804b063201ac0c7817708ba17942f785ab0425010e2aa88f3062a012c035818f02ee2c44004809904a60994101844101ca07dc74e8e7d1d2a0acc16680431d3103962aa88f3062a0264132820301ca22e433d854b00e61142072c5550132094c58882b3059a04b409b80bd00b1033609b88f3062a026413282030882094c025806b031e05dc5888121019a0acc1668e611cba39940218e56819b0ab40398a24809700240908099031e01ac00f8e5b08aa0892004c009117203c40908157044500260c7806b057e0b145b3838d0406)))) (q (q (ReplayFast.packedGroup 6 0xeec5c78007001e01945c7806d0ce2004c27384cf023e140404d8385078d001e000800700a60932021c017074101060b3800a807300140058013000203540f2802f8b3a14b200bc01b04b6005c12980050016004c00080d50b3a00bc0f280150a5a06ac0248f93032e0f3c07c88f0805f18040048ce4802b001400580130002035400a4017800a002c009801b000203540ea800700a618042ce802f00b627cc04e801583ca20640b0400580020012009c0010016035400d81d5000e014c02a80131cf636b40828df50c02002480981ed181e338c5cb82111d1d004e00f800b80261fac0058007002a000469881e51cb619c41534015802e001c72b801500360754003800100a61b9473086bb1cca018c0a68e5b0982010c15c401580a6001c72c8007002e006c0ea8001097a397c7318e5700e61b9435c80e7111a032464580431cb605241438014802f001c0298e59006a001c0008d31003600e440c8e5b0c0201040038cdd002e031c4ed806a807300d400380dd099a03b200dc00100b2009c3568013800e006c0048b02800300e40098027000233440298e2b006a007c7144039802600e403481910002013c1ca801f0742012c190809e80d3167401c8013008e00040d58035003e058202dc04703560644624404f8026007c0cc859d0026011c000804b19c23a0c74382f11cf9012e2ce80130072011c000803519ca06ac3ba40398002024c029800119c600e473d844d0026009c607807d008e099c747877301e205cc15984d5047a0ab4267826d0d9d00e600f80138026000400380390dca398471189010096001c0098e230002335448080390dca39840278c431cc9013e000800719aa112401c86e51cc2013c731849317d1013e05f80388097396c0bc8201148d00e6000801b800e014c0488e5880270b24003801b00262f442ce8e611cb60e2c000805314ce023c025821f088604ac7cb866f0c0e0e3411d803903de2d645a9847b0821012e0038e650d763e6c72b8007034e222c663401b93b20004003801b1cb604dc3388a47090e1f442b985670b02119c25884b3030200041a981c304fe09e461a838d0d3e0b0c54286070c460abc534892903e1006e00380011cae001c7cd800b006a311c4928d35108e14047778a7314f233a2005c0070249000600d800700620004005859d1cc2001c0298e631cb2322c6cd81010fd6397a00dc01f0017012c2ce8001000e002c2f48b37091e006c26884d30ba606a4027813f0a2e1da42fc404f8012005c1ca8c39000201a400380af01560464061896d16d219bc0e1401b891e2cdc0048017000201a400385c90b9a15d426781a90386145c4b6813f1581002e1ca803108ca002400b801b0b3a00040038053046a15542c6812b0fba06f44668227009e133c28085291f92032c091838d059206a426084690346001c72d800b0249013e0008235000e006c2ce803108ca00242c6812b119a089c0de8017009601a4273851101de07a4055813f004e2c0a025c01b0002001c02985fd08ba17a40c7847b01de12c411a8009099e0d4c2aa858d09aa09fc33788cd044e1a7c30385f9098210940238e2913320f4200dc0010062001c09b8a47090e20ac51a85730b020eec00b84e701962f9c4b6817d06a609fc13c903c8003031c00089d9003600042ce80190c5600c4029800908ca06042c78a73059204a43c88f97065203ec0f4838c803700042ce8031001204ac0c04001800218ac372801b0fd6062200dc0490062006c11b40498a2a138c267401b803601a423d80ef00ea1164055813f04f20a8406b83530c9e1a940b280a0800300240248001098201dc0598395009604146c5871f10de127c6d5404b800e1092024c3951871001e31780b7018a0b7c024800704960004012820b0b42014c7ef82c90bf20474091860902d6139c04484d2800f012459c80c505be0b9405b8395000e012c506827d07f6013c177805b0d4a404c620405b8092001c037858b016e031416f8049000e012c506827d072a0fec0278b37046a0684157806f0c0211a42aa82b3042a167459c805306823cf4267850100b6054c03d8f431c81016e03f83c710a22154795886b03b63d4c074805b191101fe07e8120809f01bc38e80d108f6013c1518095167d012606282e5016e04a403f82d1000e012c506827d019e04f406b82a3017601244638fbb0d4a1bfc561879a819f01fc003827d141a012c06282e50c5e04a416f80b7072a3db40888c39169e1f742d081830466067c0018b9b023d01fe06282df05ca0b24157808300fe00740db40c5931a06fa05dc5f10bd2163411a40a7931a001c3178229075a0e3204fc035189102760ab8e7c8123395c01a8cd48093035c06d8069167d01064dd8b02806b027401a85830b021554048844d00820124013809f034e042c716409f8d8a056c34781c08093396c2118e648083027401a85830b020244362844d008201dc05b852d0282069c085809f02e20a3c716403581221b14226804100ee00d46f280b70d2205046fd8049021631cc55c8dd4806b009c0628c23006a380204ec091089a010404e84d109aa0e8c42681511bfe02dc6f280c503a2380204ec4d101221b142268077072e014c26a83a31092212c426886b114222940a8809d083a16dc0bf846108d6134c59c800501c601bc4a281a5014e) (ReplayFast.packedGroup 6 0x400780071c5e009c72e8e7f0c3e06cc058854d045a00941c780210146022c4cf811300b90046000800f000e38bc013801b1cb9003e00b8f3a80130004026822f0c3200844ab8a1503a62f2c05b8a97003203341344007802200040ea804d001e00040ea804d0082011c0048ce71cfe001c750812d0215001e00081d5009a010400480071f020b5c33f904a800f000400381d5009a0104023821d1d3e004c0968029006e008a009c00103aa0134020821d1d3e00240038ce7001e004c73f803702163a82014c001000e07540268041042a087410d8e9f028a3272011c00100123a5473f800703aa013402080470cfe0a0c0968012800f00040ea804d008200a40048ce7008e266c75182db03ae3a7c0188d47005e39fc0c98c9d004600ac003402f800200bc0188d4703aa01340208047133600a475182db039e064c64e403180020754026800f0002002401781d5009a0104023899b00523a8c16d8ce71cfe03ac09787d70f6e3bbc0ce81ff105e02e4042402f80020754026800f000207540268041008e266c009402b8002039c781862703ce3a5413084e0805300046d84009802200040048fce802300040ea804d0082011c08380110d8636e2008c02b005e004400081d5009a01040838028805f00040ea804d029e0102015c107021200246bd40298322319a008c0eb102a039c008802903ba0acc0838cc5089a021a014c10704e9007e4038e608033006430c822f12ae2f2c01d816c80070b2c157803300063d2c39e8a970c3a02dc11c8a0716e23f64197876303f619cc4a6401ba05a091a00ac0010d8d001e0008007003601340b480148037007c00a8007003600a40e289ef035a398409c884d005600bc24b81b0805f21fc742402b93de39844e881948053010c003801b1cb6005464780310092125c4e1401b83aa007c00a801b00722a245e58caf005218dc0198cad0e721c8c0008caf0a4e31a42848109120e3f8c63b401b8052007c00a88530056042463f801b00de31bc02f82bb02ea32a2015c015021200545e5801f10a600a401f8045145a0074015802e808b07ac63a403f80520e3c0108a971fc631f447c8194803f007c01c801f007e00c400a8007008a125c04688e0808b010c0038e5b007e007c01880150092012c07280451cd9012e4f78e61015a2ae4734404999b2399c022c9ef01ee398201fc01f0086005401f849702121f7a01fc001000e01347318001002a1b040268007003e00c4021803f199e00040268e2502de396a01fc0150086001c72d801f006202cc36087a901a61f5c72b8cd51142043200fc015000e007c000804d0389007e00a8007038a0054098822f141900560008007002a324c655804d003e0364659401f8002013465b8a0d131a08e416b8cb5007e05ea00ac00100723972003c0010086009c0038c9d1c5e011c4cd80151cfe125c002401580023a541cb8014800f010c02286c1004e001c00f80491d1238b4282804702763a7474b800500222d5c5ad80b51b5d01261cb86c10029007e0138c991906326c023848d1949001e003801f192d001e0fc8109000e125c79d4045804e010c651804500de1f1a022c8b7004e3a1471a8e9b002a011c5004043800201c41c98043014a3272021cc1307fd0106000829880770b9401d403d8002088201dc001009a083413d80a68073000406f804c806b0004016804d003a2f2c06082c9022d00be00e87c080570b2408d40178d5a000400f8016802b00ac00980050012286400a816f19dd005600a8027000a0024009855f005e034c075886b102a058c668803b19d100be00a81f9000a004c015855f005e410418c8f810c2a0c3c0bb80610ee201e2017c2cd01fd00ae009800500123cec2cf80f7056900560098f3b00260054002401b800201347a582cb1346095200ac001002a005e0268168802b0b244c88445003a00cc03381f31d5d004e00080051cfe3a540048ce7088e004c72e804d0592020c0c28c9d03963a7a009c0011cfe3a5400280271c5e011c7528001004e38bc0048ce7088e2fe401e815d1e5203cc09a85b90aae1254299883f1f42042c26f4005800a004c00086ad0099004e00280070212003e000801f1cb9001e0408de4800b0004002828d0002003c002800703360eac00083bd01823d8400e82c90106061409c82cf20a2216401585bf170a1ddc022400f80020144002800703360efc005c0011d163974060801d05922f2c01680830131001e00081d5009a0a2c26040058002009c2c884c08003000400d800b01aa004c01e8005001e005406980eb03ca22843db802f002e02f40c381e10566085c10c83e1055a0b5c0ff82710b3a001c74e8e99056e1dcc7b38096800f004c005801b002e00540f083df030e085401a8601000d00be00d800b002a03ac40a800f03ae418c0ef40178016007c00b86010741005e0028013002a079402040158016007c00a8001001603542ce8160802b002c0178001000a004c06a8819002a031c2ce815a802b00040058013006a035404981aa801f005c00d825b001e0054063902e802b002c00b801f003607542ce84c1002a191a007c0170036075401c800f117500be000800b01aa00ba007c00b001e007c021400f8002002c06a802f002e006c12d800b0026061c0f0821507be001e817813910b219c4036882b18aa)) (q (ReplayFast.packedGroup 3 0x4400240138002009c02040118002009c00680030d7a02a4000800f801a000c05b803304610006000800d0006001c0cd80590cca0634081400d803a002e0038949000700040038e2f004e397400483970006005431a800a800700046d880010012003c74f83e3077a001c71780271cba02dc751800d02be3a8442889ef0e7a000c781803d1a2d003e00080071c5e009c06c8e5c80130024000800f000e38bc0138e5d1cfe2a5c05b820e80130004007800900223a7a004c001001e001c71780271cba002473f40118002039c446800f000e38bc0138e5d016e3a8c73f8a971d42004464e8133002a04046d840118022) (q (ReplayFast.packedGroup 2 0x1af40078e608003001400080150006002400383e507fd001e0058027000200540018009000e398405b81471d59001e26b81b4800b000c00389490006001435e800f004e007a002c027000605a401280570036146447180048003004400080130c6a00241cb801b00690046009802d07220004471800d1e1e) (ReplayFast.packedGroup 0 0x5800d0066002c01380030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34430 : (runProg 6 (evenMask 217) (s34430,get4 s34430 0) p34430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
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
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h54 h74 h75 h85 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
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
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s34430 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3455,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z967,Z5368,Z967,Z967⟩,⟨Z1853,(R (R Z6481 u21 21) u85 85),Z1853,Z1853⟩,⟨(R u112 Z2487 112),(R (R Z7433 u21 21) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z3716,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R Z1195 u85 85),Z5669,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2016,Z6792,Z2016,Z2016⟩,⟨(R u54 Z2754 54),(R (R Z7646 u21 21) u85 85),(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z404,Z4536,Z404,Z404⟩,⟨(R u96 Z1446 96),Z5849,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2189,(R Z7059 u75 75),Z2189,Z2189⟩,Z3018⟩,⟨⟨Z679,Z5137,Z679,Z679⟩,⟨(R u96 Z1652 96),(R (R Z6124 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2339,(R Z7300 u75 75),Z2339,Z2339⟩,Z3207⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3509,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1005,Z5408,Z1005,Z1005⟩,⟨Z1879,Z6580,Z1879,Z1879⟩,⟨(R Z2574 u118 118),Z7488,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z291,Z3773,Z291,Z291⟩,⟨(R u96 Z1242 96),Z5707,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2047 48),(R (R Z6826 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 Z2835 119),(R (R Z7670 u21 21) u85 85),(R u119 Z2835 119),(R u119 Z2835 119)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4782,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1530 32),Z5871,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2236,Z7081,Z2236,Z2236⟩,Z3052⟩,⟨⟨Z735,Z5188,Z735,Z735⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z6246 u21 21) u75 75) u85 85),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2364 48),(R Z7324 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3619,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1030,Z5459,Z1030,Z1030⟩,⟨Z1924,Z6704,Z1924,Z1924⟩,⟨(R (R Z2650 u50 50) u51 51),Z7531,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z331,Z3845,Z331,Z331⟩,⟨(R u89 Z1337 89),Z5758,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2086,Z6894,Z2086,Z2086⟩,⟨(R u49 Z2907 49),Z7766,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z591 u10 10),Z4916,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1575 32),Z6004,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2273 112),(R (R Z7108 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3105⟩,⟨⟨(R Z775 u75 75),Z5255,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6320,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2408 48),(R Z7363 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3339⟩⟩,⟨⟨⟨Z190,Z3656,Z190,Z190⟩,⟨Z1138,Z5508,Z1138,Z1138⟩,⟨(R Z1973 u118 118),(R Z6764 u75 75),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2678,(R (R Z7575 u21 21) u85 85),Z2678,Z2678⟩⟩,⟨⟨Z366,Z3866,Z366,Z366⟩,⟨(R u89 Z1390 89),Z5809,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R Z2162 u10 10),(R (R Z6972 u21 21) u85 85),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z2986⟩,⟨⟨Z646,Z5027,Z646,Z646⟩,⟨(R u96 Z1608 96),Z6076,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2314,Z7144,Z2314,Z2314⟩,Z3140⟩,⟨⟨Z920,Z5298,Z920,Z920⟩,⟨Z1819,Z6412,Z1819,Z1819⟩,⟨(R u48 Z2465 48),Z7409,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3464,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z972,Z5374,Z972,Z972⟩,⟨Z1859,(R (R Z6489 u21 21) u85 85),Z1859,Z1859⟩,⟨(R u113 Z2507 113),Z7455,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z275,Z3756,Z275,Z275⟩,⟨(R u32 Z1212 32),Z5683,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u119 Z2020 119),Z6798,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u54 (R Z2759 u50 50) 54),(R (R Z7652 u21 21) u85 85),(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4716,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1456 96),Z5857,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2205,(R Z7065 u75 75),Z2205,Z2205⟩,(R Z3025 u51 51)⟩,⟨⟨(R Z694 u10 10),Z5144,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1656 96),Z6134,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2343,(R Z7306 u75 75),Z2343,Z2343⟩,Z3224⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1016,Z5415,Z1016,Z1016⟩,⟨(R (R Z1896 u5 5) u33 33),Z6604,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2605 113),(R (R Z7502 u21 21) u85 85),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z295,Z3799,Z295,Z295⟩,⟨(R u89 Z1281 89),Z5734,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2061 112),Z6846,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 Z2839 119),(R (R Z7676 u21 21) u85 85),(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨(R u9 Z515 9),Z4843,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u32 Z1534 32),Z5930,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2240 u75 75),Z7088,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3075⟩,⟨⟨Z739,Z5198,Z739,Z739⟩,⟨Z1751,(R Z6264 u75 75),Z1751,Z1751⟩,⟨(R u112 Z2378 112),(R Z7330 u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨⟨Z175,Z3635,Z175,Z175⟩,⟨Z1037,Z5478,Z1037,Z1037⟩,⟨(R u54 Z1934 54),(R (R Z6719 u21 21) u85 85),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2664,Z7537,Z2664,Z2664⟩⟩,⟨⟨Z342,Z3850,Z342,Z342⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5765,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R Z2104 u33 33),(R (R Z6934 u21 21) u85 85),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2953,Z7784,Z2953,Z2953⟩⟩,⟨⟨(R Z616 u75 75),Z4924,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1580 32),(R Z6040 u75 75),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2280 112),(R (R Z7112 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3111⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5263,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1796,Z6328,Z1796,Z1796⟩,⟨(R u112 Z2428 112),(R Z7377 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3663,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5583,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1977,(R Z6770 u75 75),Z1977,Z1977⟩,⟨(R u54 (R u49 Z2686 49) 54),Z7591,(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩⟩,⟨⟨Z379,Z3874,Z379,Z379⟩,⟨(R u89 Z1401 89),Z5814,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2167,(R (R Z6976 u21 21) u85 85),Z2167,Z2167⟩,Z2990⟩,⟨⟨Z653,Z5058,Z653,Z653⟩,⟨(R u32 Z1633 32),Z6100,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2327,Z7152,Z2327,Z2327⟩,(R Z3152 u121 121)⟩,⟨⟨Z924,Z5306,Z924,Z924⟩,⟨Z1830,(R (R Z6456 u21 21) u85 85),Z1830,Z1830⟩,⟨(R u112 Z2474 112),Z7414,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3493,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z986 u81 81),Z5388,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1865,Z6540,Z1865,Z1865⟩,⟨(R u113 Z2516 113),Z7471,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z282,Z3761,Z282,Z282⟩,⟨(R u32 Z1219 32),Z5695,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2025,Z6810,Z2025,Z2025⟩,⟨(R u119 Z2818 119),(R (R Z7658 u21 21) u85 85),(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨(R u74 Z500 74),Z4751,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1476,Z5862,Z1476,Z1476⟩,⟨Z2214,Z7069,Z2214,Z2214⟩,Z3035⟩,⟨⟨(R u74 Z703 74),Z5164,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6148,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2347,(R Z7312 u75 75),Z2347,Z2347⟩,(R u119 Z3248 119)⟩⟩,⟨⟨⟨Z141,Z3566,Z141,Z141⟩,⟨Z1021,Z5427,Z1021,Z1021⟩,⟨Z1905,Z6629,Z1905,Z1905⟩,⟨(R u113 Z2615 113),(R (R Z7506 u21 21) u85 85),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z299,Z3816,Z299,Z299⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5744,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2070 112),Z6855,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u119 Z2872 119),(R (R Z7687 u21 21) u85 85),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z522,Z4865,Z522,Z522⟩,⟨(R u96 Z1548 96),(R Z5966 u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2249 48),(R (R Z7095 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3086⟩,⟨⟨Z743,Z5219,Z743,Z743⟩,⟨Z1756,(R Z6282 u75 75),Z1756,Z1756⟩,⟨(R u112 Z2388 112),(R (R (R Z7336 u21 21) u75 75) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3320⟩⟩,⟨⟨⟨Z180,Z3642,Z180,Z180⟩,⟨Z1041,Z5492,Z1041,Z1041⟩,⟨Z1954,(R (R Z6736 u21 21) u85 85),Z1954,Z1954⟩,⟨Z2670,Z7564,Z2670,Z2670⟩⟩,⟨⟨Z347,Z3856,Z347,Z347⟩,⟨(R u74 Z1349 74),Z5784,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R Z2134 u73 73) u121 121),(R (R Z6947 u21 21) u85 85),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2962,Z7801,Z2962,Z2962⟩⟩,⟨⟨Z622,Z4932,Z622,Z622⟩,⟨(R u96 Z1600 96),(R (R Z6053 u21 21) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2287 112),Z7128,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3118⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5267,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1808,Z6372,Z1808,Z1808⟩,⟨(R u112 Z2432 112),(R Z7396 u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3680,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1165,Z5608,Z1165,Z1165⟩,⟨(R Z2001 u55 55),Z6779,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7606,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z385,Z3880,Z385,Z385⟩,⟨(R u32 Z1425 32),Z5827,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2171 74),Z7003,(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R Z2996 u121 121)⟩,⟨⟨Z660,Z5068,Z660,Z660⟩,⟨(R u96 Z1644 96),Z6112,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2331,Z7162,Z2331,Z2331⟩,Z3158⟩,⟨⟨(R Z931 u81 81),Z5323,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1844,(R (R Z6462 u21 21) u85 85),Z1844,Z1844⟩,⟨(R u112 Z2478 112),Z7421,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3500,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z991,Z5394,Z991,Z991⟩,⟨Z1869,Z6560,Z1869,Z1869⟩,⟨(R u113 Z2552 113),Z7477,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z287,Z3765,Z287,Z287⟩,⟨(R u96 Z1235 96),Z5702,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2039 48),(R (R Z6820 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2827 119),(R (R Z7664 u21 21) u85 85),(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨(R u74 Z504 74),Z4769,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u89 Z1504 89),Z5866,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2226,Z7074,Z2226,Z2226⟩,(R Z3047 u121 121)⟩,⟨⟨(R u74 Z714 74),Z5183,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1723,(R Z6236 u75 75),Z1723,Z1723⟩,⟨(R u48 Z2352 48),(R Z7318 u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u119 Z3255 119)⟩⟩,⟨⟨⟨Z161,Z3615,Z161,Z161⟩,⟨Z1025,Z5441,Z1025,Z1025⟩,⟨Z1919,Z6652,Z1919,Z1919⟩,⟨Z2645,Z7522,Z2645,Z2645⟩⟩,⟨⟨Z310,Z3830,Z310,Z310⟩,⟨(R (R Z1330 u10 10) u25 25),Z5749,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u112 Z2076 112),Z6881,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u49 Z2895 49),Z7739,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z537 u3 3),Z4903,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u96 Z1558 96),(R (R Z5984 u21 21) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2259 48),Z7100,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3100⟩,⟨⟨(R Z771 u75 75),Z5247,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1762,(R (R Z6302 u21 21) u85 85),Z1762,Z1762⟩,⟨(R u48 Z2403 48),(R (R (R Z7342 u21 21) u75 75) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3331⟩⟩,⟨⟨⟨Z186,Z3649,Z186,Z186⟩,⟨(R u54 Z1113 54),Z5504,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1963,Z6742,Z1963,Z1963⟩,⟨Z2674,(R (R Z7569 u21 21) u85 85),Z2674,Z2674⟩⟩,⟨⟨Z351,Z3861,Z351,Z351⟩,⟨Z1369,Z5788,Z1369,Z1369⟩,⟨Z2150,Z6962,Z2150,Z2150⟩,⟨(R Z2970 u50 50),Z7821,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R u9 Z630 9),Z4957,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1604 96),Z6064,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2305,Z7138,Z2305,Z2305⟩,Z3130⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5283,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1814,Z6400,Z1814,Z1814⟩,⟨(R u112 Z2436 112),Z7402,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3382⟩⟩,⟨⟨⟨Z261,Z3704,Z261,Z261⟩,⟨(R u119 Z1184 119),Z5649,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2010,Z6786,Z2010,Z2010⟩,⟨(R u54 Z2744 54),Z7632,(R u54 Z2744 54),(R u54 Z2744 54)⟩⟩,⟨⟨Z392,Z3886,Z392,Z392⟩,⟨(R u32 Z1432 32),Z5837,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2178 74),(R Z7054 u75 75),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3005⟩,⟨⟨(R Z667 u73 73),Z5103,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1648 96),Z6119,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2335,(R Z7293 u75 75),Z2335,Z2335⟩,(R u54 Z3167 54)⟩,⟨⟨Z936,Z5359,Z936,Z936⟩,⟨Z1848,(R (R Z6467 u21 21) u85 85),Z1848,Z1848⟩,⟨(R u112 Z2482 112),(R (R Z7427 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3456,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z968,Z5369,Z968,Z968⟩,⟨Z1854,(R (R Z6484 u21 21) u85 85),Z1854,Z1854⟩,⟨(R u49 Z2499 49),Z7446,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3719,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1203 32),Z5671,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u119 Z2017 119),(R (R Z6794 u21 21) u85 85),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u54 (R Z2755 u50 50) 54),(R (R Z7649 u21 21) u85 85),(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩⟩,⟨⟨Z405,Z4660,Z405,Z405⟩,⟨(R u96 Z1450 96),Z5850,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2199,(R Z7060 u75 75),Z2199,Z2199⟩,(R Z3020 u51 51)⟩,⟨⟨Z680,Z5140,Z680,Z680⟩,⟨(R u96 Z1653 96),Z6130,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2340,(R Z7301 u75 75),Z2340,Z2340⟩,(R Z3208 u118 118)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3510,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1010,Z5409,Z1010,Z1010⟩,⟨(R Z1892 u33 33),Z6592,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u119 (R u113 Z2602 113) 119),(R (R Z7489 u21 21) u85 85),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨Z292,Z3774,Z292,Z292⟩,⟨(R u96 Z1244 96),Z5712,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2048 48),(R (R Z6827 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2836 119),(R (R Z7671 u21 21) u85 85),(R u119 Z2836 119),(R u119 Z2836 119)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4793,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1531 32),Z5872,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2237 u75 75),(R (R Z7083 u21 21) u85 85),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3054⟩,⟨⟨Z736,Z5189,Z736,Z736⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z6247 u21 21) u75 75) u85 85),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2375 112),(R Z7325 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨⟨Z172,Z3620,Z172,Z172⟩,⟨Z1031,Z5464,Z1031,Z1031⟩,⟨(R u54 Z1927 54),Z6708,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7532,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z332,Z3847,Z332,Z332⟩,⟨(R u89 Z1338 89),Z5759,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u9 Z2087 9),(R Z6918 u75 75),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R u49 Z2910 49),Z7767,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨(R u74 Z605 74),Z4919,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1576 32),Z6008,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2274 112),(R (R Z7109 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3106⟩,⟨⟨Z777,Z5257,Z777,Z777⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6321,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2409 48),(R Z7367 u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3341⟩⟩,⟨⟨⟨Z191,Z3658,Z191,Z191⟩,⟨(R Z1142 u85 85),Z5537,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z1974 u118 118),(R Z6765 u75 75),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2679,(R (R Z7576 u21 21) u85 85),Z2679,Z2679⟩⟩,⟨⟨Z372,Z3868,Z372,Z372⟩,⟨Z1395,Z5811,Z1395,Z1395⟩,⟨Z2164,(R (R Z6973 u21 21) u85 85),Z2164,Z2164⟩,Z2987⟩,⟨⟨Z647,Z5028,Z647,Z647⟩,⟨(R u32 Z1627 32),Z6080,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2315,Z7145,Z2315,Z2315⟩,Z3141⟩,⟨⟨Z921,Z5303,Z921,Z921⟩,⟨Z1821,Z6440,Z1821,Z1821⟩,⟨(R u48 Z2471 48),Z7410,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3488,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z979,Z5376,Z979,Z979⟩,⟨Z1860,(R (R Z6490 u21 21) u85 85),Z1860,Z1860⟩,⟨(R u113 Z2509 113),Z7459,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z276,Z3758,Z276,Z276⟩,⟨(R u32 Z1215 32),Z5684,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2021,(R (R Z6806 u21 21) u85 85),Z2021,Z2021⟩,⟨(R u119 Z2815 119),(R (R Z7653 u21 21) u85 85),(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨(R (R (R u9 Z429 9) u10 10) u25 25),Z4720,(R (R (R u9 Z429 9) u10 10) u25 25),(R (R (R u9 Z429 9) u10 10) u25 25)⟩,⟨(R u96 Z1457 96),Z5858,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2208,(R Z7066 u75 75),Z2208,Z2208⟩,Z3031⟩,⟨⟨Z695,Z5145,Z695,Z695⟩,⟨(R u96 Z1657 96),Z6135,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2344,(R (R (R Z7308 u21 21) u75 75) u85 85),Z2344,Z2344⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3540,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1017,Z5416,Z1017,Z1017⟩,⟨(R (R Z1897 u5 5) u33 33),Z6608,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u119 (R u113 Z2612 113) 119),(R (R Z7503 u21 21) u85 85),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z296,Z3800,Z296,Z296⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5738,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2064 112),Z6849,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2840,(R (R Z7677 u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨(R u9 Z516 9),Z4846,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u32 Z1535 32),Z5951,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2241 u75 75),Z7092,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3077⟩,⟨⟨Z740,Z5202,Z740,Z740⟩,⟨Z1752,(R Z6268 u75 75),Z1752,Z1752⟩,⟨(R u112 Z2385 112),(R (R (R Z7333 u21 21) u75 75) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨⟨Z176,Z3637,Z176,Z176⟩,⟨Z1038,Z5479,Z1038,Z1038⟩,⟨(R u54 Z1941 54),(R Z6732 u75 75),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨Z2666,Z7538,Z2666,Z2666⟩⟩,⟨⟨Z343,Z3852,Z343,Z343⟩,⟨(R u89 Z1342 89),Z5775,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2110,Z6939,Z2110,Z2110⟩,⟨Z2956,Z7786,Z2956,Z2956⟩⟩,⟨⟨Z618,Z4926,Z618,Z618⟩,⟨(R u32 Z1581 32),Z6042,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2281 112),(R (R Z7115 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3112⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5264,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1798,Z6340,Z1798,Z1798⟩,⟨(R u112 Z2429 112),(R Z7385 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3665,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5586,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1978,(R Z6772 u75 75),Z1978,Z1978⟩,⟨(R u54 (R u49 Z2687 49) 54),Z7594,(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩⟩,⟨⟨Z380,Z3875,Z380,Z380⟩,⟨(R Z1411 u75 75),Z5815,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2168,(R (R Z6979 u21 21) u85 85),Z2168,Z2168⟩,(R Z2993 u121 121)⟩,⟨⟨Z654,Z5060,Z654,Z654⟩,⟨(R u32 Z1636 32),(R Z6106 u75 75),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2328,Z7155,Z2328,Z2328⟩,(R Z3153 u121 121)⟩,⟨⟨Z926,Z5308,Z926,Z926⟩,⟨Z1834,(R (R Z6457 u21 21) u85 85),Z1834,Z1834⟩,⟨(R u112 Z2475 112),Z7416,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3495,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z988 u81 81),Z5389,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1866,Z6542,Z1866,Z1866⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7472,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨Z283,Z3762,Z283,Z283⟩,⟨(R u32 Z1221 32),Z5696,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2032 48),Z6811,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 Z2821 119),(R (R Z7659 u21 21) u85 85),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R u74 Z501 74),Z4757,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1482,Z5863,Z1482,Z1482⟩,⟨Z2217,(R (R Z7070 u21 21) u85 85),Z2217,Z2217⟩,Z3044⟩,⟨⟨(R u74 Z704 74),Z5167,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6160,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2348,(R Z7313 u75 75),Z2348,Z2348⟩,(R u119 Z3251 119)⟩⟩,⟨⟨⟨Z158,Z3572,Z158,Z158⟩,⟨Z1022,Z5429,Z1022,Z1022⟩,⟨Z1906,Z6631,Z1906,Z1906⟩,⟨(R u113 Z2616 113),(R (R Z7509 u21 21) u85 85),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,Z3823,Z300,Z300⟩,⟨Z1307,Z5745,Z1307,Z1307⟩,⟨(R u112 Z2071 112),Z6863,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u119 Z2873 119),Z7734,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R u9 Z524 9),Z4875,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u96 Z1549 96),(R Z5968 u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2253 48),Z7097,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3087⟩,⟨⟨Z748,Z5220,Z748,Z748⟩,⟨Z1759,(R Z6284 u75 75),Z1759,Z1759⟩,⟨(R u112 Z2389 112),(R (R (R Z7337 u21 21) u75 75) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3322⟩⟩,⟨⟨⟨Z183,Z3644,Z183,Z183⟩,⟨Z1095,Z5500,Z1095,Z1095⟩,⟨Z1955,Z6739,Z1955,Z1955⟩,⟨Z2671,Z7565,Z2671,Z2671⟩⟩,⟨⟨Z348,Z3858,Z348,Z348⟩,⟨(R u74 Z1350 74),Z5785,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6950,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2965,Z7815,Z2965,Z2965⟩⟩,⟨⟨(R u9 Z624 9),Z4934,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1601 96),(R (R Z6054 u21 21) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2292,Z7130,Z2292,Z2292⟩,Z3121⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5274,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1809,Z6380,Z1809,Z1809⟩,⟨(R u112 Z2433 112),(R Z7397 u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3697,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1172 u21 21) u55 55),Z5621,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z2004,(R (R Z6781 u21 21) u85 85),Z2004,Z2004⟩,⟨(R u113 Z2724 113),Z7610,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z386,Z3881,Z386,Z386⟩,⟨(R u32 Z1426 32),Z5832,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2172 74),Z7016,(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R Z2997 u121 121)⟩,⟨⟨Z664,Z5070,Z664,Z664⟩,⟨(R u96 Z1645 96),Z6114,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2332,Z7170,Z2332,Z2332⟩,(R u54 Z3163 54)⟩,⟨⟨(R Z932 u81 81),Z5353,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1845,(R (R Z6464 u21 21) u85 85),Z1845,Z1845⟩,⟨(R u112 Z2479 112),(R (R Z7424 u21 21) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3503,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z992,Z5403,Z992,Z992⟩,⟨Z1870,Z6564,Z1870,Z1870⟩,⟨(R u113 Z2556 113),Z7478,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z288,Z3767,Z288,Z288⟩,⟨(R u96 Z1236 96),Z5703,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2041 48),(R (R Z6821 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z2829 119),(R (R Z7665 u21 21) u85 85),(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨(R u74 Z505 74),Z4773,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u89 Z1505 89),Z5868,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2227,Z7075,Z2227,Z2227⟩,(R Z3048 u121 121)⟩,⟨⟨(R u74 Z715 74),Z5184,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6238 u75 75),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2360 48),(R (R (R Z7320 u21 21) u75 75) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3260⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3616,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1027,Z5448,Z1027,Z1027⟩,⟨Z1920,Z6664,Z1920,Z1920⟩,⟨Z2646,Z7524,Z2646,Z2646⟩⟩,⟨⟨Z320,Z3831,Z320,Z320⟩,⟨(R Z1333 u10 10),Z5750,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2079,(R Z6885 u75 75),Z2079,Z2079⟩,⟨(R u49 Z2898 49),Z7748,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z565,Z4904,Z565,Z565⟩,⟨(R u96 Z1559 96),Z5992,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2260 48),Z7104,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3101⟩,⟨⟨(R Z772 u75 75),Z5249,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1763,(R (R Z6304 u21 21) u85 85),Z1763,Z1763⟩,⟨(R u48 Z2404 48),(R Z7355 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3333⟩⟩,⟨⟨⟨Z187,Z3651,Z187,Z187⟩,⟨(R u54 Z1114 54),Z5505,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1968,Z6745,Z1968,Z1968⟩,⟨Z2675,(R (R Z7570 u21 21) u85 85),Z2675,Z2675⟩⟩,⟨⟨Z352,Z3862,Z352,Z352⟩,⟨Z1380,Z5803,Z1380,Z1380⟩,⟨Z2153,Z6964,Z2153,Z2153⟩,⟨(R Z2971 u50 50),Z7822,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R u9 Z631 9),Z4993,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1605 96),Z6068,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2310,Z7139,Z2310,Z2310⟩,Z3131⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5284,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1815,(R (R Z6401 u21 21) u85 85),Z1815,Z1815⟩,⟨(R u112 Z2437 112),Z7404,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3384⟩⟩,⟨⟨⟨Z262,Z3708,Z262,Z262⟩,⟨(R u119 Z1192 119),Z5652,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2013 119),Z6787,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u54 Z2748 54),(R (R Z7643 u21 21) u85 85),(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z395,Z4024,Z395,Z395⟩,⟨(R u96 Z1440 96),Z5841,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2180 74),(R Z7055 u75 75),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3006⟩,⟨⟨(R Z669 u73 73),Z5104,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1649 96),(R (R Z6121 u21 21) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2336,(R (R (R Z7295 u21 21) u75 75) u85 85),Z2336,Z2336⟩,Z3181⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5360,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1850,(R (R Z6468 u21 21) u85 85),Z1850,Z1850⟩,⟨(R u112 Z2483 112),(R (R Z7428 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z970,Z5370,Z970,Z970⟩,⟨Z1856,(R (R Z6485 u21 21) u85 85),Z1856,Z1856⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z7451,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3724,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1209 32),Z5679,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2018,Z6796,Z2018,Z2018⟩,⟨(R u54 (R Z2756 u50 50) 54),(R (R Z7650 u21 21) u85 85),(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4676,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1451 96),Z5852,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2203,(R Z7061 u75 75),Z2203,Z2203⟩,(R Z3021 u51 51)⟩,⟨⟨(R Z692 u10 10),Z5142,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1654 96),Z6132,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2341,(R Z7304 u75 75),Z2341,Z2341⟩,(R Z3210 u118 118)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3512,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1014,Z5413,Z1014,Z1014⟩,⟨(R (R Z1893 u5 5) u33 33),Z6596,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2603 113),Z7491,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z293,Z3793,Z293,Z293⟩,⟨(R u96 Z1245 96),Z5727,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2050 48),(R (R Z6828 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2837 119),(R (R Z7672 u21 21) u85 85),(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4804,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1532 32),Z5914,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2238 u75 75),Z7086,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3055⟩,⟨⟨Z737,Z5192,Z737,Z737⟩,⟨Z1749,(R (R (R Z6248 u21 21) u75 75) u85 85),Z1749,Z1749⟩,⟨(R u112 Z2376 112),(R Z7326 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨⟨Z173,Z3632,Z173,Z173⟩,⟨Z1034,Z5476,Z1034,Z1034⟩,⟨(R u54 Z1930 54),Z6712,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7533,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z333,Z3848,Z333,Z333⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5760,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u9 Z2090 9),(R (R (R Z6920 u21 21) u75 75) u85 85),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z2946,Z7768,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z606 74),Z4920,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1577 32),Z6020,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2275 112),(R (R Z7110 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3108⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5260,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6323,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2410 48),(R Z7368 u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3351⟩⟩,⟨⟨⟨Z192,Z3660,Z192,Z192⟩,⟨(R (R Z1143 u85 85) u118 118),Z5557,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R Z1975 u118 118),(R Z6766 u75 75),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2680,(R (R Z7577 u21 21) u85 85),Z2680,Z2680⟩⟩,⟨⟨Z377,Z3869,Z377,Z377⟩,⟨(R u89 Z1397 89),Z5812,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2165,(R (R Z6974 u21 21) u85 85),Z2165,Z2165⟩,Z2988⟩,⟨⟨Z648,Z5053,Z648,Z648⟩,⟨(R u32 Z1628 32),Z6092,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2317,Z7149,Z2317,Z2317⟩,Z3147⟩,⟨⟨Z922,Z5304,Z922,Z922⟩,⟨Z1822,(R (R Z6453 u21 21) u85 85),Z1822,Z1822⟩,⟨(R u112 Z2472 112),(R (R Z7411 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3489,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R Z984 u81 81),Z5377,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1863,(R (R Z6492 u21 21) u85 85),Z1863,Z1863⟩,⟨(R u113 Z2511 113),Z7460,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z277,Z3759,Z277,Z277⟩,⟨(R u32 Z1216 32),Z5692,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2022 119),Z6808,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 Z2816 119),(R (R Z7654 u21 21) u85 85),(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨(R u74 Z497 74),Z4732,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1458 96),Z5859,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2209,(R Z7067 u75 75),Z2209,Z2209⟩,Z3032⟩,⟨⟨(R Z697 u10 10),Z5146,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1658 96),Z6140,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2345,(R Z7310 u75 75),Z2345,Z2345⟩,(R Z3235 u55 55)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3542,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1018,Z5417,Z1018,Z1018⟩,⟨Z1899,Z6620,Z1899,Z1899⟩,⟨(R u119 (R u113 Z2613 113) 119),(R (R Z7504 u21 21) u85 85),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z297,Z3810,Z297,Z297⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5739,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2065 112),Z6853,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u54 Z2852 54),(R (R Z7685 u21 21) u85 85),(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨Z518,Z4848,Z518,Z518⟩,⟨(R u96 Z1546 96),Z5956,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2243 48),Z7093,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3078⟩,⟨⟨Z741,Z5213,Z741,Z741⟩,⟨Z1753,(R Z6270 u75 75),Z1753,Z1753⟩,⟨(R u112 Z2386 112),(R (R (R Z7334 u21 21) u75 75) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨⟨Z177,Z3639,Z177,Z177⟩,⟨Z1039,Z5480,Z1039,Z1039⟩,⟨(R u54 Z1943 54),Z6733,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2667,Z7546,Z2667,Z2667⟩⟩,⟨⟨Z344,Z3854,Z344,Z344⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5776,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R Z2130 u121 121),Z6940,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2958,Z7797,Z2958,Z2958⟩⟩,⟨⟨(R u9 Z619 9),Z4928,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1582 32),Z6044,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2285 112),(R (R Z7116 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3115⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5265,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1799,(R (R Z6353 u21 21) u85 85),Z1799,Z1799⟩,⟨(R u112 Z2430 112),(R Z7386 u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3668,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1147 u118 118),Z5597,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1988,(R Z6773 u75 75),Z1988,Z1988⟩,⟨(R u49 Z2698 49),Z7595,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z382,Z3876,Z382,Z382⟩,⟨(R u32 Z1419 32),Z5816,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2169 74),(R (R Z6980 u21 21) u85 85),(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R Z2994 u121 121)⟩,⟨⟨Z658,Z5062,Z658,Z658⟩,⟨(R u32 Z1642 32),(R Z6108 u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2329,Z7156,Z2329,Z2329⟩,(R Z3156 u121 121)⟩,⟨⟨Z927,Z5309,Z927,Z927⟩,⟨Z1839,(R (R Z6460 u21 21) u85 85),Z1839,Z1839⟩,⟨(R u112 Z2476 112),Z7417,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3496,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,Z5391,Z989,Z989⟩,⟨Z1867,Z6544,Z1867,Z1867⟩,⟨(R u113 Z2550 113),Z7473,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z284,Z3763,Z284,Z284⟩,⟨(R u96 Z1229 96),Z5697,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2035 48),Z6816,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 Z2822 119),(R (R Z7660 u21 21) u85 85),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u74 Z502 74),Z4763,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u89 Z1498 89),Z5864,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2218,Z7072,Z2218,Z2218⟩,Z3045⟩,⟨⟨Z705,Z5178,Z705,Z705⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6162,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2349 48),(R Z7314 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u119 Z3252 119)⟩⟩,⟨⟨⟨Z159,Z3613,Z159,Z159⟩,⟨Z1023,Z5436,Z1023,Z1023⟩,⟨Z1912,Z6644,Z1912,Z1912⟩,⟨(R u113 Z2617 113),(R (R Z7510 u21 21) u85 85),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z308,Z3826,Z308,Z308⟩,⟨Z1322,Z5746,Z1322,Z1322⟩,⟨(R u112 Z2073 112),Z6866,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 Z2876 119),Z7735,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u9 Z525 9),Z4899,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u96 Z1556 96),(R (R Z5981 u21 21) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2254 48),Z7098,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3092⟩,⟨⟨Z764,Z5230,Z764,Z764⟩,⟨Z1760,(R Z6288 u75 75),Z1760,Z1760⟩,⟨(R u112 Z2390 112),(R (R (R Z7340 u21 21) u75 75) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3326⟩⟩,⟨⟨⟨Z184,Z3645,Z184,Z184⟩,⟨(R u54 Z1108 54),Z5501,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1957,Z6740,Z1957,Z1957⟩,⟨Z2672,Z7566,Z2672,Z2672⟩⟩,⟨⟨Z349,Z3859,Z349,Z349⟩,⟨(R u74 Z1353 74),Z5786,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2136,(R (R Z6959 u21 21) u85 85),Z2136,Z2136⟩,⟨(R Z2967 u50 50),Z7816,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R u9 Z625 9),Z4935,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1602 96),(R (R Z6056 u21 21) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2295,Z7131,Z2295,Z2295⟩,Z3126⟩,⟨⟨Z883,Z5278,Z883,Z883⟩,⟨Z1812,Z6392,Z1812,Z1812⟩,⟨(R u112 Z2434 112),(R (R Z7399 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3378⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3699,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1180,Z5624,Z1180,Z1180⟩,⟨(R u119 Z2006 119),Z6783,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u54 Z2742 54),Z7630,(R u54 Z2742 54),(R u54 Z2742 54)⟩⟩,⟨⟨Z389,Z3884,Z389,Z389⟩,⟨(R u32 Z1430 32),Z5834,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2176,Z7019,Z2176,Z2176⟩,Z2998⟩,⟨⟨(R Z665 u73 73),Z5071,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1646 96),Z6117,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2333,Z7171,Z2333,Z2333⟩,Z3165⟩,⟨⟨(R Z933 u81 81),Z5355,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1846,(R (R Z6465 u21 21) u85 85),Z1846,Z1846⟩,⟨(R u112 Z2480 112),(R (R Z7425 u21 21) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3505,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z993,Z5404,Z993,Z993⟩,⟨Z1871,Z6572,Z1871,Z1871⟩,⟨(R u113 Z2557 113),Z7486,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z289,Z3769,Z289,Z289⟩,⟨(R u96 Z1238 96),Z5704,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2044 48),(R (R Z6822 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 Z2833 119),(R (R Z7666 u21 21) u85 85),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4775,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u89 Z1511 89),Z5869,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2229,Z7076,Z2229,Z2229⟩,(R Z3049 u121 121)⟩,⟨⟨(R u74 Z716 74),Z5185,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6240 u75 75),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2361 48),(R Z7322 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3264⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3617,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1028,Z5453,Z1028,Z1028⟩,⟨Z1922,Z6668,Z1922,Z1922⟩,⟨Z2647,Z7525,Z2647,Z2647⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3832,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u89 Z1335 89),Z5755,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2083,(R (R Z6889 u21 21) u85 85),Z2083,Z2083⟩,⟨(R u49 Z2901 49),Z7751,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z588 u10 10),Z4910,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1560 96),Z5996,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2261 48),Z7105,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3103⟩,⟨⟨(R Z773 u75 75),Z5252,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1765,Z6310,Z1765,Z1765⟩,⟨(R u48 Z2405 48),(R Z7359 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3335⟩⟩,⟨⟨⟨Z188,Z3652,Z188,Z188⟩,⟨(R u54 Z1115 54),Z5506,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R Z1971 u118 118),Z6746,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2676,(R (R Z7571 u21 21) u85 85),Z2676,Z2676⟩⟩,⟨⟨Z353,Z3863,Z353,Z353⟩,⟨(R Z1383 u25 25),Z5807,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R Z2158 u10 10),Z6965,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2984,Z7841,Z2984,Z2984⟩⟩,⟨⟨Z634,Z5001,Z634,Z634⟩,⟨(R u96 Z1606 96),Z6072,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2311,Z7142,Z2311,Z2311⟩,Z3133⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5287,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1817,(R (R Z6402 u21 21) u85 85),Z1817,Z1817⟩,⟨(R u48 Z2457 48),Z7405,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3385⟩⟩,⟨⟨⟨Z263,Z3710,Z263,Z263⟩,⟨(R u119 Z1193 119),Z5658,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2014,Z6790,Z2014,Z2014⟩,⟨(R u54 Z2749 54),(R (R Z7644 u21 21) u85 85),(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z401,Z4044,Z401,Z401⟩,⟨(R u96 Z1444 96),Z5845,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2182 74),(R (R (R Z7056 u21 21) u75 75) u85 85),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3009⟩,⟨⟨(R Z670 u73 73),Z5127,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1650 96),(R (R Z6122 u21 21) u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2337,(R Z7297 u75 75),Z2337,Z2337⟩,(R Z3205 u118 118)⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5362,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1851,(R (R Z6469 u21 21) u85 85),Z1851,Z1851⟩,⟨(R u112 Z2484 112),(R (R Z7431 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z971,Z5373,Z971,Z971⟩,⟨Z1857,(R (R Z6488 u21 21) u85 85),Z1857,Z1857⟩,⟨(R u113 Z2506 113),Z7454,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3733,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1210 32),Z5681,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2019 119),Z6797,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u54 (R Z2757 u50 50) 54),(R (R Z7651 u21 21) u85 85),(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4684,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1452 96),Z5853,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2204,(R Z7062 u75 75),Z2204,Z2204⟩,(R Z3023 u51 51)⟩,⟨⟨(R Z693 u10 10),Z5143,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1655 96),Z6133,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2342,(R Z7305 u75 75),Z2342,Z2342⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3515,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1015,Z5414,Z1015,Z1015⟩,⟨(R (R Z1894 u5 5) u33 33),Z6600,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2604 113),Z7500,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z294,Z3794,Z294,Z294⟩,⟨(R u96 Z1247 96),Z5733,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2058 112),Z6842,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 Z2838 119),(R (R Z7675 u21 21) u85 85),(R u119 Z2838 119),(R u119 Z2838 119)⟩⟩,⟨⟨(R u9 Z513 9),Z4811,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u32 Z1533 32),Z5922,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2239 u75 75),Z7087,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3056⟩,⟨⟨Z738,Z5196,Z738,Z738⟩,⟨Z1750,(R Z6260 u75 75),Z1750,Z1750⟩,⟨(R u112 Z2377 112),(R Z7329 u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨⟨Z174,Z3633,Z174,Z174⟩,⟨Z1036,Z5477,Z1036,Z1036⟩,⟨Z1931,Z6718,Z1931,Z1931⟩,⟨Z2662,Z7536,Z2662,Z2662⟩⟩,⟨⟨Z334,Z3849,Z334,Z334⟩,⟨(R u89 Z1340 89),Z5764,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u9 Z2096 9),Z6933,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z2950,Z7776,Z2950,Z2950⟩⟩,⟨⟨Z611,Z4921,Z611,Z611⟩,⟨(R u32 Z1578 32),Z6024,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2279 112),(R (R Z7111 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3109⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5262,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6324,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2411 48),(R Z7375 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3352⟩⟩,⟨⟨⟨Z193,Z3661,Z193,Z193⟩,⟨(R (R Z1144 u85 85) u118 118),Z5582,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R Z1976 u118 118),(R (R (R Z6767 u21 21) u75 75) u85 85),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2681,Z7588,Z2681,Z2681⟩⟩,⟨⟨Z378,Z3870,Z378,Z378⟩,⟨(R u89 Z1399 89),Z5813,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u74 Z2166 74),(R (R Z6975 u21 21) u85 85),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z2989⟩,⟨⟨Z652,Z5056,Z652,Z652⟩,⟨(R u32 Z1631 32),Z6096,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2326,Z7151,Z2326,Z2326⟩,Z3151⟩,⟨⟨Z923,Z5305,Z923,Z923⟩,⟨Z1828,(R (R Z6454 u21 21) u85 85),Z1828,Z1828⟩,⟨(R u112 Z2473 112),Z7413,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3491,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z985 u81 81),Z5381,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1864,Z6536,Z1864,Z1864⟩,⟨(R u113 Z2513 113),Z7468,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z281,Z3760,Z281,Z281⟩,⟨(R u32 Z1218 32),Z5694,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2023 119),Z6809,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 Z2817 119),(R (R Z7657 u21 21) u85 85),(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨(R u74 Z498 74),Z4742,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1466,Z5860,Z1466,Z1466⟩,⟨Z2212,Z7068,Z2212,Z2212⟩,Z3034⟩,⟨⟨(R u74 Z702 74),Z5147,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6142,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2346,(R Z7311 u75 75),Z2346,Z2346⟩,(R Z3236 u55 55)⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3564,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1019,Z5422,Z1019,Z1019⟩,⟨Z1901,Z6624,Z1901,Z1901⟩,⟨(R u119 (R u113 Z2614 113) 119),(R (R Z7505 u21 21) u85 85),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z298,Z3813,Z298,Z298⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5743,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2067 112),Z6854,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2865 u55 55),(R (R Z7686 u21 21) u85 85),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z519,Z4854,Z519,Z519⟩,⟨(R u96 Z1547 96),Z5960,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2248 48),Z7094,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3080⟩,⟨⟨Z742,Z5215,Z742,Z742⟩,⟨Z1755,(R Z6272 u75 75),Z1755,Z1755⟩,⟨(R u112 Z2387 112),(R (R (R Z7335 u21 21) u75 75) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3318⟩⟩,⟨⟨⟨Z179,Z3641,Z179,Z179⟩,⟨Z1040,Z5491,Z1040,Z1040⟩,⟨Z1951,Z6734,Z1951,Z1951⟩,⟨Z2669,Z7554,Z2669,Z2669⟩⟩,⟨⟨Z345,Z3855,Z345,Z345⟩,⟨(R u74 Z1347 74),Z5779,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6946,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2959,Z7800,Z2959,Z2959⟩⟩,⟨⟨Z621,Z4930,Z621,Z621⟩,⟨(R u96 Z1599 96),Z6048,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2286 112),(R (R Z7117 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3117⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5266,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1800,(R (R Z6356 u21 21) u85 85),Z1800,Z1800⟩,⟨(R u112 Z2431 112),(R Z7395 u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3670,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1148,Z5603,Z1148,Z1148⟩,⟨Z1990,(R Z6777 u75 75),Z1990,Z1990⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7596,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z383,Z3878,Z383,Z383⟩,⟨(R u32 Z1420 32),Z5825,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2170,(R (R Z6981 u21 21) u85 85),Z2170,Z2170⟩,(R Z2995 u121 121)⟩,⟨⟨Z659,Z5064,Z659,Z659⟩,⟨(R u96 Z1643 96),Z6110,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2330,Z7157,Z2330,Z2330⟩,(R Z3157 u121 121)⟩,⟨⟨(R Z930 u81 81),Z5312,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1843,(R (R Z6461 u21 21) u85 85),Z1843,Z1843⟩,⟨(R u112 Z2477 112),Z7420,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3498,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z990,Z5393,Z990,Z990⟩,⟨Z1868,Z6548,Z1868,Z1868⟩,⟨(R u113 Z2551 113),Z7476,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z286,Z3764,Z286,Z286⟩,⟨(R u96 Z1232 96),Z5698,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2038 48),(R (R Z6819 u21 21) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2823 119),(R (R Z7661 u21 21) u85 85),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u74 Z503 74),Z4768,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u89 Z1499 89),Z5865,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2223,Z7073,Z2223,Z2223⟩,(R Z3046 u121 121)⟩,⟨⟨Z706,Z5179,Z706,Z706⟩,⟨Z1712,Z6164,Z1712,Z1712⟩,⟨(R u48 Z2350 48),(R Z7317 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u119 Z3254 119)⟩⟩,⟨⟨⟨Z160,Z3614,Z160,Z160⟩,⟨Z1024,Z5440,Z1024,Z1024⟩,⟨Z1918,Z6648,Z1918,Z1918⟩,⟨Z2628,(R (R Z7511 u21 21) u85 85),Z2628,Z2628⟩⟩,⟨⟨Z309,Z3829,Z309,Z309⟩,⟨Z1325,Z5748,Z1325,Z1325⟩,⟨(R u112 Z2074 112),Z6867,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2892 u118 118),Z7738,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z531,Z4900,Z531,Z531⟩,⟨(R u96 Z1557 96),(R (R Z5982 u21 21) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2255 48),Z7099,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3099⟩,⟨⟨Z765,Z5233,Z765,Z765⟩,⟨Z1761,(R (R Z6301 u21 21) u85 85),Z1761,Z1761⟩,⟨(R u48 Z2402 48),(R (R (R Z7341 u21 21) u75 75) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3328⟩⟩,⟨⟨⟨Z185,Z3647,Z185,Z185⟩,⟨(R u54 Z1111 54),Z5503,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨Z1959,Z6741,Z1959,Z1959⟩,⟨Z2673,(R (R Z7568 u21 21) u85 85),Z2673,Z2673⟩⟩,⟨⟨Z350,Z3860,Z350,Z350⟩,⟨Z1360,Z5787,Z1360,Z1360⟩,⟨Z2144,Z6961,Z2144,Z2144⟩,⟨(R Z2968 u50 50),Z7817,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z628,Z4940,Z628,Z628⟩,⟨(R u96 Z1603 96),Z6062,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2303,Z7135,Z2303,Z2303⟩,Z3127⟩,⟨⟨Z894,Z5282,Z894,Z894⟩,⟨Z1813,Z6398,Z1813,Z1813⟩,⟨(R u112 Z2435 112),Z7401,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3380⟩⟩,⟨⟨⟨Z247,Z3703,Z247,Z247⟩,⟨(R u119 Z1181 119),Z5645,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u119 Z2009 119),Z6784,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u54 Z2743 54),Z7631,(R u54 Z2743 54),(R u54 Z2743 54)⟩⟩,⟨⟨Z391,Z3885,Z391,Z391⟩,⟨(R u32 Z1431 32),Z5836,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2177 74),(R Z7053 u75 75),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z2999⟩,⟨⟨(R Z666 u73 73),Z5072,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1647 96),Z6118,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2334,Z7172,Z2334,Z2334⟩,(R u54 Z3166 54)⟩,⟨⟨(R Z934 u81 81),Z5357,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1847,(R (R Z6466 u21 21) u85 85),Z1847,Z1847⟩,⟨(R u112 Z2481 112),(R (R Z7426 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3506,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z999,Z5405,Z999,Z999⟩,⟨Z1873,Z6576,Z1873,Z1873⟩,⟨(R u113 Z2558 113),Z7487,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z290,Z3771,Z290,Z290⟩,⟨(R u96 Z1241 96),Z5706,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2045 48),(R (R Z6823 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2834 119),(R (R Z7667 u21 21) u85 85),(R u119 Z2834 119),(R u119 Z2834 119)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4779,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R Z1516 u85 85),Z5870,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2232,Z7079,Z2232,Z2232⟩,(R Z3051 u121 121)⟩,⟨⟨Z721,Z5186,Z721,Z721⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z6245 u21 21) u75 75) u85 85),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2362 48),(R Z7323 u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3618,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1029,Z5455,Z1029,Z1029⟩,⟨Z1923,Z6672,Z1923,Z1923⟩,⟨Z2648,Z7529,Z2648,Z2648⟩⟩,⟨⟨Z329,Z3842,Z329,Z329⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5757,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2084,Z6892,Z2084,Z2084⟩,⟨(R u49 Z2904 49),Z7752,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z590,Z4912,Z590,Z590⟩,⟨(R u96 Z1561 96),Z6000,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2269 112),Z7106,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3104⟩,⟨⟨Z774,Z5253,Z774,Z774⟩,⟨Z1770,Z6312,Z1770,Z1770⟩,⟨(R u48 Z2406 48),(R Z7360 u75 75),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3337⟩⟩,⟨⟨⟨Z189,Z3654,Z189,Z189⟩,⟨Z1133,Z5507,Z1133,Z1133⟩,⟨Z1972,Z6747,Z1972,Z1972⟩,⟨Z2677,(R (R Z7572 u21 21) u85 85),Z2677,Z2677⟩⟩,⟨⟨Z354,Z3864,Z354,Z354⟩,⟨(R u89 Z1388 89),Z5808,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2159 u10 10),Z6969,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2985,Z7852,Z2985,Z2985⟩⟩,⟨⟨(R u9 Z637 9),Z5007,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1607 96),Z6074,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2312,Z7143,Z2312,Z2312⟩,Z3139⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5290,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1818,(R (R Z6404 u21 21) u85 85),Z1818,Z1818⟩,⟨(R u48 Z2462 48),Z7408,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3392⟩⟩,⟨⟨⟨Z267,Z3712,Z267,Z267⟩,⟨(R u119 Z1194 119),Z5668,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u119 Z2015 119),Z6791,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u54 Z2750 54),(R (R Z7645 u21 21) u85 85),(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z403,Z4512,Z403,Z403⟩,⟨(R u96 Z1445 96),Z5848,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2183,(R Z7058 u75 75),Z2183,Z2183⟩,Z3015⟩,⟨⟨Z671,Z5133,Z671,Z671⟩,⟨(R u96 Z1651 96),(R (R Z6123 u21 21) u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2338,(R Z7298 u75 75),Z2338,Z2338⟩,(R Z3206 u118 118)⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5363,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1852,(R (R Z6472 u21 21) u85 85),Z1852,Z1852⟩,⟨(R u112 Z2485 112),(R (R Z7432 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3454⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34430 ok34430)
