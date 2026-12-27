import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s14809 : Store4 := (node (node (node (node (node (lf 1122313) (lf 1564849) (lf 3506485) (lf 6272631660065350516762)) (node (lf 6107160603) (lf 12544308438262711230546) (lf 3416479) (lf 1098968476817080356)) (node (lf 11678351531) (lf 1826977) (lf 1107978974740693025) (lf 134148203823172)) (node (lf 3825655849) (lf 140204713140411) (lf 747674509460684812) (lf 3825655849))) (node (node (lf 112710479126669) (lf 48933166948361) (lf 3457353) (lf 765696603612069914)) (node (lf 1302559) (lf 8120901657) (lf 14227996756) (lf 765703201621360678)) (node (lf 6936768500368374268044) (lf 2064588) (lf 9076491713382424199176) (lf 135247849734218)) (node (lf 1531963) (lf 9445881521099733975230) (lf 76971317477388) (lf 1531963))) (node (node (lf 97316511015053) (lf 14027432077) (lf 3539287) (lf 1125984577425817626)) (node (lf 1351717) (lf 67626072629275) (lf 8043744273325080887326) (lf 1098969576328740902)) (node (lf 11879702701) (lf 8255332435) (lf 9224137723566407106568) (lf 11879702701)) (node (lf 4094124085) (lf 3293449) (lf 9002749776382260445198) (lf 4094124085))) (node (node (lf 14429905055) (lf 14027448465) (lf 3178869) (lf 9076545771971115532324)) (node (lf 12215238823) (lf 6376087631) (lf 1125990074983677985) (lf 1107978974740922410)) (node (lf 1548469) (lf 13798705064518622036022) (lf 639588117866725388) (lf 1548469)) (node (lf 4228341807) (lf 3309861) (lf 1098956382189158414) (lf 4228341807)))) (node (node (node (lf 1188989886728962057) (lf 9445588753034933305504) (lf 3408193) (lf 738675006787321882)) (node (lf 119857371906203) (lf 1761367) (lf 116557896908816) (lf 1098968476817113124)) (node (lf 24741897609229) (lf 2105553) (lf 6272523563778688778248) (lf 137447141425220)) (node (lf 8120639541) (lf 139654822838458) (lf 765688907164893196) (lf 8120639541))) (node (node (lf 112161730035853) (lf 14564270217) (lf 3260747) (lf 9076563780872066908186)) (node (lf 122606218076303) (lf 16711885013) (lf 5756068777307456864272) (lf 91264163282982)) (node (lf 97318524510351) (lf 2080974) (lf 738665111182671880) (lf 1108019656671526994)) (node (lf 12685107355) (lf 2105599) (lf 6051225688587089690638) (lf 12685107355))) (node (node (lf 97316510998665) (lf 44535523139655) (lf 3473761) (lf 1098962979259039770)) (node (lf 160532187676709) (lf 137453719216282) (lf 74775448289288) (lf 1107976775717765158)) (node (lf 11879686289) (lf 13724936103172250681428) (lf 1107960283043233800) (lf 11879686289)) (node (lf 8389107741) (lf 3293453) (lf 747675608167006222) (lf 8389107741))) (node (node (lf 14362787998) (lf 63228026200147) (lf 3252619) (lf 765702101572861988)) (node (lf 11342766217) (lf 14967070927) (lf 141298384797734) (lf 1107978974740955178)) (node (lf 2007221) (lf 139654554370230) (lf 9076491715581447454732) (lf 2007221)) (node (lf 12819325087) (lf 3227943) (lf 78070829072398) (lf 12819325087)))) (node (node (node (lf 109962438246537) (lf 178126521466949) (lf 3227973) (lf 6272640667264605274138)) (node (lf 10478164998020239958042) (lf 12618104422856315822162) (lf 94568200896536) (lf 1107975676206137380)) (node (lf 95119232770189) (lf 2031816) (lf 639585918440816648) (lf 134148203823174)) (node (lf 12416639129) (lf 16980599029) (lf 9224137725765430362124) (lf 12416639129))) (node (node (lf 96217938927759) (lf 1486246156383649867) (lf 3195219) (lf 84667898822682)) (node (lf 270367) (lf 1794139) (lf 7822104113566684741648) (lf 1107976775717650470)) (node (lf 12819226795) (lf 17047339182) (lf 747672309900558344) (lf 12819226795)) (node (lf 12819325099) (lf 3252619) (lf 693632413443768334) (lf 12819325099))) (node (node (lf 679963) (lf 14966972559) (lf 3228003) (lf 9224470999834437779482)) (node (lf 12081004709) (lf 8389369885) (lf 747682203089248282) (lf 9224480013630762303526)) (node (lf 1491124) (lf 136905641074869) (lf 74772294221832) (lf 1491124)) (node (lf 16980091067) (lf 3424537) (lf 9076545759876487626766) (lf 16980091067))) (node (node (lf 1515673) (lf 6107619411) (lf 3449251) (lf 9224137738959569895460)) (node (lf 6789194545579406164104) (lf 14967038111) (lf 1107976776456257574) (lf 1125993373518938154)) (node (lf 16577405111) (lf 16712130777) (lf 738667310205927436) (lf 16577405111)) (node (lf 17114325175) (lf 3424553) (lf 1125977980356083726) (lf 17114325175)))) (node (node (node (lf 42334217707533) (lf 179226167328839) (lf 3211591) (lf 747682206042079258)) (node (lf 103914386186381) (lf 5973401673) (lf 119858042454056) (lf 9224480012531250675748)) (node (lf 11879686285) (lf 16644636840) (lf 693629113969360904) (lf 137447141425222)) (node (lf 16711622837) (lf 17114816759) (lf 1125976880844406796) (lf 16711622837))) (node (node (lf 113261375897743) (lf 44535388921925) (lf 3391829) (lf 84667361968154)) (node (lf 1319071) (lf 67626341195851) (lf 7822131139562495524888) (lf 1098969576328708134)) (node (lf 3288719405) (lf 8255348851) (lf 765686708007419912) (lf 3288719405)) (node (lf 12550758555) (lf 3514795) (lf 738668408778031118) (lf 12550758555))) (node (node (lf 14228357272) (lf 5436448841) (lf 3285391) (lf 747687702794911780)) (node (lf 161631833489447) (lf 14832804045) (lf 1107970178647597082) (lf 1107978974740906026)) (node (lf 1387172460931514421) (lf 2023543) (lf 1125974681821265928) (lf 1387172460931514421)) (node (lf 12684992669) (lf 3359007) (lf 9002776797980024717326) (lf 12684992669))) (node (node (lf 1269787) (lf 1744981) (lf 3244411) (lf 1107975676206022692)) (node (lf 1342130966965354539) (lf 106390194915959185433296928) (lf 93467146010666) (lf 5503500356)) (node (lf 1499303) (lf 2056315) (lf 6272640659568023879692) (lf 1499303)) (node (lf 499769) (lf 3309867) (lf 9076897040647423164430) (lf 499769))))) (node (node (node (node (lf 1188972293469110281) (lf 1548473) (lf 3522871) (lf 738675005847797786)) (node (lf 102815008792731) (lf 16443449557) (lf 3506557) (lf 1107975676206039076)) (node (lf 12483657899) (lf 1777873) (lf 1125993373518610465) (lf 137447141359684)) (node (lf 3825655833) (lf 139654890217690) (lf 9002758782482003574796) (lf 3825655833))) (node (node (lf 94568470151309) (lf 12101460473106039095304) (lf 3162443) (lf 765696603746287642)) (node (lf 10551960982613844549658) (lf 14564384969) (lf 119861129461846) (lf 9002776811174164250662)) (node (lf 1433647) (lf 2064556) (lf 9224065665972369047560) (lf 137447141425226)) (node (lf 67624193450027) (lf 1056893) (lf 1098955282677645324) (lf 67624193450027))) (node (node (lf 97316511015049) (lf 14832738445) (lf 3318163) (lf 84667898871834)) (node (lf 29140078370853) (lf 138003676356763) (lf 981902374027870294) (lf 1107976775717699622)) (node (lf 11879702697) (lf 2007157) (lf 74771488866312) (lf 11879702697)) (node (lf 4094124077) (lf 3326217) (lf 9224110705267177717774) (lf 4094124077))) (node (node (lf 12215107736) (lf 14027432137) (lf 3277173) (lf 9224119724561060380708)) (node (lf 1384489) (lf 6376054863) (lf 1125990075454144548) (lf 1125993373518839850)) (node (lf 16443220149) (lf 13798732086116386258998) (lf 6125012663782550487052) (lf 16443220149)) (node (lf 4228309039) (lf 3326245) (lf 1107963581578117134) (lf 4228309039)))) (node (node (node (lf 110512261243017) (lf 46734412161093) (lf 3440961) (lf 9002749782979330211866)) (node (lf 119859250954395) (lf 65426915254355) (lf 117657408552976) (lf 1107975676206071844)) (node (lf 11068316686594672459788) (lf 9445732885817342951584) (lf 630578719186059272) (lf 1126034055449444420)) (node (lf 8120639513) (lf 2072701) (lf 765688907433328652) (lf 8120639513))) (node (node (lf 1171471) (lf 118761216090248) (lf 3293515) (lf 9224137733462011756570)) (node (lf 12819095695) (lf 14564368537) (lf 6346364587667236257808) (lf 91264431718438)) (node (lf 11879702699) (lf 2080942) (lf 6272640657369000624136) (lf 1126034055449444434)) (node (lf 16845873339) (lf 2105597) (lf 6125012664882062114830) (lf 16845873339))) (node (node (lf 114910844559497) (lf 52232104534087) (lf 3514795) (lf 1107970178647998490)) (node (lf 99517413531813) (lf 137453853434010) (lf 765690004797399054) (lf 1125991174495682598)) (node (lf 11879653521) (lf 13724918087124272185396) (lf 1125974681821151240) (lf 11879653521)) (node (lf 12685107381) (lf 3326221) (lf 747675608435441678) (lf 12685107381))) (node (node (lf 1253401) (lf 6107603027) (lf 3277175) (lf 765702102109732900)) (node (lf 11342749833) (lf 17114587355) (lf 91264968343585) (lf 1125993373518872618)) (node (lf 1499191) (lf 2039929) (lf 6125057699778824273932) (lf 1499191)) (node (lf 17114325179) (lf 3260711) (lf 1098956382189174798) (lf 17114325179)))) (node (node (node (lf 109962438312073) (lf 47834058006599) (lf 3293509) (lf 747682205102555162)) (node (lf 10537361549) (lf 16577716439) (lf 95667712540696) (lf 1125990074984054820)) (node (lf 12684992683) (lf 2031784) (lf 639585918843469832) (lf 137447141359686)) (node (lf 16711622839) (lf 16980599005) (lf 76970512121868) (lf 16711622839))) (node (node (lf 95668115996815) (lf 1486246157188956235) (lf 3277139) (lf 1098962979258925082)) (node (lf 270365) (lf 51133398278219) (lf 5829873772398985314328) (lf 1125991174495567910)) (node (lf 11745452175) (lf 202318730371152) (lf 747672310437429256) (lf 11745452175)) (node (lf 12819325083) (lf 3318163) (lf 9002704740385986658318) (lf 12819325083))) (node (node (lf 12147990681) (lf 122059751022734) (lf 3260771) (lf 9224480007033692536858)) (node (lf 1368103) (lf 14832853205) (lf 765696601867165722) (lf 93463186538538)) (node (lf 1523892) (lf 138555110105268) (lf 1125974681821200392) (lf 1523892)) (node (lf 12685058221) (lf 3490073) (lf 9224119712466432475150) (lf 12685058221))) (node (node (lf 1777817) (lf 7718232147) (lf 3506553) (lf 90164651655204)) (node (lf 1400875) (lf 17114587343) (lf 93463052107809) (lf 9224471008630530801706)) (node (lf 12416639143) (lf 16712130745) (lf 9002749775282748817420) (lf 12416639143)) (node (lf 12819226783) (lf 3162411) (lf 1098956382189273102) (lf 12819226783)))) (node (node (node (lf 1207006484530069517) (lf 1646665) (lf 3260743) (lf 9002758790178584969242)) (node (lf 12684861581) (lf 5973401625) (lf 119858310889516) (lf 765703200681836582)) (node (lf 12684992677) (lf 8255266891) (lf 693629114103578632) (lf 1126034055449444422)) (node (lf 12416524441) (lf 17114816735) (lf 76970780573708) (lf 12416524441))) (node (node (lf 1187857) (lf 51132458688581) (lf 3490133) (lf 84667898839066)) (node (lf 1319069) (lf 67626072694859) (lf 9150296712871999160344) (lf 1107976775717666854)) (node (lf 3288719401) (lf 7852679251) (lf 765686708141637640) (lf 3288719401)) (node (lf 16845856939) (lf 3547567) (lf 738668408912248846) (lf 16845856939))) (node (node (lf 14228553880) (lf 7583965201) (lf 3375473) (lf 747687703063347236)) (node (lf 161631833538599) (lf 16980353237) (lf 1107970179386490906) (lf 1125993373518823466)) (node (lf 12416622757) (lf 65428660084791) (lf 9224470989938833129480) (lf 12416622757)) (node (lf 16980091053) (lf 3178789) (lf 9224137726864941989902) (lf 16980091053))) (node (node (lf 6107144219) (lf 64327403610195) (lf 3277179) (lf 1125990074983940132)) (node (lf 1342130966965370923) (lf 1827037) (lf 93463991631905) (lf 135247849635908)) (node (lf 16577388711) (lf 114248065300118170422165562) (lf 747674508521160716) (lf 16577388711)) (node (lf 96718788214909369626001440) (lf 3326251) (lf 9224470993237368012814) (lf 96718788214909369626001440))))) (node (node (node (node (lf 1188989885655154697) (lf 1548465) (lf 3350935) (lf 738675005982015514)) (node (lf 120409073885339) (lf 16443482325) (lf 3383707) (lf 1125990074983956516)) (node (lf 12483674283) (lf 2105561) (lf 17247551556) (lf 134148203888708)) (node (lf 3825639465) (lf 139654890217658) (lf 9076545758776975998988) (lf 3825639465))) (node (node (lf 112160656195725) (lf 12101460473106039078920) (lf 3195211) (lf 765696604551594010)) (node (lf 10671579279) (lf 16711885015) (lf 14362214486) (lf 9076563787469136674854)) (node (lf 25841409253391) (lf 1671340) (lf 6272631650169745866760) (lf 1126034055449444426)) (node (lf 67623924883483) (lf 1056889) (lf 1125976880844521484) (lf 67623924883483))) (node (node (lf 114908697059465) (lf 120960239378572) (lf 3408225) (lf 1098962979258974234)) (node (lf 160531650773029) (lf 137453853442267) (lf 765686706262515720) (lf 1125991174495617062)) (node (lf 11879702673) (lf 64329148440629) (lf 74771757301768) (lf 11879702673)) (node (lf 4094074925) (lf 3178765) (lf 6272640660667535507470) (lf 4094074925))) (node (node (lf 14362591384) (lf 14027399313) (lf 3309941) (lf 765702101170208804)) (node (lf 22542605918217) (lf 6375989279) (lf 91264028819489) (lf 93463991894058)) (node (lf 1482917) (lf 140204444672183) (lf 693631313126834188) (lf 1482917)) (node (lf 12819325111) (lf 3162407) (lf 1125977980356034574) (lf 12819325111)))) (node (node (node (lf 92369178460297) (lf 178125984563269) (lf 3178821) (lf 9076536759274302636058)) (node (lf 119859250970779) (lf 65427317907539) (lf 85772107743256) (lf 1125990074983989284)) (node (lf 97318390292621) (lf 942187) (lf 630578720125583368) (lf 1126035154961088580)) (node (lf 12416639157) (lf 14020102025499227422780) (lf 765688907970199564) (lf 12416639157))) (node (node (lf 43433863553039) (lf 50033081294923) (lf 3457357) (lf 84667093516314)) (node (lf 8191210140627843104910) (lf 16711885001) (lf 6420151563962208682000) (lf 91264968589350)) (node (lf 11879702671) (lf 1687726) (lf 747672309497905160) (lf 1126035154961088594)) (node (lf 138001394393259) (lf 2105593) (lf 693632412504244238) (lf 138001394393259))) (node (node (lf 7674638256168252850316) (lf 43435743043599) (lf 3162467) (lf 1125984577425915930)) (node (lf 11544101029) (lf 6241869853) (lf 78069889245198) (lf 9076897053841562697766)) (node (lf 12550856885) (lf 13724936101522781667380) (lf 74771757318152) (lf 12550856885)) (node (lf 12685107373) (lf 3293455) (lf 747675608972312590) (lf 12685107373))) (node (node (lf 1261056277933719577) (lf 7718215763) (lf 3342711) (lf 9002776810074652622884)) (node (lf 11879653513) (lf 14967038159) (lf 91268122820646) (lf 1098971775352061994)) (node (lf 1396180759832100919) (lf 13872528070710259286072) (lf 6272631652368769122316) (lf 1396180759832100919)) (node (lf 12819292335) (lf 3309863) (lf 78070829105166) (lf 12819292335)))) (node (node (node (lf 900812294652559497) (lf 179225630408775) (lf 3342661) (lf 747682205236772890)) (node (lf 12684861595) (lf 135254830153943) (lf 102264782405656) (lf 9076897052742051069988)) (node (lf 11611234445) (lf 1638568) (lf 6125012661583527231496) (lf 134148203888710)) (node (lf 12416622761) (lf 9445872513900345000124) (lf 76970780557324) (lf 12416622761))) (node (node (lf 113260302041231) (lf 1486246157188972619) (lf 3293523) (lf 1107970178647883802)) (node (lf 270361) (lf 67626206978123) (lf 7895909108658213191704) (lf 91264431734822)) (node (lf 12819226767) (lf 1657395039200477232) (lf 9076545756577952743432) (lf 12819226767)) (node (lf 16845889723) (lf 3350935) (lf 9224065669270903930894) (lf 16845889723))) (node (node (lf 14295670941) (lf 5436465225) (lf 3309923) (lf 6272640672762163413028)) (node (lf 30239724216359) (lf 14832853197) (lf 84667093229594) (lf 93463454973994)) (node (lf 1523894) (lf 136355885252788) (lf 1098953083654389768) (lf 1523894)) (node (lf 12685058205) (lf 3522841) (lf 765690006944956430) (lf 12685058205))) (node (node (lf 12416393353) (lf 7718264915) (lf 3187075) (lf 90164920090660)) (node (lf 32438747504683) (lf 14966972575) (lf 93463186325537) (lf 9224480015829785559082)) (node (lf 1564855) (lf 16712114393) (lf 9076536751577721241612) (lf 1564855)) (node (lf 17114325167) (lf 3195179) (lf 1107963581578231822) (lf 17114325167)))) (node (node (node (lf 1207006484530167821) (lf 48933166964805) (lf 3293511) (lf 9076545766473557393434)) (node (lf 14832345229) (lf 5973385289) (lf 119858847760436) (lf 765703200816054310)) (node (lf 11611185293) (lf 8255266859) (lf 693629114372014088) (lf 1126035154961088582)) (node (lf 16711622825) (lf 17114816703) (lf 76971317444620) (lf 16711622825))) (node (node (lf 82209907429036952849072136) (lf 42336231399437) (lf 3539285) (lf 1098962979258941466)) (node (lf 1319065) (lf 50033349713947) (lf 9297870665461944008728) (lf 1125991174495584294)) (node (lf 3288703017) (lf 8255365235) (lf 765686708410073096) (lf 3288703017)) (node (lf 16845856923) (lf 3178761) (lf 738668409180684302) (lf 16845856923))) (node (node (lf 14228553884) (lf 14027448525) (lf 3482023) (lf 747687703600218148)) (node (lf 100617059377319) (lf 14832803997) (lf 1157516374705487908) (lf 93463454990378)) (node (lf 1515701) (lf 13798732086666477846614) (lf 6051171644292049518604) (lf 1515701)) (node (lf 16980091037) (lf 3195173) (lf 78070292185102) (lf 16980091037))) (node (node (lf 50031738724379) (lf 64327672045651) (lf 3342715) (lf 90164920107044)) (node (lf 102266259734699) (lf 1827033) (lf 93467146076202) (lf 137447141326916)) (node (lf 2023607) (lf 114248139087094465260372026) (lf 747674508655378444) (lf 2023607)) (node (lf 1564861) (lf 3391789) (lf 9224480000436622770190) (lf 1564861))))) (node (node (node (node (lf 1188989886728896521) (lf 1515697) (lf 3375425) (lf 738675006250450970)) (node (lf 102265185861787) (lf 134155184308437) (lf 83572547584016) (lf 90165457010724)) (node (lf 1417261) (lf 1777825) (lf 5682227753418909384712) (lf 135247849734212)) (node (lf 3825639449) (lf 138555311210682) (lf 9224119711366920847372) (lf 3825639449))) (node (node (lf 112161729937549) (lf 14027399305) (lf 3244363) (lf 9002776804577094483994)) (node (lf 14966579355) (lf 14564368585) (lf 136354072559706) (lf 9224137740059081523238)) (node (lf 11142112670088899641358) (lf 16913105068) (lf 738665110645800968) (lf 1126035154961088586)) (node (lf 12685107371) (lf 1056881) (lf 9224470992137856385036) (lf 12685107371))) (node (node (lf 114910844559503) (lf 1695823) (lf 3440993) (lf 1107970178647932954)) (node (lf 160532187643941) (lf 122060556427418) (lf 74771354361864) (lf 1098969576328806438)) (node (lf 11879686313) (lf 68727597867061) (lf 74772294172680) (lf 11879686313)) (node (lf 8389107765) (lf 3244301) (lf 747675608032788494) (lf 8389107765))) (node (node (lf 14362787992) (lf 5839167571) (lf 3211639) (lf 765702101304426532)) (node (lf 10920724719606218145800) (lf 14967070935) (lf 91268122705958) (lf 1098971775351996458)) (node (lf 16443154597) (lf 139654621749462) (lf 693631313932140556) (lf 16443154597)) (node (lf 12819325103) (lf 3211559) (lf 78070292201486) (lf 12819325103)))) (node (node (node (lf 109961364504713) (lf 178126521434181) (lf 3195205) (lf 9224110711864247484442)) (node (lf 1286173) (lf 65426781003847) (lf 86871619387416) (lf 1098968476817178660)) (node (lf 11879686315) (lf 23757471850) (lf 9224002615577585745928) (lf 5503533126)) (node (lf 12416639145) (lf 14020102025498824769596) (lf 9002776796880513089548) (lf 12416639145))) (node (node (lf 1216014783430770703) (lf 58829979623499) (lf 3162451) (lf 84667361951770)) (node (lf 1318945) (lf 16711884953) (lf 6862873421732043227152) (lf 1098969576328691750)) (node (lf 105015105904783) (lf 17047339182) (lf 747672309632122888) (lf 9224480056511715786868)) (node (lf 138001394393243) (lf 3187075) (lf 693632412638461966) (lf 138001394393243))) (node (node (lf 7674638256168252833928) (lf 14027448463) (lf 3195235) (lf 9076897047244492931098)) (node (lf 12080971941) (lf 6241820749) (lf 78073983172622) (lf 9224471006431507546150)) (node (lf 12483739828) (lf 139104933028053) (lf 74772294189064) (lf 12483739828)) (node (lf 12685107357) (lf 3490065) (lf 9002758783581515202574) (lf 12685107357))) (node (node (lf 1253513) (lf 63228026216531) (lf 3424633) (lf 9076563786369625047076)) (node (lf 12416524425) (lf 17114587351) (lf 1107976775717404705) (lf 1107978974741020714)) (node (lf 1515703) (lf 16712130805) (lf 738667309400621068) (lf 1515703)) (node (lf 12819292319) (lf 3326247) (lf 1098956382189207566) (lf 12819292319)))) (node (node (node (lf 1155085) (lf 179226167279687) (lf 3162439) (lf 747682205505208346)) (node (lf 14832345243) (lf 5973401685) (lf 119856968712216) (lf 9224471005331995918372)) (node (lf 11879686309) (lf 16644636840) (lf 6272586614173472079880) (lf 135247849734214)) (node (lf 12416622745) (lf 2089087) (lf 76971317428236) (lf 12416622745))) (node (node (lf 113261375783055) (lf 1679437) (lf 3342675) (lf 1125984577425801242)) (node (lf 270353) (lf 52232909905995) (lf 6641539518842936737816) (lf 91264968605734)) (node (lf 7010555477762724118670) (lf 7986913395) (lf 9224119709167897591816) (lf 7010555477762724118670)) (node (lf 138001528610971) (lf 3449251) (lf 6272631653468280750094) (lf 138001528610971))) (node (node (lf 12080873624) (lf 5436465169) (lf 3342691) (lf 747687702660694052)) (node (lf 161631296618535) (lf 14832853149) (lf 84671052955674) (lf 93463991844906)) (node (lf 1482805) (lf 138554908508340) (lf 1107960283043348488) (lf 1482805)) (node (lf 16980091061) (lf 3490077) (lf 765690007481827342) (lf 16980091061))) (node (node (lf 12416393353) (lf 12470512453668972429395) (lf 3219847) (lf 90165456961572)) (node (lf 1342130966160048171) (lf 17114587295) (lf 93463454760993) (lf 4966629444)) (node (lf 16577454263) (lf 9445854497302812229816) (lf 9224110704167666089996) (lf 16577454263)) (node (lf 17114325151) (lf 3244331) (lf 1125977980356149262) (lf 17114325151)))) (node (node (node (lf 95118293082253) (lf 40136939708425) (lf 3342663) (lf 9224119719063502241818)) (node (lf 8117414157133615939724) (lf 5973385241) (lf 117661971955796) (lf 765703201084489766)) (node (lf 12684992653) (lf 7181262891) (lf 693629114908885000) (lf 134148203888714)) (node (lf 16711622809) (lf 17114783935) (lf 1125976880844423180) (lf 16711622809))) (node (node (lf 79724190736521) (lf 12249052440094493409292) (lf 3490135) (lf 1107970178647900186)) (node (lf 1319057) (lf 67626072694811) (lf 7896161310237346398232) (lf 91264968638502)) (node (lf 7583703057) (lf 7986896979) (lf 765686708946944008) (lf 7583703057)) (node (lf 9224227824150619963546) (lf 3211529) (lf 738668409717555214) (lf 9224227824150619963546))) (node (node (lf 12282224793) (lf 14027448521) (lf 3506545) (lf 9002758795676143108132)) (node (lf 12215189671) (lf 16980353229) (lf 141298250596388) (lf 93463991861290)) (node (lf 16443187381) (lf 13798732086666477846582) (lf 639588117464072204) (lf 16443187381)) (node (lf 4228341815) (lf 3227941) (lf 78070829056014) (lf 4228341815))) (node (node (lf 3959676955) (lf 64327135158341) (lf 3391869) (lf 90165456977956)) (node (lf 102266259734699) (lf 1827025) (lf 1098971775351734305) (lf 5503533124)) (node (lf 3825655861) (lf 140204713140443) (lf 747674508923813900) (lf 3825655861)) (node (lf 1564857) (lf 3359023) (lf 6125057707475405668378) (lf 1564857))))))
set_option maxRecDepth 524288 in
private def p14809 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13c0a281008f0b026c02b47778202079c081422b865a07d419441d38456074a0d7c22b035d1dc6115878482b708ac0ad44bd845612f2185c22b0615082611582088ebf043c08043b187620322232c21107ae1192206c40d041d1cde12382148a0b00fc00744e985760eca26fc33d061d13763ad80c6890b08f439b445f812600a21e9c20b04ed0eb6072845e875709343b34309848e1d9a066c11101990c16222844c845708ac10d83ad062108ae3b88123075a0eac184830506260c440718485045603ac1e987770646091c11b810709d21df426e875f09bd13a624285050ebe13a2402c337061d1e36123878c900709fc16847698ed2035a400c16b02ae05423ffc31d01ed1ff607187fb820e03121fdc3fb01f51fe611b820c8fef0cec13f82768feb045408047f3820e0fce1f980f88fe309e4168c2d1041d1fbe18f87368fdb104c06247678ece08c23f5c08f00ad072608481c88fd3120410a47e785ba073c04f41f383e602b23f2c21b06291f8e01c80350fc30514027436186d60d823efc28f0431074e0e9814104111f7613f834c8fb701bc02d47d9849a08c23ebc28f042d1f560b381508fa7064c1bb43b187620f7a3a1c1250e861db23e8c0ef06ed1f3e21082f88f9b010401b47cb8eb61f023a6c73d061e109c1eb874c8f9309ac10847c78082008a04cc099010d1f161e4801c889706f422547c380a218121b1c39706c50f2e1e584148f830394062474383421d0a3b9c73d0e7e1dcc07d47bf824a036a3dec741042d1eee02886128f7301bc00947b78e7a049439f80f68f4b03941f347738f4a1e2a3a6c21104d608ca3a3c12501ed11de126874d046111d60528032836f06ac0a941af835e06dc1044473855e016a238c21f042d11be0b4845487e70fcc06244698e8e08c2231c1790ec11186028861488bb05ac1b0445980a217fa22ac1bd02a5112e049808a86bb0e5c1ae444381f20684221444982ae054a221c15302ae032221fc24d04310e9e049805c82b7074c0ad40918166024211fc2cf047d0db61d2836c86670e9c199406d816a01b21c6c3a307191016225843e879710141e543c3880a0f0a1e4c44307910f0622183c0885b1174216444788b2118a1e3c469078d0efe23b83be888b11d4230430f88aa0c3a17cc44905f1102e22382f8817f111417c40a38162028a01ec0b70079013605f804c87e302fc2394335874e0cd21d4c2a70ee502ee131846e809f02fc027409f8176027a1d0c31f04650dde1d68376815b02e4056439587520e820fdc3ab0729039e07381fb081611c41f84407880e07ea3c0c0a500691dfe01f80268e9f0c6c14782bb0e9d12163bf878087ff12141ff47b588320f720e4c1c901891136226830e8f6706e408247b1822a040a3d7c74b04691eb60dc81548ef31de410a47ab814a02323d4c27f041d1e9e02a808a879b110c1e647a582d61e4a235c45908d511ee22c847a8f4705940a947a182ca05421edc0c903930c3c0e483da8f3f06e423e479d85a208423cdc31b058208d23ccc23d04211e5e20e82188f2b0294034447d82fa05521fdc3fb06fa101423e445388a60c3a3aec75d01b11e4e0d081548f23029401c478f848e08d23c6c76301b51e2e3ae80da88af115c187444f889e0c3a3c4c289043101360a4804c8f0f05d40aa81e900c51e1613182d5061511ce132804c82b708240ad8120847f082c12c823e88bf0fbc06c445b82ca1e121e7c45f08960f3a21dc16902a50f4623883d08807102c0fd43d387520ca21dcc0b508e60ee41e943d9877210ea1ddc3bb08050f1622d848507b10ebe21183af078a0072233c47708cd1e160bc81508f0701bc0334781875a0c24182822b06210f4e1e9806c881b1034063477f875a03a418947418e820c3a1fbc30f03420fda39bc30f0e6e08c23bec20d081a0312210c45d08411dee10b8779841e12063a28416866b04fc12d833488ff120423f473b8e7603e2241c211082a0f8c06444138ed20362206c3e107af110c20943d587760f521c7c20d05a30c3c20681c988ea1132048c2d1039202441eb83b909060e3a3b0c1bd02a91d4e11e8752877b11d41de43ef87de1d8410b477787560c823bac3a905e60c2a3b9c26304551dc61d4832a897b02ec0e781e5041111be16c8244881310240fd43b7876e11ba1fec48107f910e6240843885fb0bf412944bb8d260af43464347897a0d1c25d40cb828e074c06581208ea31d4407c476f849a1be21f3c30f07ce035a23cc1bb020911462348478883b110c20e43f788a20ec61d883f68edb049407d476b81ae031c3b4c75b07c90ed61da83fa8ecf1d2c10a4765876a0fba3b1c3ef04321d861da841e8ebf0eb418883130436038c10a80d7083a110c1f647558eaa0c3a213c469084d0f8e1da83e287e71d6c1f94435888610d2219c45908651d7618783e787ce11dc227475b88ea0f6a1d9c3b304651cde39b84268eb300fc01b4757820e0c8a3aac455085608d23a9c2330e8f1d1c106475187f210ae221842a876710ac18783b308a91d0e3a181548e9f08d43a6c2190e9710642124749846608443a3c4230e8b11d4206474382d6036a3a0c44f083311dc20c43f787ee03e239cc30f0e7203ea39fc46907ed1cd639a80fa8e7b1144187473b861e1ce61fb873788d2114239ac0db0e670fd4398c47707cd) (ReplayFast.packedGroup 6 0x2d405b804b029a07bc057818d0412076402a8120803f008405a80b7090e007c06781cf0061007e06781cf040a020c010804b01e602d400f80dd02cd007e010801f07e100c604180210162012c05a803102cd033e05881730106008400f81ef009602d4057824304121254067814503b3050c00641738042007c05882070406063c1f880a5116d059e0678494824312b425580f5095d020e010801f016207bc02580f3015e076402a8207100e0482010c05f0161007e058805f016a02dc00f803f090d007e05881ef015e020c00f80490042059c10481dd064d059e02580f30162020c0248167003e07bc05a8495019e05cc09b40cf892203d42494083816207bc02580f3016a02bc05b80cf001a12ac06e84ad01ea12bc0418777015a0bd4197426583da21ea0c9c149024105060a2832e819f00340c78054809701bc05a80b7016207bc02580cf0f6204140818113028202bc104818f090e00c413240cf809602c403780af019e044c08a810f1076064c121c0830fce016a0c9c06f016a02cc24640cf809601bc05a80b30202033c2468167897a064c0c78312819f02d405b8145090d02c605a806f0162123a025c06f009613ec05a80b100a2134c0b4805702a6020c247406182ce033a02ac1d90412051c436404b89fe13ec025827f09e5012e27d80b5016602c40be85010486012c03782dd00c212e402a84b285bb02d405984f5051e12d402a84be848701bc05a80b3016e003c25484b1054e0b74143404b82fa05d40b784ff09f602bc037805b00ae090c16e87850412027c025814b08aa004c0fd82a70fa60c2c05383468f0b025402884d284871e14121486d8292003225bc06f00ad0d1e05a80b1068e12da41dc18d10d911e60c6887310de11e2163c39110760e1417582d3058d22fe0b888bd82ba054245dc15102a6063c25e48b987820f5c004820f00d609e402d426580de099245bc05700b60b7404f476b819e0542113c0e50ed5005602580ed044e0052455c13111550afe45b88b9057a0afc38148b98e120b0437f48b78c6e18c415d862e897712ec30786090576181a25dc4bb05820afc343488d911a1b2c30c82c10d7d223644682bf0576185a446c88d0c3d0da60be8368916b021c0f78154880f07040c2840681fb06e407e4473836206ec1ca40cf819e054a0edc3250642076c16d81fa86ab11cc1aa48b3847a08ca458c18d03260d4a457c093011122b609187b2905703ac41543ad843e0eb2008c03f00211ff604980868eff1ff43bf48ab825608221c1c391070503a607480de91531a2418f866c914f106439882151136035a43ac15710e9229613c83569147228c389831f0dc5228e18e831b0db922861c88320913f08dc013489d846e0c9a44dc0e30fc9226618f86be912f0e441ab489581c60362449c68706361a4a448c8910dca0c6c3784891863a0c7c391488f847a04243a8488d857a1b12377c6ef06820cfc37a488b8ca60cfc440488987160dea443c36f06a91016202840086cf0dbc1b34885858208ca390c723067a1c82441c21b0ff12206325833d0c991bbe377833d0de1090e02482088483090412147af807e00921ffc24d0f5e10fa093c3ff024d1d6609987f48e6f1cdc3ac43cb879600723c4c2470f11039e09d80e687e300341f880128fd3087c3f4487f807e008a3f4c7e9102521f610f821490f7051410448798b820cec2df424384860c2a2edc09300b117562ed85f1063a175243bc3c107c121d607180c690e706ec081487182fa1d82437c1ed03a5103610f840c813b090c04e802890db0794104486b85820eca434c4bd00ad047e08f81190411219e02885a890cb087c1074863850e0aac02b4861863e08d242fc3bd082e085a240c20f09021f5a42ec21f0ef5216e0dd8152903b03943e080d7020e20722d9c0510b6521660dc815290af01740a8815302e212f22edc31b063e176a42ac1bb0f61209e10f80e508190fee18e83fa8fbb0cec3ee4807831e209a027c04f100d02461d18090909b0a84426408d83720232429c31f04610bde0fb82f68597069c40842c985960bec164485182fa0542427c141026d03760a181ed01ba04da426c18b06d9212e123832c90930e641c4484786de0c421eac36f062501b61ea806c908b06a40a9484382120312027c149009d2106099810487630c341d8483f83b620f60a0812090770e441c3483983721e8a17bc2f7072920460978129041103460a9818d02a9033e0f280d11022033a41bc1b502ee055241ac399065120ce10d80e3062d1da607287690f811df610f80e50ef920c61b783528ea30e8418f8750905f041c06443d187a201b2416c195031a037a08ec11d01a120ae0b280ce84cb00340098265009920a60a881cb02a9209e0c680ce904b052c0a180369047050c189425385da094c181829490430a8c14a440b84be094a08dc2390476102a08bc11b022e08223bbc1f705ee02b2088c261009d0336088810102061ddc066481f85e6206e0f883948ee30b9c3b84817847a08320f9c2f103e5033608880cd102e206c068481d8246040240dc1cb0286082240cc3bf081e083a40bc111019a0654068481585e202b2409c21f04191dc61518770835b044c0d681029023063c406480f820a0404406c147039a0822405c2370421075e191832503ae202616f81fa900f)) (q (ReplayFast.packedGroup 6 0x5521a4c647048a18bc2598279069112ce40786390c860a3c3bd821b02de05a403787b90876015c07684bc848b12cc3178617108a19140be851d048a1e84303424582fa0394321815102ae091431c4845902212ce28e86170c8e18bc32184b30c8a213431c44b38966018430344b389662114322484d843e0e8a422c0e50c8609fc422815702a205ac06c83ed07ae219431c48458c8609fc4138638896718e4321828f096520fe072844f089a1cc43ad80d9106720040f547db88321f6a416c337100a113c20e87db8e62085c41980d88f6b11c43b1c7b503d512ce1d6816b101d0dc6229844f08d6106410c824706ba20d4306435d848e08a6188832906d60d72007c2ab054e003a054c37104520c4201ac0a9006908fe3b180d882f7084c11f8276816305ec058448182aa06ec3b0880f0c4d0d8e05287fc860b09fc182425f84be0d8a08bc325065a08ac099811708110b763b282dc87970f2c106437386e603bc189425b833e12ca0a3c14704b511fe147843e88870cdc19f8704825f0cdc3944129825204bc0e98733020510de02f8032885b119c1ee405980de01621dbc44d08ae1d6c3b2842c874b0cf418d8456874709fc240438d834e0db63af82088697036c123834a869b0ce418e844c8697048c3c8434982d21f6a117c1b9108107e60b08844838f09343a74189882a10dc3fb833b0f9208bc22b40ff85ea06ec0ba816f1032123408780fe82370e8c11c811b017e0edc23f81c706da07e40c4838d0699071e1a58349038e0e321d1c3a3074a0d220f3c109088507460f381d085cb065439940a385ca028a405c19502a10d5e1ab832704f2202a381c32d064a091c38141dd8046009408381dc903706c445f820890331254104815d0e5f05bc0a84703846e214a282c31d063e1c0a274c1a105622122247c1e900650d5613f848e858f0b1c1dc428385060d52036c29f00d90c1e18d84e885ff0bfc1834503836622d216dc2a905b513ee19d872e8713063c1c4430b85aa0c2a176c31f0d890a8617682ef0651062e0c582a08533017c0b240218532008227bc623051e189212ec25d06160d8c1c143b982d2225a150c84d05420ee223cc2f5012b11e442d4087812a06a404344f582be058c10444f386ca206a269c23d068d10f620a83e3081e1cc4216c0d91002031a1a7c0930045061e1c8832280db061c140806d08790b6e1a782db050d08fe167829d05f210b411f44cb8cd619b413f8664854b05e405842a385460a9418844c586821132058c15101620552070c27f0ef502c605880e1105a1cca24ac161036d05960498056800b001427d40b980de141205bc06f00c502d60b280b8800b0014279401f86361252002c4f5016a02dc00f84c5043e2064002826710bd007e02884d3003e01bc0318761014a140c27b84cb10770c6c1268494903302d405b821f10320012408c16910a1203e0b48150901b05a40b9c15302a206840b581728f130594428411d82ca0472395c7910f121e52394c72f0e560cf4394472f86820cfc39742fd85fa1c2c1a0870485fb0ce419d8708835f0c0c17e4099814a203410481af01312036096804100650c2e174825d06150ab61568376900f050c103820107dd07f61b7888705b60d4a09bc1fd040a04da10ac24d04291f8e0b4839105060d5a3eac31b10d51e3611e84688f0b05ac44a44138826031a3bac31b0de51dc6084873a860b0c141a5400781ae00b4003476f8ede177a3b5c15301a2074a3a3c76108f2216239ac399065511de0cd80f083eb07d41ca4409864220fc192438983ca0e220e8c1d104110f3e431805c866b0bac162403d866a0f3c01e43fd861a11da030c0610fa90abe18a83110286096e0ce8208833f0abc0cf8376807b096c01e410b88120ff408547338396079c10444e9868213a224ac3410929140619f87410fad13fe06d873303dd12fe1be80fb072e048c19844b9855a097c18544b5814a018a259c2a500cd0bc6178806289630294043413f8c8a192415d8650807b04fc01e41ed8f5a21640dc87b302ba040c0f681d280cb029403244af8576223a256c109019112ae03780648953222c1a088808407080c0ca88b6892b0aec3aa449380a21b7a248c0510cd5123e19d843f082e106c20c87450866113c108822f0fed02e605c876a80c302e4030426581720992246c0b9115511e605c847880ab02e402a424181720902066c0b90199047e05c811e859702e416541178172045a243c0b91021103605c877087df02e44074389817220320e9c0b903a506be05c81ae82b702e40ad436381721dd2185c0b90615082605c8208868f09fc3a4432f8ec206f40b5836307110c1e05487e2860308f41d042fb83420ec217ac1bb02a907ae07280c6817b0fbc06d40b9860e0c0405c80bd00ca07ac14a42df863e1cd216ec3b50e8505ce0b9876c848b09fc206424381ca035a0f5c0b9017a07aa111c31f07fd07be18f80f683d705f403141dd846e1d420eac74702e71ccc3df416782461e320a2c12501ad0486071831481bf07ac0df40cf847a1d22059c2ad0fa502c606f814301c102be0e881be813f0974025c24505be0c8a018c2bd05761902010c2130445007e03780b3016a123405881ef003e0754057818d041200c413281490096053401080b502cd020e05682fb013d00c601080b103aa) (q (ReplayFast.packedGroup 6 0xbc4146884707aa086c071843d04190bc641f82f10a3e21041b9824485f7004c145860901d202e417d828d089a0e863ad874506a205440a9816b02ee1d740df80e3039a06221a8c157105e075a17dc013051602ba146c64d06721922057c43b02d2203c4188177015d0a2e009828b01d20a3423c8620851b03ec316428b80260a2c146847901d20bec18f862306a20e64194832b048e1de424a847d043606d415742fb81d20d5c17d83a1067603ec31e43a1907e1cf4227873f0e621d0c07d845707c60c3c1eb863d0a3616bc13f87a90f3a086c11b823d0aca0dc63bf801085f7188c313833b05f50d5e1b78391058e0d4c0da80ca85f720fc17d851686a309e413f83b90c4d0bee45f817d07d61202146c0e9051a11e4300428d81f61812145c01301d218ec07d84790c4903ee18f839906520cac1238123114e0fd421280fb09d208d2105c16b05f5028e18a87d10621025607281c88043119c259401381d2025400980210c6e18d419e831b089e119c145862c804318c4009c09501d2004c010860d0c7e12a430e8653063613143a2883f0a420aec187842b116615a42298433089e1cc405180ef8fea045409180d701c60622051c65306360aec45984db09b212a4314837110c20e84327824b049205ec3d44021812a004c25480e90042187c446861506360a3c26f8435041500860518095002603a407782bb09520c6c2298333061e10ac459847b098a1d14010856505760c6c14681150f6218f404e81a7068e07ec44e43338636114c21982bb051e082e280827704160c1a146c565087605a408a81a111120d5a010c4a906360c3c21584530866113c23384c50e8a0aec1a8833300420a2e3a7828f0a0208e6123821b0451008626b84d50c4618f41d088610fee1ea411c823b051a0a2c3e7802086a312a418d883f06a20dc6407843b02d207940df81cf096d0d4618d830f0856114c21982bb0a36145c147850107a60e82077c0e90c8212a418b80b9051e0d4429183710ca203841aa821b0b6a0c5442080ef04890dc6407843b02d607940d38371075b0cb440f832a86e3048c157821b01790d4614783ad10021ed218bc28f089e140420c831686670c6c262875b106605e20d1c1330659028e04a8013059212a4074860f097618143a781c7051e09242d482470c1e0cb4194812302660e5c17b81f50c020a841fd84c30982068c19983c50145004e32580130c31062618a88830649004e04a80e9002605ac254864d06360d42009c189012a03a430484a90c9a0c6c1d283e30eca18ec00982f1861e10ac2d8824d0fb2121411b83708027207428f8155048a01d4077801300ce0bc441044f7846e08f41b8c56706c30454192435f80da00220cfc157117106260748095031218640b580b90952113c398819e86a30e942278765033f119c18241898c3203a440781890172182432686250c9220141a6844f08ae10ac3ad873108ce0ed4182819f0ffe03ec08381a103ae053a182c0db01b2048c071832b06260e5c1b5835e833f048c06a87fb0e05062619b833d0ca102e618d831f0c5502560cf83710172184c31a816b01d20c143198189063e02543104189867e113c233862d051e0d8441640b9817218740b580e9060a193c19d827f012a18a418f875d11360b4205cc0e9060a02540c4833f0c2a186c308828f04fe0e8c426831f06aa1e7410d85150b5608f405c856283130cfc0b58189063e113c233851d067e18f413f879d046e08f40ba816f0aca047c19241898c4613dc313884d0312038428b876504360d4406c451d851e12ce1b087da8713086c1a843718c9618640cf80e9060a0dc404a862486e3192419b816b063e1d7407180b2860b0ee41c882c703ca22c40c383210712047c05d831485eb068421d419f81d2067c31a864b05ea05440aa8629036a0c7c0ab80cb0c9e0cec182419f81d2067c30986150c320cfc2ff82f502a205543088157036a0c7c227845708320f8c165847f018e032406585150b56038c084861b0ac618bc1d1435181c61ee20cfc51d06e203a40cf862d051e0cfc17a815102aa18840da831f019618cc2598804862f086c233835d0431067e19f80e905ea05440aa8157034206d40658351051e1ed40cf831f0c2e0c3a0cfc28f0c4e145c1d1818904360f8c06380e3062e067c00943518c4618f418f830584fe0c14168836b04360c42065c3b902be0d440c38313023e032a1b8c6030c0a03a4147833f05ea180418f880f0c16038410d83708a3b18c4074851d0c1118be10d8010871b08dc1c642fb82a205540ab82fa8a3b18ec17a815102aa18940d081b5063e14743248337100a185e39c860788561cec09181070e0514760ab83b909ea09e41a88827062603b428f41e98f261ce20bcc0e50eb903a607480b103d103a632380e902f207a2074c0e90c5d07ce03181f300cd03a60f486430c72203c322884d01d21472259c41d0432091c280821b0966114a1c6c10706490b2e147847081670c540598312825304a40824245859606c41c641e9848a07a4317863902fa190c4088645117e0fae414806f0f061e1c144820901c203b43f24349809203b400641e98c5e190c1a486450c8e185c12286390746086c0f4816b0c860a3c19f87b901c6036411f83eb048e12ce235822883d31ee40a880b701de03b40b0820903d2) (ReplayFast.packedGroup 6 0x130e0f687c2898306e43d844bf83da12a2259c051096512de028868686db12341b644b383da00c2254c05101d105c63f0878082bf05c40af44a78fea15c2025c04b0649125e11e874c890308f41834477821203e2222c16b016d110e0478058887b1b9c18e872485af0b5416b87ae8337066c1f8415f82be0542219c83f0a15104e07d866485db0c7417641f5865a07d4194440d863e0c74393440b87d619a2203c7750dcd0fee204880906450fd611e87d480ff172c03f85bc87df0c7c18d86da87d70c7c18d867087cb0c6c37a43d3863e0c6c35343c5848e0e6a1d4c31f0a810e76123879a85cb08f41724333867e0cca101c1a71035066e0cd8202825f0d6409742e5863622120a1c14305c903ee06080fa87370c7425f438d8e8e0aca1c2c33b0d290e0619b868e86cf0a241b44227861a089a1afc73d089a1cfc3ad81e686af21c415940fb81f611543b0815702d205ac20980e3016705f40594305823e1f1c10442c7851205ac3ca427181261eba11dc44f0eaa10641388218844f1d340eac26d04ea1d2204cc76108aa06340ba809883571cc43ad881c81f711e407d40ff884a086c1448731037503ee1b380ff0566075436b86ff063e151c41f80fb0356110c38341d5856601fc1ab8381063e03ec0d582c701ca087c41f822702460cb4123887d03aa1fa43bc841704760d141de835e858f15542ab833708ae113c1f1876508ce0c1406ac16b02aa05440d0815701aa1ce20d5c2c707720e440c381b503560c841d48146870314fc1138123065a0cac123839d0fd2206411b823d040e0c9408f858c86af1b942a883570b42089c091832d0656091c1ce88190fd2010408c889e844f087c072822701ae055c45c83ec86af039408488430ed20f740918419065a091c43e40ff86ce0d5c23c82b30a9e1b7c18f80e507021c5407f871700fe0e0e41b8735025a20621c0c2c7030e06843f94367858601fa1abc2b30e1d0cc60968208823708dc08d42c380de1e1c40c80ed0086003208dc32d02360c92159c0510061094e144821b037507c610d87f100b507563b1887c83771ee43c28782835f0934092831f114e0fd421280f7071a214a0ccc39106ce0e0c423840d0641032e1dc839101760c8203fc07f006206f43b084550e8e034c0654137851e0d5206ec47f067e1d02065c0cb01ba05dc4248735106a0b0c09b840b055d037606e81988197032c1c881f10709037606e80b2835b086c15740ff866e20fa056c2b303a9020619d870080ff014403f85ed01fe020423e81bb01f6175a040c05100fe03fc03c84790bda175c18f85f501a6094c04085f30332091c19b8123114e113a040c5df0bda175c18f849504a60cb411585f3109e0abc402832504360f5c3fc407f80fe03fc0288331049a01e4040839908f21b5c0be885106d220dc0ab828905261ed405680b70a7d05ce18a8311100e06740d68209091a0e74195407f81fe0144198847900fd0206092831f010101fe126807902e6049418f820b114e0f341fa807e82e7093406986d704a60664091817307da10741e6843f10fa00bc14483570a7d0666195832d073606bc2058199062105ce06d80d702d603940b9853e8103082c1e6842b005e020411a433180f20cc423e817d10a220dc0dd81570dca049411385510f0602dc14980ac866301e406984790dfe1b941298331028a0fb41f283d70eb6031c0628157020e054c0a8832303120e0406e832a8663038c07280b302e61542129c3b9058e0e440c387e3050a06d4190884f04ba0cb20b9c06f016e1e0c0f9877704a60cc207fc0510bd203fc02888550dbe1c3c18f83a10a9e04940b943a180de1e1c1a4881883ab0c7c1054147862a051c18840ff80a216742f4870f092a075407f86de83ab0c7c0ea4377867607ba1b9c0e50fd905ce0b9822683ab04240ea436f85120d5e05084aa85f709e41dc84ca84170fb41fc8742800f039443e821f000d07560ea820b0f6d05ce0ab817280ff00bc03f876c856f04cc08042b388562182093c127080d0a360e98104848b04a410ec15f0e5d04a6122812902a507be16e845683330ddc3e9819902a1062e0e883228237041c09181ee815f093443e4031854a004e018861301d2046c30f831b0026087415d83410592185405782130c3502be057836f0c3e0aec146836f094e0d640c5849700de11dc1ea428d90461d7a145c21b0f5108760188618823700c400986130c320de4268835901d20a2c30d827f067611e43088615063e084c168844d0f3a0adc159821d088a046a145c47906ad04fe1a0833b0ca100c6145828d002603a4018863706820c6c301813f107e146445f847d02fa06c405b878305260914056413f8c6e0d0418d883f0a32214423e806f03961e1c0df403185160a34018801281730aec109403186e603a401880b906362144262875b06a102e6320865104fe22fc428817d07d6055c413852280630bec07480b9074200c4057813f04fe0cec3ce830f04e208b43cb43a1817202bc1e28341074213121e2c6410ca20cec109437381d212ec307831b06821814109860b05f6183c18d83410c0a084c057860a84270c3c1eb84350f521d5410987f685f70dbc189885108fa058c0af81b1091a0fba146c28d0c610bc621e881281ab0354063428d8516004c07482fb0c1218ec27b864d0636)))) (q (q (ReplayFast.packedGroup 6 0x3d43e5418b8e0e03ec0d08239043a203c0ba83ad023e04b40c5423981f61c2419e85470e0a1e943038804816f03ec079885102fa11f40e580b702e300fc18b40b788fa068405b4011889e1d7420c873101c6036c008812304361cda085c1691176015a05bc547107e151c07280fb016a034c17e83f302be041c19283d5108e08dc07882931049019607d86ff00ca165c08480b702aa05ac11c83ac816f165c03280fb0e121c1c19e810907ed01c60c9830880cb165c08480fb0e12214423e815703420ec41af40478216011c05a86770ce619e4032867b01320aca032c0b50cea1d3c123806500a20d8c301406580a2180c0528781036606a40208093041202240ae821d05a5011e08580b50ce6011c05a86790cee06d4147806502aa05ac0b78819087604b4196823f04b1019605a81bd0565011e05a86750cee19cc33c867b0e9e091c023806500a2025c301406580a2180c05287810f2206a405b816f04c9011e33b86730cf219d433d874f048e014430180a505fe025c0d9878102e2021c023830304120a540388064862f04d41828075061104d609a848e861306fc104812d08e9042e05a810b0ced0c163c384b5037d042e05a867508fa0684028860310e2042c33d4145828a131434942f382d60602163c8bf03f2024c182423f848e038c11f429384360c22129c41905260b1c2384035807e094401a4039814a00e2040c08104a6115a177c1b902050ba60dc808a85cf0cec2fd41a5834a1cfc213845107350ab619d83410b4d05de0bb82ac836b06d40ba8154855b06cc0aa429388321cc41a5887c84c30fbc28286d4815703a418d8522809f121c10480ab007300e40198261009d07ee0d08096813b0e7c195406981560274031806903f601cc1498241064d09be15d80ce812f1eac05284b1012e0b1417384ab05d1020604086fe84b30c54156831284a71b5416e85dc842b094c10a4239824613fa111c71906721c520bdc17b01070d0419d872480b309e41448059010612aa109c32d05e60caa0fac7b30372048c08181070ed1059e19481670655077e41e83fa838f0d0419d871a8387146437883390dd906ee2d183390b490606091872a82f71c8c19c871e827f014409f41738be60ce42fb414586720d0434740b9863602e2097c4070879032e27d812e815b0a9432e407f84b205ea009c0130b7e01fc009805103da16a203fc013019602b400985b7054a032c03f831f0b7216ec43c85c1092e0144109855d0b520ac422540cb8026032c2de413d8e9e091c19481f505de0bac25140cb8026170c2db80cb05ea042e15d831d0682115c229801f076a11ec1e240cb802616dc18e85b90b7617042de80b9868202e2056c43b037a219a009c0130cfe02b415280130cb102b600980ad019610ec0de87c28197032c261866681971a1418e880c815b032c00980ad0e8e1f0a065c0130d0219f4333831f06ed02b6056801302160c6c2628673092e01442b786050982032a085c4c5096619ec27084e307d619c424b8457024a1edc39c876507ce070c3df813d03be060408540ad898a12cc05640cb898a1a14333831d03dd02b620581ef0cd1004e1528013015a19740a28687072206bc191866b022a032c0b941458cba1a1c33b814503da14820a2c6930636093430484bb0a160ffc212828908321cc410a887d043606ec29440ad80260a9405681c7028a2044330838d067e0a3c23f86550446106c15882bd08d60cbc2ff41c7815a004c15286630682051412681c705760c6c3308235085211ec21d8169034222244184145815a0a9432d40ad802602b409084b3081620ec4068670826f05f43c140ad802602b4090c05108de00c2056c0130966102c406866880270a9400980ad0cba1a1c0d784790cd502b600982a5015a195c32f865b0242014443885fe824304dc33040ad80260a940908555015a14540a2831f115204dc3374145870a0512056c24d04720c3419d866d0ad202b420f826f087d08e61cc82390ace0d9c1aa42398cca0c7c0f74145862e06bc337412180261a2433a833b071a19a41ab868b051e08e40708765043604840a24555871a004e15280130aae15522b4c65f05ba19b22abc40b0aad159e33681af0d11155e26284570eca0ed42ab865b0e8619a22abc457076a1d94126801f0cc61d0c33845558cba1a3c349866b06720c742aa4013854a155c0f680510025155e34786930672155a2b2c24d0ea9155e3438893049a1d540f684ba8aab07bc3354521835e19aa0a7c16b029d1476024834e8a3705a442c41e9824607a21cec341073910362ac83390aa90f9620683e488db0d0419f85fc8473107c236823887cb0f94374451986820cec37943a98a320c6c1d445198aa60c7429e40fd8246041c07e451780a21be228ac665063e037433c440b87d6102c18e868c880f0c7c2034239851e1f7c11c87d68a1709343cd44f78436051a1cbc3970651120e10884830822055c1e3806f0fd60072274c09b0411137e10288b687370b041cd4385867e0e12116c80504260f5c11d822d0f910f3e215878e873b0cfc386439b873a0e6a1afc31d06bd0b4e02e82d3079d0ba617482fe89b700fc00644d9867e0d0438e44d78ab20cf42ab412f825e1ca419c872c82e305c43c8427584e609d41ff44d58e8221f2268c33b0d11131619d83410d2d) (q (ReplayFast.packedGroup 6 0x166c0208279101e05a421d81e500fd010622b83e30f3a0b4411b821b06e100ce00b80110102008c0198041010e03ec07980b500a2203c0b4843b03ca068403f873b04f2041c3ce823708be00c203fc3a701360172019c0170022020401180a5010e03ec187842b107e07bc2a785e9007e1dcc09180330e060cac08c82f703ee13d4054807e814b005c00880810082008a043c04108ae0f8c04387110e1e014413f80e90f3a024c11b8029020e1edc3e085e704e21532043c0fb08ae0f8c187842b0ee6048c3818351020e0fdc0a9404181f61dcc09180870082166a043c0870b3a167c425801e810f125c1af871880830d7c38940238102004400b80b50cfe02d4009867d0046014430281bd014a11bc3d587fd0d020ac4269856e804702d400980510c0a029404380b30d02087440781750412125c2b780930082046401140b3816a004c0288605014a1a1415d827f068e033c11b856f08be1ff408383f68137026c0df4081802202cc04040af867a02ba059c0fb010602cc38c881109b102ce07d8083067a0d04057c8110e2d020e0e38222810302d433f833f06761a0c408868080e305cc1a082e680d317dc19e85f4808f0fe41f081e68023005c02380690106004402880e9010211343ad830f0176113c39880fb03de02dc3ae80db00ca038c09185130626084c19584f300e10046040844d0eb60c3c04180bb03de02dc2a880110bd9020e0418081061e0f5c057843b016e06843ae873b01c6041c0c440af80a203a4040873d0e7e03ec0f780b70eba038c057835f08ee07ec2f840af8ac202cc038408381021cf439f80af0876068423b85a0810303ec040808306820cfc4088726810303ec04088110e41020607d817a80d3005c0238069101e05ac21d81a105be048c07d80808177039410f819f03d50196032815d00ee0592034c069015f113c39880fb016e036406d80e3024611343ad831304260cac1a884f302a101a607d806906820cec05782ad017609d42fd40bb81f613ec07a813e815f08f40ea406981f601a40b98125049a0b74105841f079a02bc21f802f06de0252034c0fb01e6032c05d80f510a205f423e815702c206840df83b1020e01a205dc0fb019603cc05a81bb021208f43be8095015202ec102816110ae0a1c16c81da8177077c196832b048e093c1cf876709ee012a05bc44d0eb6035204ac40d06820cec2ad4047816a004c0238095101e05a421d828303ca02dc05e83b9072212540c388a11162047c05d8146817b02d4343868b051e05ac1d68051024600c405e81f9035902de21d8169117e20c403f812d03a102564078169087605ac0d081e505be048c04a83b907221254142835306460cb410984b9028d025621d880f02d6068416f8123010320441d6407f865a0cac0fe825f108d01c6187841d03d21caa023c0b50026005c079807f0d0e1a24023844f00e20e0c161868b109a149a038c0b50d0e004c028803100e2029412981cf0956149a03fc017010202dc05a8013070601fc02884970062026404a407f816a004c161807e816f020405b4071814a021c45f80f510a211f40eb81b300e102de05a8117018e02dc08d81350d2a02e434c4135845a0ccc34b411b81e6046c03fc73d0e7e0c3c1eb80b50a52087c26a807f0419046e05a818b0025045e39e8013018e02dc07a803100a2069434940f58126140c16340c7861e10ac1eb823d102e0c043f7821b0976091c0fc822b055e0cb205bc5730ae202e42bb40958ae615d41168570810302d4009814507060e141c08690808f13443434035873a1c1c19e8708802f005c07980350bba20340404035816a004c01a81af008e1be2032c1f90126140c104811f0a39011e0d780fb0dfa0d0408d40358bbe02d400980fb0bca0d0402885ad006a157c0498503016a004c07d85e506820c1c41f82370a22117c037811f02ba059201ac0b5002603ec1af85e4802f011c00b86f90dee00d437d80fb0dfa0aec1a083a501ea1d5201ac0170df203ec37e86f7057603cc01a885102fa11f40ab882903420c140b8806b00a6150c0ee80e50076031c43b8002806b03ec37e82bb01e6164c084885102fa11f441481a1060a1d4423b8197046e0fe41e78116802f0254032801701f603cc05b803f006a014407480a502c611d43d5808902de04b425e40b7816e005c07d8065073a1514028813501d1073e15182a1052904d6072844f02f20f9c20c82f2812b019400b8135012906a60528444826b03ec02880e901e601bc04b84b5035206cc0b7820900860c2204ac01701f601942ca80b7073a02542a2401780ca02dc00b80fb073a03cc09a818b01f61c341ce85990a020e240e4418b807e062c0b1c16302a9060605a8030826b03ec1ce811b88ae007c07ac307076a01fe123811a802f019407d80b7073a03d400b883f0a95005e15d8017003e0c1c12580fb073a0c3c21a883f0a92131c264807f0a0103d607d839d01ea166404a854a81eb03ec1ce835f086500d616482d7006a0b1205bc06501f602d40be847d0342204417e8051089e1ce401884190301019637f806501f61c2405b8707067a03d409a8155031705ac0084135807e03cc09a816302de0c2408f81cf10fd058e414831681eb03ec383818b01ea08740a9815502c605d419883ac81eb151c07d8709067a1c1411c87a5069a) (ReplayFast.packedGroup 6 0x19401380450055009e01f815502a605d4013828d0205009e032803100a2000401f847d0052005c03280310cd603ec013403f800200a400b8065006200fc034866b0dbe1b9407d86f10582009c0be8851105206fc06f820106d201fc14483ff0bad009e00080170dca1bc416086ef076608dc013403f8362069c1048049021a040403781d88053019401882a5007e004c008802b00a200a2013c06f0f0e009a014c001054a1ab435b86bf049a01bc3c3805308461d6c3a2802908d2084410d82790f7221d402d4029846e009e08f8027005201242744053800201bc3c382a50d7e1adc12682350462223411b8819023e01d201fc077013e081c10080ed09b600fc0a8811f00a621fa01fc4db025a00fc21b409f80fe054404f8191031e136a04fc1e5097a08240e6887e80ff00fc0e5807f0e66123c104407f832e065426d407782a605540c6816102ea01bc1a4820880eb0124013406980ca0aca031c1c310221bba027c46d00d1012e000830e807b00041c740398002113a008c5c70b96173401c8011007a174c05c85c8807b00042e385cd0072004419d85cb00a216ac43885d1045a172201cc5c70b96173402885ab08de174c2e688110ba20ccc2e440118bd6002e01c800b0162173a005c5e10016004401e85d88023000400840398072002c15285ce807317ec2fc85f30072178201ec5fb0be616cc0dc847d0bf200e619985ee801702d407d8012800f02cc34e40018016000400380e9016a12da000c31f0016000400380b50179002e00380c100620004152807501f6018a000c0b50156002c0008039007a004a01cc07f0096041c01c816b02a2057403b404b816a02ac152800b00020c94025809f04c60cb418a831102560674078403d856e044c087803d009d01fe15284790146014403f40ab815601dc01ec03d117902ae152800701560c7c05b81450c2102de055831f023a001c05b80bd892200c205bc31f0636001c07d80750c5502ae00380e9054a02ac02886be8157047400380e9096e03ec03a40a3800e03a418d861e80c70144031409980a21b9203ac0511121015602886d6807b05bc03b403986e6002a003c0b5000e004c05180390816002c00081bd036a02643b5803c800f00e403a80fb000e01542ea4007807201d407d800b0146041c3e083dd0e620efc20c88a3000e098202ac0750016039405181070f820f7439880d7024610643f6816b007203ec39588a2807b01540a48474807301d401e80b50072004a03ac0b5054a01d4009865b063e00e432a4075854a028c08380ab03da01d434f8455037a06d406881570d42047c064857907c21a6c1eb813f0f3100e6051811500160004099803881570c7c079800b0146041c03a845510e2055c03186c301920f74355841905961ad2051c2ef016a02ac00980a3081502ae05b80fb015502de177800b054a01d407288a3064a08dc178826081570bbc005846310e2018c0c380ab063e1aac36186c1109a1ad2055c00b0d361a94351884d0d39028e0da81bd0f562064096832b06fe0c8a03fc6cb06361afa03ac3d305da1a7a031c8990d4101563c8811108e900f60fa800a805707fc0b7807500ce2054031400b8016034403f400b801600f4080807f00aa00ac0dc807502de07ca01ec00b022a06e402a807f007a00aa03fc00b00ef02dc03f402b80560c6c2a8802b063612fc005402b8056002c0f680ab00a2156202ac00b108206c4099802b0ebe080c08b4045807e05bc03a880b001900f61038077033500ae23c800a801f06d440c400b81d602d400580fb0026003c18f82c30a49003e07580b5001603ec009802b0cd2149c05e86750d0e06d4022800f11520624345828f0249003e1a1827f007a003c14382d9026100f6250803d091101160228043007e012c0c9815b036d002e448826101d60ea4451805507ca002c04ec289026d002e1f2800b01c2086c18a831101da02740b5836502cd027645f815502a220a40a1809d0411002e1f2812f07aa211c076800b02150156051812f101e05d402a40a3851e0d641a1827f0746086c18881cf01460aa424f405580de0a3c0b4821d00b6015c13c80550ef60c8c10d82db062103ae1528147063e0bb4298817301d506261cc819882e70c7c17686bf02e321c425440eb8d7e1b0c075828f0d6903ae361830d02e20ee41c886ab0d6a09e43bd821b06460c5418888a1020e038c075837505b2097432d8229085a03120b8c6c10d861afc18681cf0d5609fc0b8805104ee03a41588455037a1e9c24f4171886210bc233874505160c3418880a306d6117412d416381c6055c26f83f0828f14ac34d869f07a61a8409f81470af208f4108840f083201443088163058617120b1c69f07a61a7423f88710d49051e34f83d3074214aa0a2c0510d4104fe13c827f07721a8a09ac2a50ca904c61c98320824b073c252803d0915046e19188090649045e10983950655041644880170de1036e29b83a9002e150206ac33f06761b32065c21d0081031e18680110ddd02f605a831f0cf902de0d381b106d902ce05a866701f61b8a054c1ed0c35029618d826e81370c7400b408788c21ada040c051015901fe081810502a604c40e940418f621fd40d3848c806704b43e64023825a0cb200bc01700460204008803301f61c4c04380f3107e07bc1af854d0bce))) (q (ReplayFast.packedGroup 6 0x1d5c054403d80ba008c02a801f816a034c012803d019a03ec36d8307003e08dc1238409065900f605a803d016a03a42b680fb0b2202e42c4403d8cda163c07d823d0079017608b802300aa00941528579047a04dc34e846f02d201cc052833304f2221c352403d860e03d4379402380460a9435040238dae1b9402a80b50cd603ec08280b50cd603ec012858d047a13f400280bd01ee035c06f803d07c6091c17082b504f2086c12a829d017e10e414083430dbe09342eb8351062a008c45d805c813301440c0405580aa026409a80bb08b61a8205dc13500a2116c308409981820a940a2803080ab02d401880bb0922015404c80fb00a216341fa8104817702d40188493016a00c405e804b07c6014433586d70176009c29f411d823a184a08fc15905020f64200407d80fa14d208dc33906bd04661528048822f0a9434d41078232003a07ec451016101a60848068819b195c000866480531eb40ab816b019203f4014406180c2017a043c5230682147a030c0b3035600e202fc2a5010e0184043851b0566017a043c0cd00bf021c02f847900e5033608b810708b2045c00b80cd00a201243098563023611e44464117820e20e432b8049022e005c08d82bb0e8e01ca08bc025020e20e42b5410781820acc3a3801701820cec043804900e60aec0988051002200c40838116823b00942bd4107848e04cc3c8408783da021a074c23d01e9022e11e80d68113022410c407d804e161203bc619004a1602039c6b30d9601cc33186bd00ee20ac29b4077843e03ac3c486d080e703a402480250b0e08f4039853700fa04240f686a680e700942c386bd009201cc10f80770d4d01f603e83c707be10440628389041901f624182790886007203bc81708221cfc08e82b1047a042403b83cb034201f4047808b0c3d025e012809681a30cec0974073843e01cc2c3823d01a203840088247034501ce083824d00e5041e070823706c102a61d780a881d31b2c028861e81ab0a9432c40cb816a19fa05bc4dd016500ee05387ba806f1adc02880250c2900b6123801b00d200ec0168123006e0042053c747037a00943d1846f014e000407d856d05f619a4335866d0cca0cec11e80de814f06f43d182a508de009422a81570e8e005c05386570d5a1a6c2bd833b027e12b2053c0cb054a11bc00b8049014e009422a8157047a1604190838b0fba0a942378017004a0124065823d0b020cec22380b6819706f43d182a5004a11bc00b8747009211540ab80e9054a195c34d857b095a042406583e105620f2400e808f0115029e0de87a3054a11bc012845502ae1d1c11b80d50092005c07486570d3615ec256810901960f8415883c9003a023c05340e9854a1d1c024845502ae06f406582b1070e029c1c5808f01d202b4083858081ab000407d82fb0cd619b406a8664820f03a435081090f8a011a074c27f08ca1f72065c2a50152108c3ad80cb020e12b42c080e90af5041e15280ad01d2195a065c6a101d21a6a053c1bd0115024e02480010db902263a580a280cb041c177405f8d5a017c032843b037218640b4837900922234044858107ea033c19e8279110e1b22044c05f0196019202fc3390092012c215805f0b02009430c850b00e71d64008405f809610ac11e83f5020618641178010804b009402f8165012605440fc850303220822012c05f074e009416c8207040205941558455028622bc1858335023d017e049815d02c2140c1048025028e01cc02f80930112029c120405f828e017c175830b0402057408fc11f02820d3a02fc2d5058a017c3b041478bb6051c0ae809305b2117c281811e828f176c0b482870bb605840ae809305520a9c281811f04120d3c0a5831880bf053402f87fc804b024c012814908bd050e14c8150827f1d6c05941378d4203d400b411b84fe033a07ac27f01ab0cec06f4017802e02d432f40178d721b1c02480170d9a035414780eb0072045c10d846706b9005e00b801100a2186c35780650d4621c423e80f50d9e06842578582802f014430d86af00ca1a8c06e86cd02ee21c423e88bf03f21b3c0d0820902360aec44781190b0500060008016808f0004023413180021592097c001045904ae0008476824b000424b40cf8002033a08ec0010ea5037600080dc822f000411d411380020b42088c00102f1043e000883e821b00041db410b80020722081c0010fb1040600087a481f3000445940f780021212079c0010f1903c6000873a81d7000428040e980020d1a070c0010ecd037e000879c81af00041d940d180020eaa05ec00108ad02de00084528167000422640b180021cf2055c001046102a600082328147000411a409f80020dea03fc00106f901de00080f880d3000407b406581520144363405380021352024c6bf0d5602d432d86b50092014c02880e900ee01fc0de86c506820194034407f816a196c35a843b009101de05a865b0d6a0124028851b01d101a6000869f05ea02d432d87710afd012635f8049020e014402980e900ca15fc08482ef0d3d01263608049000201dc1f180c501c603240ab806900de07c43dc407780021b04024845680eb00041ed40698d7e014e0008531043e14043618171102205ec40186c080930cec35f4027816a009a022c0010f7900fe000875c8057127424c80c3093500a6000878a804f) (q (ReplayFast.packedGroup 6 0x1ee41f8821b0402081410780590089002623c800900360d042a9800908f2006c1a080370a1e014401280868037002423c84d71022025200cc8bf0251002602f80bd0eca012c1eb80ef0012006428f804b085611e42ac850d05ca154200cc0b5001200342944009816a002400ac01300a20604006c0b30eb6017c01488588013017c0548021097e014401b879f0a0d00160018007016a00240098133109602d40048013056e0014343821f022a15c411e80e080130034002821f00be039400a887d00a61fa420b841f059e0ef43ad8765001207ac06280d9053e060c1a281c5023d005602f800d000a006c10f8019041a0b3c01c83dd03d60d14072806d00120f041de83ed082e090c06c821703c605fc1ad829705c6005200dc21f00be039420c83bf0e62085c00480d9051201ac0b580668033039410f840f082a0f5c20c83bf0e620f8c0258217001203640f580c5068a0a5c171818306b60714148840502b10036002821f00be003442e80e5022621943bc840f05c60efc39880090486036414d818303c60d6c00ac29102da0eec220400d800a02d40098133094e02d40098133000a1a1c10f823d10960382002c21f000a044c002821f04e61dea002c26d043e099c0224003816a0054003800d000a000c292821f0032132c336833b022500660038005002a000c292821f001a2044075866e802b00340028003016a009c2b68669047a033c07a866f102219b2006c003016a19aa002c003016a1992001c003000a0a9400780fb004620440e14005854a003c07d86ef0046000e0608051054a003c07d806300620074002800d003e006c27c858b0dce03d413f81130436000c29e87b901c60432001c0bd07c60f0c152800f01ca044408087c103d608840f18139038a00640bf840307a2000a006c0c1054a003c07d806300660144018801d02d2203c21d821d03f205ac0ba81a1041200ec36a82bb001a14e407280d907da0fa42158451014601fc1238396801b01bc00a80ed001a015c021804d010a00aa01dc80f02d605a4152800f00aa043c01f853d01c601bc3dc805b043609e408940338dd6015436d401d80a2030404b401b807a1b5200bc1570186016c02b80d90fce053a008c0c902c60312007c0c1001e0acc007801b004a003c0038341003a02f41da80491076005c27284e700f2004403440178092001c007848101720ccc00b8584803b012402f805c803701040394011821202cc078810b0eb6078409d81270959003e02486ad00be1a84007807300220cf4364801d002d004602f86a1001e01cc008801a803b017c350800f00e6004419c801b816201dc02f81a50d41004627584ed021208f402383c907ae10ac00e801b0422205c07c80ab059a095c14e82b9017e10e4166811b0501003e060803b0082029c018800f0b02042411e8047079210ac00e807b01f1003e020803b020e003c11b8324801f003c0038033002209343f483a10a6500ce01385330fd2091c0194041818201440538030807700ec35640179022005a01bc23d044e0492003c007016a0a9403280610342035401b807d00821a74084844900e9019603081a1054a001c35b833f08fa1aea030c007054a012405a82a5006e01f402080070d3a035409583f907ae1aa408486b7047a223c108826901e1001e000806100821b7c1528007068200dc03e81250da500de0328001054a00da03ec0410b120a94000857c80cb010436f8051004a188a030c119016a010436e867d01f6026c389404180fa032c032806100ca023c02f807d019603ec041815f0081023e03e871700fa017c06580fb0e320cf4032806180c2009c2a7407d81520196066870f0b3a01f4032805f019603ec38c80af0105019611e805f019603ec38c80b507ea02c406b8031078e0ac4174808f00ca007203ec51703da18b2016c02d105602ea016c0bb004e00b401082a5009201f435d857d067e1aa411e809f01ad01f601082a50092017c01680c70d4a198427884ef00fa1ac411e80910149031e016805100620a94016802100920a3c0538073057604f205dc02d004202d41528535009214bc296833301a201cc0908016805b008405d802700be0a9436480490d421604356823d105602b4084802d066e0cf4023801700e60f24215801d01f201ec2378618805b02b402f86a10212012411e80b101ee0f1c39f802c804302d40008021018e19ac07d86ef0045031e4208133065a0cac1288472815302d40288097804a00c2010c0a90042024e05a8051045e00c2010c33f01a6025c06380db01260a3c01c80990352008206dc001019f0cfc02a40c7800202d4069853b0a4a14f407d833301b5025e00080b50826000429c80010daa0004369833f000201440c086db0e9e091c01e879100de025c10e880f02d204b443440a9800202d406980cd0db202a433786e900aa03ec06340cd816a12ca05dc2a50a6502a635d80010dc102961fc83e1108612b40958069030a07040f080e6813f012415e82bb0062029c039409187ae10ac108826b01f101e635680510239015601e802300aa00942378079024a164203cc023057600f421d81a101fa027c1c58169114a017402a8023007a0aec21d81a1004a03f404f834300f2024415d843b034202d407e809f0716203c0b580a5021e044c067803f07121422052c56d047a) (ReplayFast.packedGroup 4 0x1054a003c05a82a5000202b432b80030092029c331834105760094045856a80070a9400085ff01020006000800308f200140038009003200d2004c007000602d40048014800f001437f8005000611e400380351022002a003c009000a177c0018479000e003415f813080170024001800708f2001417e801100960f34215800b0e121dbc2ef850b02620604158808d014222b4017400b8006017c23c800505fa001c0258435002202d400480130016005c2f284cf099a0aec00d85e3051e1d3c07582770492092c13d827d05f2108408782248037000c00cc79f0131005e0018479000a04c441d80dd057e1e7c386400b801620ec3854011800a1bfc04c800d83da000a004c00900060914001805f08f2001417e810f0006001405a80930ced00260168019000500160018005016a0024009802d016a00640094009800e002400680190059003623c800d019a004439185f7049a017c01385a5047a03cc08180ff07f9004602f8479001a033405a81ed0062004400b87210a1609341608425011210643988214802f003405a81ed0062004423c881102f60934160809d0111004623c804f102201c2006c0bd0eca02cc3ad804b07ae003402f802700de004400b80b701c6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14809 : (runProg 6 (evenMask 217) (s14809,get4 s14809 0) p14809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h52 h74 h75 h89 h116 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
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
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u118 (R u116 (R u113 Z2549 113) 116) 118)
  have u115 := (R u119 (R u116 (R u113 Z2602 113) 116) 119)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u120 := (R u119 (R u118 (R u116 Z2867 116) 118) 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R (R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117) u121 121)
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u98 := (R u113 (R u97 (R u65 Z1695 65) 97) 113)
  have u99 := (R u113 (R u97 (R u65 Z1701 65) 97) 113)
  have u101 := (R u113 (R u97 (R u65 Z1704 65) 97) 113)
  have u105 := (R u113 (R u97 (R u65 Z1705 65) 97) 113)
  have good : Claims4 f s14809 := ⟨⟨⟨⟨⟨Z141,(R u96 Z1645 96),Z3569,Z7399⟩,⟨(R u9 Z631 9),(R Z2159 u10 10),Z3875,(R Z7536 u99 99)⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R u112 Z2476 112),Z6485,(R (R Z7745 u98 98) u101 101)⟩,⟨(R u32 Z1418 32),Z3135,(R Z6964 u105 105),(R u32 Z1418 32)⟩⟩,⟨⟨Z288,Z1833,Z3656,(R Z7424 u98 98)⟩,⟨Z724,(R u48 Z2261 48),(R (R u97 Z4660 97) u120 120),(R Z7571 u105 105)⟩,⟨Z1142,(R (R u118 (R (R Z2781 u114 114) u117 117) 118) u120 120),Z6791,(R (R Z7801 u101 101) u105 105)⟩,⟨Z1466,Z3260,(R (R Z7009 u101 101) u105 105),Z1466⟩⟩,⟨⟨Z382,(R u118 Z1966 118),Z3724,(R Z7460 u99 99)⟩,⟨Z883,Z2315,Z5298,(R Z7609 u101 101)⟩,⟨(R u96 Z1229 96),(R u49 Z2910 49),Z6828,(R u96 Z1229 96)⟩,⟨(R u32 Z1520 32),Z3357,Z7092,(R u32 Z1520 32)⟩⟩,⟨⟨(R u75 Z557 75),(R u112 Z2065 112),Z3842,Z7499⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u48 Z2403 48),Z6397,(R Z7658 u99 99)⟩,⟨(R u89 (R u74 Z1339 74) 89),(R Z3023 u51 51),(R Z6893 u101 101),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u32 Z1574 32),Z3495,(R Z7134 u98 98),(R u32 Z1574 32)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R u96 Z1658 96),Z3615,(R Z7404 u105 105)⟩,⟨(R (R Z666 u69 69) u73 73),Z2189,(R u97 Z4024 97),(R Z7543 u101 101)⟩,⟨Z1101,(R u112 Z2484 112),Z6719,(R (R Z7753 u98 98) u105 105)⟩,⟨(R u32 Z1426 32),(R (R Z3157 u117 117) u121 121),(R Z6973 u99 99),(R u32 Z1426 32)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u116 Z1864 116),Z3666,Z7432⟩,⟨Z765,(R u112 Z2280 112),Z4733,(R (R Z7588 u98 98) u99 99)⟩,⟨Z1177,(R (R u119 (R (R Z2834 u115 115) u117 117) 119) u120 120),(R Z6799 u105 105),(R Z7830 u105 105)⟩,⟨(R u89 Z1498 89),(R u112 (R u96 Z3300 96) 112),Z7068,(R u89 Z1498 89)⟩⟩,⟨⟨Z391,Z1978,Z3761,(R Z7471 u105 105)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z2346 u101 101) u105 105),(R Z5991 u98 98),(R Z7616 u105 105)⟩,⟨(R u96 Z1241 96),(R Z2967 u50 50),(R Z6846 u98 98),(R u96 Z1241 96)⟩,⟨(R u32 Z1535 32),Z3378,(R Z7098 u99 99),(R u32 Z1535 32)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z2089,Z3854,(R Z7504 u101 101)⟩,⟨(R u116 Z1025 116),(R u112 Z2429 112),(R Z6412 u98 98),(R Z7665 u101 101)⟩,⟨(R u89 (R u74 Z1343 74) 89),(R (R Z3051 u115 115) u121 121),Z6944,(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u96 Z1601 96),Z3501,(R (R Z7138 u99 99) u105 105),(R u96 Z1601 96)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R (R Z1737 u2 2) u33 33) u50 50),Z3635,Z7411⟩,⟨(R Z694 u10 10),(R Z2212 u11 11),(R u97 Z4064 97),(R Z7550 u105 105)⟩,⟨Z1127,(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u120 120),(R Z6738 u98 98),(R (R Z7773 u99 99) u101 101)⟩,⟨(R u96 Z1445 96),(R u118 Z3189 118),Z6981,(R u96 Z1445 96)⟩⟩,⟨⟨Z334,(R (R Z1894 u5 5) u33 33),Z3699,(R (R Z7446 u98 98) u105 105)⟩,⟨(R u48 (R u32 Z787 32) 48),Z2295,Z4744,(R Z7595 u98 98)⟩,⟨(R u119 Z1189 119),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R Z6810 u101 101),(R u119 Z1189 119)⟩,⟨(R u89 Z1503 89),Z3322,(R Z7075 u105 105),(R u89 Z1503 89)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),(R u119 Z2023 119),Z3769,Z7487⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R u48 Z2364 48),Z6297,Z7632⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z2988,(R (R Z6856 u101 101) u105 105),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u96 Z1549 96),Z3434,Z7105,(R u96 Z1549 96)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),(R u9 Z2096 9),Z3861,Z7511⟩,⟨Z1036,(R u112 Z2434 112),Z6443,(R Z7672 u105 105)⟩,⟨(R u89 Z1390 89),(R u116 Z3086 116),(R Z6952 u105 105),(R u89 Z1390 89)⟩,⟨(R u96 Z1605 96),Z3510,(R Z7151 u101 101),(R u96 Z1605 96)⟩⟩⟩,⟨⟨⟨Z263,(R (R (R Z1791 u3 3) u33 33) u51 51),Z3644,(R Z7416 u105 105)⟩,⟨Z705,(R u48 Z2247 48),(R u97 Z4296 97),Z7566⟩,⟨(R u118 Z1137 118),(R (R u116 (R Z2680 u114 114) 116) u120 120),(R Z6783 u98 98),(R (R Z7781 u99 99) u105 105)⟩,⟨(R u96 Z1452 96),(R u119 Z3248 119),(R Z7000 u98 98),(R u96 Z1452 96)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1925,Z3708,(R (R Z7453 u99 99) u101 101)⟩,⟨(R u112 (R u96 Z813 96) 112),Z2309,Z4930,(R Z7602 u99 99)⟩,⟨(R u32 Z1203 32),(R u49 Z2898 49),(R Z6819 u98 98),(R u32 Z1203 32)⟩,⟨(R u89 Z1509 89),Z3337,(R Z7085 u98 98),(R u89 Z1509 89)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R u48 Z2041 48),Z3823,(R Z7492 u99 99)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u112 Z2385 112),Z6341,(R Z7650 u98 98)⟩,⟨(R (R Z1330 u10 10) u25 25),Z2999,(R Z6868 u105 105),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u96 Z1559 96),Z3460,Z7115,(R u96 Z1559 96)⟩⟩,⟨⟨Z618,Z2136,Z3869,(R Z7529 u98 98)⟩,⟨(R (R Z1067 u5 5) u17 17),(R u48 Z2471 48),(R Z6463 u101 101),(R (R (R Z7734 u98 98) u99 99) u105 105)⟩,⟨(R u89 (R u75 Z1400 75) 89),Z3105,Z6959,(R u89 (R u75 Z1400 75) 89)⟩,⟨(R u32 Z1632 32),Z3524,Z7170,(R u32 Z1632 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),(R u96 Z1648 96),Z3579,(R Z7401 u98 98)⟩,⟨Z647,(R u74 Z2178 74),Z3878,(R Z7537 u99 99)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R u112 Z2481 112),Z6489,(R (R Z7747 u98 98) u101 101)⟩,⟨(R u32 Z1419 32),(R (R Z3152 u117 117) u121 121),Z6968,(R u32 Z1419 32)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R Z1843 u52 52),Z3661,(R Z7425 u99 99)⟩,⟨(R Z747 u11 11),(R u112 Z2273 112),(R u97 Z4676 97),Z7575⟩,⟨Z1148,(R (R u118 (R (R Z2782 u114 114) u117 117) 118) u120 120),Z6792,(R (R Z7802 u101 101) u105 105)⟩,⟨Z1481,(R u48 (R u32 Z3280 32) 48),(R Z7019 u105 105),Z1481⟩⟩,⟨⟨Z385,(R u118 Z1970 118),Z3756,(R (R Z7461 u101 101) u105 105)⟩,⟨Z894,Z2337,(R Z5853 u120 120),(R Z7610 u101 101)⟩,⟨(R u96 Z1232 96),Z2946,(R (R Z6839 u98 98) u99 99),(R u96 Z1232 96)⟩,⟨(R u32 Z1521 32),Z3359,Z7094,(R u32 Z1521 32)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R u112 Z2067 112),Z3847,Z7500⟩,⟨Z989,(R u48 Z2406 48),Z6399,(R Z7659 u99 99)⟩,⟨(R u89 Z1340 89),(R Z3025 u51 51),Z6933,(R u89 Z1340 89)⟩,⟨(R u32 Z1577 32),Z3496,(R Z7135 u98 98),(R u32 Z1577 32)⟩⟩⟩,⟨⟨⟨Z187,Z1723,Z3616,Z7408⟩,⟨(R (R Z669 u69 69) u73 73),Z2192,(R u97 Z4028 97),(R Z7544 u101 101)⟩,⟨(R Z1121 u54 54),(R u112 Z2487 112),(R Z6721 u98 98),(R Z7767 u98 98)⟩,⟨(R u32 Z1432 32),Z3158,(R Z6974 u101 101),(R u32 Z1432 32)⟩⟩,⟨⟨Z300,(R (R Z1866 u98 98) u99 99),Z3668,Z7433⟩,⟨(R u75 Z767 75),(R u112 Z2281 112),Z4736,(R (R Z7589 u98 98) u101 101)⟩,⟨(R u119 Z1178 119),(R (R u119 (R (R Z2835 u115 115) u117 117) 119) u120 120),Z6806,(R Z7831 u105 105)⟩,⟨(R u89 Z1499 89),(R u112 (R u96 Z3306 96) 112),Z7069,(R u89 Z1499 89)⟩⟩,⟨⟨Z398,Z1988,Z3763,(R Z7472 u105 105)⟩,⟨Z920,(R (R Z2347 u101 101) u105 105),Z6121,(R Z7617 u105 105)⟩,⟨(R u96 Z1244 96),(R Z2970 u50 50),(R Z6847 u98 98),(R u96 Z1244 96)⟩,⟨(R u96 Z1546 96),Z3380,(R Z7099 u101 101),(R u96 Z1546 96)⟩⟩,⟨⟨Z565,(R u9 Z2090 9),Z3855,(R Z7505 u105 105)⟩,⟨(R u116 Z1031 116),(R u112 Z2430 112),(R Z6421 u105 105),(R Z7666 u101 101)⟩,⟨Z1360,Z3052,Z6946,Z1360⟩,⟨(R u96 Z1602 96),Z3503,(R Z7142 u99 99),(R u96 Z1602 96)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1770,Z3639,(R Z7413 u98 98)⟩,⟨(R u74 Z702 74),(R u75 Z2234 75),(R u97 Z4068 97),(R Z7551 u105 105)⟩,⟨(R u118 Z1130 118),(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u120 120),(R Z6740 u101 101),(R (R Z7775 u99 99) u101 101)⟩,⟨(R u96 Z1446 96),(R u118 Z3192 118),(R (R Z6992 u98 98) u99 99),(R u96 Z1446 96)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z1896 u5 5) u33 33),Z3703,(R Z7450 u98 98)⟩,⟨(R u48 (R u32 Z793 32) 48),Z2300,Z4904,(R Z7596 u98 98)⟩,⟨(R u119 Z1190 119),(R (R (R Z2861 u52 52) u54 54) u55 55),(R Z6811 u105 105),(R u119 Z1190 119)⟩,⟨(R u89 Z1504 89),Z3326,Z7079,(R u89 Z1504 89)⟩⟩,⟨⟨(R u74 Z497 74),(R (R Z2025 u99 99) u101 101),Z3771,Z7488⟩,⟨Z936,(R u112 Z2375 112),Z6301,(R (R Z7643 u98 98) u99 99)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R Z2994 u114 114) u121 121),(R Z6862 u101 101),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u96 Z1556 96),Z3437,Z7106,(R u96 Z1556 96)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),(R u9 Z2099 9),Z3863,(R (R Z7522 u98 98) u99 99)⟩,⟨Z1042,(R u112 Z2435 112),(R Z6453 u98 98),Z7686⟩,⟨(R u75 Z1394 75),(R u116 Z3087 116),Z6956,(R u75 Z1394 75)⟩,⟨(R u96 Z1606 96),Z3517,(R Z7155 u105 105),(R u96 Z1606 96)⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z1818,Z3647,Z7420⟩,⟨(R u74 Z714 74),(R u48 Z2249 48),(R u97 Z4352 97),(R Z7568 u98 98)⟩,⟨(R u118 Z1139 118),(R u49 Z2698 49),(R Z6784 u99 99),(R Z7795 u99 99)⟩,⟨(R u96 Z1456 96),(R u119 Z3251 119),(R (R Z7001 u99 99) u101 101),(R u96 Z1456 96)⟩⟩,⟨⟨Z353,Z1929,Z3713,(R (R Z7454 u99 99) u105 105)⟩,⟨(R u112 (R u96 Z819 96) 112),Z2312,Z4934,(R Z7603 u99 99)⟩,⟨(R u32 Z1206 32),(R u49 Z2901 49),(R Z6820 u99 99),(R u32 Z1206 32)⟩,⟨(R u89 Z1510 89),Z3339,(R Z7086 u99 99),(R u89 Z1510 89)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R u48 Z2050 48),Z3826,(R Z7493 u101 101)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u112 Z2386 112),Z6343,(R Z7651 u98 98)⟩,⟨(R u89 Z1335 89),Z3015,Z6882,(R u89 Z1335 89)⟩,⟨(R u96 Z1560 96),Z3488,Z7117,(R u96 Z1560 96)⟩⟩,⟨⟨(R u9 Z625 9),Z2139,Z3870,(R Z7530 u98 98)⟩,⟨(R (R Z1068 u5 5) u17 17),(R u112 Z2472 112),(R Z6465 u105 105),(R (R Z7739 u98 98) u99 99)⟩,⟨(R u89 Z1401 89),Z3130,(R Z6961 u98 98),(R u89 Z1401 89)⟩,⟨(R u32 Z1642 32),Z3525,Z7171,(R u32 Z1642 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),(R u96 Z1649 96),Z3613,(R Z7402 u99 99)⟩,⟨Z654,(R u74 Z2181 74),Z3881,(R Z7538 u99 99)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R u112 Z2482 112),(R (R Z6536 u98 98) u99 99),(R (R Z7751 u98 98) u105 105)⟩,⟨(R u32 Z1424 32),(R (R Z3153 u117 117) u121 121),Z6969,(R u32 Z1424 32)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R Z1844 u52 52),Z3663,(R Z7427 u105 105)⟩,⟨(R u75 Z761 75),(R u112 Z2274 112),(R (R u97 Z4680 97) u120 120),Z7576⟩,⟨Z1160,(R (R u118 (R (R Z2783 u114 114) u117 117) 118) u120 120),Z6794,(R Z7816 u101 101)⟩,⟨Z1486,(R u48 (R u32 Z3283 32) 48),(R Z7021 u105 105),Z1486⟩⟩,⟨⟨Z386,(R (R Z1972 u98 98) u101 101),Z3759,(R Z7465 u101 101)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z2342 u101 101) u105 105),Z5981,(R Z7611 u101 101)⟩,⟨(R u96 Z1235 96),Z2956,(R (R Z6840 u98 98) u101 101),(R u96 Z1235 96)⟩,⟨(R u32 Z1530 32),Z3372,Z7095,(R u32 Z1530 32)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R u112 Z2074 112),Z3848,(R Z7502 u98 98)⟩,⟨Z992,(R u48 Z2410 48),(R Z6409 u98 98),(R (R Z7660 u101 101) u105 105)⟩,⟨(R u89 (R u74 Z1341 74) 89),Z3032,(R Z6937 u99 99),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u96 Z1599 96),Z3498,(R Z7136 u98 98),(R u96 Z1599 96)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R (R Z1735 u2 2) u33 33) u50 50),Z3632,Z7409⟩,⟨(R (R Z670 u69 69) u73 73),Z2201,(R u97 Z4052 97),(R Z7545 u101 101)⟩,⟨Z1124,(R u49 Z2499 49),(R Z6724 u105 105),(R Z7768 u98 98)⟩,⟨(R u96 Z1440 96),(R Z3182 u54 54),(R Z6975 u105 105),(R u96 Z1440 96)⟩⟩,⟨⟨Z310,Z1873,Z3675,(R (R Z7444 u98 98) u99 99)⟩,⟨Z774,(R u112 Z2285 112),Z4737,(R (R Z7590 u98 98) u105 105)⟩,⟨(R u119 Z1184 119),(R (R u119 (R (R Z2836 u115 115) u117 117) 119) u120 120),(R Z6808 u98 98),(R Z7832 u105 105)⟩,⟨Z1501,(R u112 (R u96 Z3309 96) 112),(R Z7072 u98 98),Z1501⟩⟩,⟨⟨Z403,Z1990,Z3765,(R Z7473 u105 105)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R u48 Z2352 48),(R Z6129 u98 98),Z7630⟩,⟨(R u89 Z1281 89),(R Z2971 u50 50),(R (R Z6848 u99 99) u101 101),(R u89 Z1281 89)⟩,⟨(R u96 Z1547 96),Z3388,(R Z7100 u105 105),(R u96 Z1547 96)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),(R u9 Z2093 9),Z3857,Z7509⟩,⟨(R u116 Z1034 116),(R u112 Z2432 112),(R Z6423 u105 105),(R Z7670 u105 105)⟩,⟨(R (R Z1383 u11 11) u25 25),(R Z3077 u52 52),Z6947,(R (R Z1383 u11 11) u25 25)⟩,⟨(R u96 Z1603 96),Z3505,(R (R Z7145 u101 101) u105 105),(R u96 Z1603 96)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R (R Z1788 u3 3) u33 33) u51 51),Z3641,(R Z7414 u99 99)⟩,⟨(R u74 Z703 74),(R (R Z2236 u99 99) u105 105),(R u97 Z4080 97),Z7564⟩,⟨(R u118 Z1131 118),(R (R u116 (R (R Z2677 u114 114) u115 115) 116) u120 120),Z6780,(R (R Z7779 u99 99) u105 105)⟩,⟨(R u96 Z1450 96),Z3207,(R (R Z6993 u98 98) u101 101),(R u96 Z1450 96)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z1897 u5 5) u33 33),Z3704,(R Z7451 u98 98)⟩,⟨(R u48 (R u32 Z796 32) 48),Z2303,Z4915,(R (R Z7597 u99 99) u101 101)⟩,⟨(R u119 Z1194 119),(R (R Z2866 u52 52) u54 54),Z6816,(R u119 Z1194 119)⟩,⟨(R u89 Z1505 89),Z3328,Z7081,(R u89 Z1505 89)⟩⟩,⟨⟨(R u74 Z504 74),(R u48 Z2035 48),Z3773,Z7489⟩,⟨Z941,(R u112 Z2376 112),(R Z6313 u99 99),(R (R Z7644 u98 98) u101 101)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R Z2996 u114 114) u121 121),(R Z6866 u105 105),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u96 Z1557 96),Z3439,(R Z7110 u101 101),(R u96 Z1557 96)⟩⟩,⟨⟨(R u75 Z599 75),(R u9 Z2102 9),Z3866,(R (R Z7523 u98 98) u101 101)⟩,⟨Z1044,(R u112 Z2436 112),(R Z6457 u99 99),Z7687⟩,⟨(R u89 (R u75 Z1398 75) 89),(R u116 Z3092 116),Z6957,(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u96 Z1607 96),Z3519,(R Z7156 u105 105),(R u96 Z1607 96)⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z1820,Z3649,Z7421⟩,⟨(R u74 Z715 74),(R u48 Z2253 48),(R u97 Z4452 97),(R Z7569 u99 99)⟩,⟨(R u118 Z1140 118),(R u49 Z2699 49),(R Z6785 u101 101),(R Z7796 u99 99)⟩,⟨(R u96 Z1457 96),(R u119 Z3252 119),(R (R Z7002 u99 99) u105 105),(R u96 Z1457 96)⟩⟩,⟨⟨Z378,Z1931,Z3715,(R Z7458 u99 99)⟩,⟨(R u112 (R u96 Z822 96) 112),Z2313,Z4935,(R Z7604 u99 99)⟩,⟨(R u32 Z1212 32),(R u49 Z2904 49),(R Z6821 u101 101),(R u32 Z1212 32)⟩,⟨(R u89 Z1511 89),Z3351,(R Z7087 u101 101),(R u89 Z1511 89)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R u112 Z2058 112),Z3830,(R Z7494 u105 105)⟩,⟨Z967,(R u112 Z2387 112),Z6352,(R (R Z7652 u99 99) u101 101)⟩,⟨(R u89 (R u74 Z1336 74) 89),(R Z3020 u51 51),Z6887,(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u96 Z1561 96),Z3489,(R (R Z7129 u98 98) u101 101),(R u96 Z1561 96)⟩⟩,⟨⟨Z628,Z2142,Z3872,(R (R Z7531 u99 99) u101 101)⟩,⟨(R (R Z1089 u69 69) u81 81),(R u112 Z2473 112),(R Z6467 u105 105),(R (R Z7740 u98 98) u99 99)⟩,⟨(R u89 (R u75 Z1402 75) 89),Z3131,(R Z6962 u99 99),(R u89 (R u75 Z1402 75) 89)⟩,⟨(R u96 Z1643 96),Z3528,Z7172,(R u96 Z1643 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R u96 Z1652 96),Z3614,(R Z7403 u101 101)⟩,⟨(R (R Z665 u69 69) u73 73),(R (R Z2183 u98 98) u105 105),(R u97 Z3976 97),(R (R Z7539 u101 101) u105 105)⟩,⟨Z1095,(R u112 Z2483 112),Z6716,(R (R Z7752 u98 98) u105 105)⟩,⟨(R u32 Z1425 32),(R (R Z3156 u117 117) u121 121),Z6970,(R u32 Z1425 32)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u116 Z1863 116),Z3665,Z7431⟩,⟨(R u75 Z763 75),(R u112 Z2279 112),(R u97 Z4700 97),Z7577⟩,⟨(R Z1173 u55 55),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z6798 u101 101),(R Z7817 u101 101)⟩,⟨(R u89 Z1497 89),(R u48 (R u32 Z3284 32) 48),Z7035,(R u89 Z1497 89)⟩⟩,⟨⟨Z389,Z1977,Z3760,(R Z7466 u101 101)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z2343 u101 101) u105 105),(R Z5989 u98 98),(R Z7615 u105 105)⟩,⟨(R u96 Z1238 96),Z2959,(R (R Z6841 u98 98) u105 105),(R u96 Z1238 96)⟩,⟨(R u32 Z1532 32),Z3375,(R Z7097 u98 98),(R u32 Z1532 32)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R u9 Z2087 9),Z3852,(R Z7503 u99 99)⟩,⟨(R Z1014 u52 52),(R u112 Z2428 112),(R Z6411 u98 98),(R Z7664 u101 101)⟩,⟨(R u89 Z1342 89),(R (R Z3046 u115 115) u121 121),(R Z6939 u105 105),(R u89 Z1342 89)⟩,⟨(R u96 Z1600 96),Z3500,(R (R Z7137 u99 99) u101 101),(R u96 Z1600 96)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R (R Z1736 u2 2) u33 33) u50 50),Z3633,Z7410⟩,⟨Z671,Z2203,(R u97 Z4056 97),(R Z7549 u105 105)⟩,⟨(R u118 Z1125 118),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z6730,(R (R (R Z7769 u99 99) u101 101) u105 105)⟩,⟨(R u96 Z1444 96),(R Z3184 u54 54),Z6979,(R u96 Z1444 96)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z1879,Z3697,(R (R Z7445 u98 98) u101 101)⟩,⟨Z777,(R u112 Z2287 112),Z4740,(R Z7594 u98 98)⟩,⟨Z1188,(R (R u119 (R Z2837 u117 117) 119) u120 120),(R Z6809 u99 99),Z7852⟩,⟨Z1502,Z3318,(R Z7073 u99 99),Z1502⟩⟩,⟨⟨Z405,(R u119 Z2013 119),Z3767,Z7486⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R u48 Z2359 48),(R Z6131 u98 98),Z7631⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z2984,(R (R Z6849 u99 99) u105 105),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u96 Z1548 96),Z3397,Z7104,(R u96 Z1548 96)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z2095,Z3860,Z7510⟩,⟨(R u116 Z1035 116),(R u112 Z2433 112),Z6441,(R Z7671 u105 105)⟩,⟨(R u89 (R u75 Z1389 75) 89),(R u116 Z3080 116),(R Z6950 u99 99),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u96 Z1604 96),Z3506,(R Z7149 u101 101),(R u96 Z1604 96)⟩⟩⟩,⟨⟨⟨Z247,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3642,(R Z7415 u101 101)⟩,⟨(R u74 Z704 74),(R u48 Z2243 48),(R u97 Z4104 97),Z7565⟩,⟨(R u118 Z1134 118),(R u116 (R (R Z2678 u114 114) u115 115) 116),Z6781,(R (R Z7780 u99 99) u105 105)⟩,⟨(R u96 Z1451 96),Z3211,(R (R Z6994 u98 98) u105 105),(R u96 Z1451 96)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1924,Z3706,(R Z7452 u98 98)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2306,Z4924,(R (R Z7598 u99 99) u105 105)⟩,⟨Z1195,(R u49 Z2895 49),Z6817,Z1195⟩,⟨Z1508,Z3333,Z7083,Z1508⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R u48 Z2039 48),Z3774,(R Z7491 u98 98)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u112 Z2378 112),(R Z6315 u99 99),(R (R Z7645 u98 98) u105 105)⟩,⟨Z1307,(R (R Z2997 u114 114) u121 121),(R Z6867 u105 105),Z1307⟩,⟨(R u96 Z1558 96),Z3456,(R Z7111 u105 105),(R u96 Z1558 96)⟩⟩,⟨⟨(R u74 Z605 74),(R Z2104 u33 33),Z3868,(R (R Z7524 u98 98) u105 105)⟩,⟨(R (R Z1065 u5 5) u17 17),(R u112 Z2437 112),(R Z6461 u101 101),(R (R (R Z7733 u98 98) u99 99) u101 101)⟩,⟨(R u89 Z1399 89),Z3101,Z6958,(R u89 Z1399 89)⟩,⟨(R u96 Z1608 96),Z3521,(R Z7157 u105 105),(R u96 Z1608 96)⟩⟩⟩,⟨⟨⟨Z287,Z1822,Z3651,Z7422⟩,⟨Z721,(R u48 Z2255 48),(R u97 Z4652 97),(R Z7570 u101 101)⟩,⟨(R u118 Z1141 118),(R u49 Z2700 49),(R Z6786 u105 105),(R (R Z7800 u101 101) u105 105)⟩,⟨(R u96 Z1458 96),(R u119 Z3255 119),(R Z7008 u99 99),(R u96 Z1458 96)⟩⟩,⟨⟨Z380,(R Z1950 u54 54),Z3722,(R Z7459 u99 99)⟩,⟨(R u112 (R u96 Z823 96) 112),Z2314,Z5036,(R (R Z7605 u101 101) u105 105)⟩,⟨(R u32 Z1221 32),(R u49 Z2907 49),(R Z6822 u105 105),(R u32 Z1221 32)⟩,⟨Z1516,Z3352,(R Z7088 u105 105),Z1516⟩⟩,⟨⟨(R u75 Z544 75),(R u112 Z2061 112),Z3831,Z7498⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u112 Z2388 112),(R Z6368 u99 99),(R (R Z7653 u99 99) u105 105)⟩,⟨(R u89 Z1337 89),(R Z3021 u51 51),(R Z6891 u98 98),(R u89 Z1337 89)⟩,⟨(R u32 Z1573 32),Z3491,(R (R Z7130 u98 98) u105 105),(R u32 Z1573 32)⟩⟩,⟨⟨(R u9 Z630 9),Z2144,Z3874,(R (R Z7532 u99 99) u105 105)⟩,⟨(R (R Z1090 u81 81) u117 117),(R u112 Z2474 112),Z6481,(R (R (R Z7741 u98 98) u101 101) u105 105)⟩,⟨(R u32 Z1414 32),Z3134,(R Z6963 u101 101),(R u32 Z1414 32)⟩,⟨(R u96 Z1644 96),Z3536,Z7398,(R u96 Z1644 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14809 ok14809)
