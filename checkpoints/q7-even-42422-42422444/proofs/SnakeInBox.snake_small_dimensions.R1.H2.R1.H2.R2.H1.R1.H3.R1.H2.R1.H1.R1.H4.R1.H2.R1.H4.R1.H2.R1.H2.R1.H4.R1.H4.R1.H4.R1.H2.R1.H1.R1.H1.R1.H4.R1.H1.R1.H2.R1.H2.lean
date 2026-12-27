import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s20421 : Store4 := (node (node (node (node (node (node (lf 122889) (lf 7896107275837910876200) (lf 122889) (lf 122889)) (node (lf 134153036562613) (lf 107761535320076) (lf 134153036562613) (lf 134153036562613)) (lf 16846119115) (lf 3473689)) (node (node (lf 30238650343447) (lf 8855392018564662329398) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091053) (lf 15972810772) (lf 16980091053) (lf 16980091053)) (lf 66528037642313) (lf 3195219)) (node (node (lf 11745435815) (lf 1157552657113350158) (lf 11745435815) (lf 11745435815)) (node (lf 1044953874766045320) (lf 8781397866791225835556) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 111225898279994892218925104) (lf 5756068777307456864272)) (node (node (lf 8707655931444491223180) (lf 17248993398) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027432137) (lf 9003083058147849257002) (lf 14027432137) (lf 14027432137)) (lf 139654822838458) (lf 9298122867041077215256))) (node (node (node (lf 109962438246537) (lf 9298239969427482083368) (lf 109962438246537) (lf 109962438246537)) (node (lf 135252682408119) (lf 9076861010750892507148) (lf 135252682408119) (lf 135252682408119)) (lf 14832738461) (lf 3326247)) (node (node (lf 1794205) (lf 9372062984415078187066) (lf 1794205) (lf 1794205)) (node (lf 12819292335) (lf 91264968343574) (lf 12819292335) (lf 12819292335)) (lf 7449976939) (lf 3195235)) (node (node (lf 92919941079177) (lf 8657453078) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710789) (lf 11140481062) (lf 59928551710789) (lf 59928551710789)) (lf 139104933028021) (lf 7600815242275805528080)) (node (node (lf 131403519221931) (lf 78074452492296) (lf 131403519221931) (lf 131403519221931)) (node (lf 64327135043605) (lf 111063828348996) (lf 64327135043605) (lf 64327135043605)) (lf 69827243729007) (lf 9371702679952213475356))) (node (node (node (lf 112160656195725) (lf 9371783754641110941742) (lf 112160656195725) (lf 112160656195725)) (node (lf 16711622825) (lf 129751902421006) (lf 16711622825) (lf 16711622825)) (lf 14967038159) (lf 3309875)) (node (node (lf 12819095695) (lf 9372062995410194464846) (lf 12819095695) (lf 12819095695)) (node (lf 1548465) (lf 5503336470) (lf 1548465) (lf 1548465)) (lf 13429788193594314407980) (lf 3482023)) (node (node (lf 1342130966160048171) (lf 11141390374) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 130306155323533) (lf 8781559997477323096102) (lf 130306155323533) (lf 130306155323533)) (lf 1684415537855774774) (lf 7822338300747308433424)) (node (node (lf 1450033) (lf 107761266884616) (lf 1450033) (lf 1450033)) (node (lf 14899937495) (lf 135253487173706) (lf 14899937495) (lf 14899937495)) (lf 1056895) (lf 7896161312436369653788))) (node (node (node (lf 9346855575561) (lf 9371765743541136310324) (lf 9346855575561) (lf 9346855575561)) (node (lf 1126004373065261226) (lf 135247849242644) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 1810641) (lf 3178821)) (node (node (lf 1315079681447624741) (lf 17248092168) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14228750533) (lf 16509747222) (lf 14228750533) (lf 14228750533)) (lf 13503584177088541573166) (lf 3187075)) (node (node (lf 90673421238059478307651596) (lf 130849266090017) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131406606491791) (lf 111062083518506) (lf 131406606491791) (lf 131406606491791)) (lf 9445854497302006923448) (lf 6715371531134182948888)) (node (node (lf 16174686353) (lf 76969169551372) (lf 16174686353) (lf 16174686353)) (node (lf 14564384969) (lf 137454792163436) (lf 14564384969) (lf 14564384969)) (lf 3244301) (lf 8855337962174994251806)))) (node (node (node (node (lf 319503) (lf 7896134297435675148328) (lf 319503) (lf 319503)) (node (lf 65424767508519) (lf 9224254819355742208012) (lf 65424767508519) (lf 65424767508519)) (lf 8389369941) (lf 3391773)) (node (node (lf 47832447000599) (lf 8855401025763917086774) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341807) (lf 1098989367538040852) (lf 4228341807) (lf 4228341807)) (lf 1621361844068098120) (lf 3342675)) (node (node (lf 1384489) (lf 1157560353694859278) (lf 1384489) (lf 1384489)) (node (lf 58829979623499) (lf 107763145932836) (lf 58829979623499) (lf 58829979623499)) (lf 9445818464107209818288) (lf 7600743184681767469072)) (node (node (lf 1433647) (lf 141303216980050) (lf 1433647) (lf 1433647)) (node (lf 14027399313) (lf 1071964470836232242) (lf 14027399313) (lf 14027399313)) (lf 114852675792889672658419804) (lf 9372062965723380514840))) (node (node (node (lf 24740957921293) (lf 7896134299634698403884) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655833) (lf 78070828679182) (lf 3825655833) (lf 3825655833)) (lf 8523604059) (lf 3522857)) (node (node (lf 14698373279) (lf 8855392028460266979400) (lf 14698373279) (lf 14698373279)) (node (lf 516129) (lf 882798990016725014) (lf 516129) (lf 516129)) (lf 8255299691) (lf 3342691)) (node (node (lf 97318121808009) (lf 2105366) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928551661581) (lf 8560172046994641551398) (lf 59928551661581) (lf 59928551661581)) (lf 138555110105268) (lf 7379481334988652527632)) (node (node (lf 131403384971431) (lf 1071931485487005704) (lf 131403384971431) (lf 131403384971431)) (node (lf 120960776315076) (lf 130855037943876) (lf 120960776315076) (lf 120960776315076)) (lf 115457138711701987074490430) (lf 8855220867485170778140))) (node (node (node (lf 25840603766799) (lf 9298059828740921819182) (lf 25840603766799) (lf 25840603766799)) (node (lf 34638576115755) (lf 137448483930126) (lf 34638576115755) (lf 34638576115755)) (lf 17114587295) (lf 3522871)) (node (node (lf 999903581619609742) (lf 9298140915524447191126) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1515681) (lf 137447141163030) (lf 1515681) (lf 1515681)) (lf 139104127393965) (lf 3277173)) (node (node (lf 102266259734699) (lf 141298384912422) (lf 102266259734699) (lf 102266259734699)) (node (lf 8707854109071898083468) (lf 1071947978161930278) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 66528440393833) (lf 9298239956233342550032)) (node (node (lf 3288670225) (lf 127552476479496) (lf 3288670225) (lf 3288670225)) (node (lf 16510599383) (lf 15972810834) (lf 16510599383) (lf 16510599383)) (lf 2105599) (lf 9298239962830412316700))) (node (node (node (lf 79724190736521) (lf 7379535399074901999670) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094074909) (lf 882798990016725012) (lf 4094074909) (lf 4094074909)) (lf 1777825) (lf 3457353)) (node (node (lf 99517413531813) (lf 1157559253780561928) (lf 99517413531813) (lf 99517413531813)) (node (lf 57730333745161) (lf 1071967769371164694) (lf 57730333745161) (lf 57730333745161)) (lf 132507191861423) (lf 3391869)) (node (node (lf 95119232770189) (lf 13153894433) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 130853293113386) (lf 1712209) (lf 1712209)) (lf 69827377979451) (lf 9297942723055982067736)) (node (node (lf 168229171806259) (lf 9395421196) (lf 168229171806259) (lf 168229171806259)) (node (lf 16711885001) (lf 135256305746036) (lf 16711885001) (lf 16711885001)) (lf 3408145) (lf 7822203205952626606120)))) (node (node (node (node (lf 40133852274697) (lf 7896161319033439420456) (lf 40133852274697) (lf 40133852274697)) (node (lf 65424633258023) (lf 129751768203276) (lf 65424633258023) (lf 65424633258023)) (lf 8389369885) (lf 3522847)) (node (node (lf 84628054252200188107210760) (lf 9372062982216054931510) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228309023) (lf 1062939679260966934) (lf 4228309023) (lf 4228309023)) (lf 16712081641) (lf 3375457)) (node (node (lf 57727649128485) (lf 141302814277652) (lf 57727649128485) (lf 57727649128485)) (node (lf 1486246157188972619) (lf 129753378816036) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 68727597867093) (lf 6198808649475800924176)) (node (node (lf 61026049810471) (lf 1157560359734657128) (lf 61026049810471) (lf 61026049810471)) (node (lf 185823505580115) (lf 15570108466) (lf 185823505580115) (lf 185823505580115)) (lf 114852675792886373586534460) (lf 7895918118056491204636))) (node (node (node (lf 1206988891270283277) (lf 7896026214343152943150) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 8120639529) (lf 9076545759876487626766) (lf 8120639529) (lf 8120639529)) (lf 6376054815) (lf 3309867)) (node (node (lf 10478164998020239958036) (lf 9298239987019668127816) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 401441) (lf 1044928579017981974) (lf 401441) (lf 401441)) (lf 8255266859) (lf 3244397)) (node (node (lf 128104447385737) (lf 141303619682326) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724082829) (lf 11140743206) (lf 114912724082829) (lf 114912724082829)) (lf 2023543) (lf 9297978747454954586128)) (node (node (lf 105015105872015) (lf 91268592222216) (lf 105015105872015) (lf 105015105872015)) (node (lf 1098999269854716100) (lf 1044942872669470788) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 140204578824415) (lf 8855256896282189807644))) (node (node (node (lf 113811198713999) (lf 9298113871936450363438) (lf 113811198713999) (lf 113811198713999)) (node (lf 11585104750433446281258) (lf 107756703105044) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 729169) (lf 3350935)) (node (node (lf 270353) (lf 9372026971011221946454) (lf 270353) (lf 270353)) (node (lf 9445588753034933305504) (lf 1071964470836232214) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 138554371571884) (lf 3277175)) (node (node (lf 1417261) (lf 17248370730) (lf 1417261) (lf 1417261)) (node (lf 61028197556239) (lf 11408916522) (lf 61028197556239) (lf 61028197556239)) (lf 113643749955258445950812216) (lf 7822122132363240767512)) (node (node (lf 11879702697) (lf 135249057988616) (lf 11879702697) (lf 11879702697)) (node (lf 8120901719) (lf 129757942218856) (lf 8120901719) (lf 8120901719)) (lf 3187075) (lf 7600815249972386922526))) (node (node (node (lf 29139004497941) (lf 8855274924974350483510) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107741) (lf 409620) (lf 8389107741) (lf 8389107741)) (lf 1958121) (lf 3244363)) (node (node (lf 12080971941) (lf 1157559254048997388) (lf 12080971941) (lf 12080971941)) (node (lf 128107132035269) (lf 134148203888662) (lf 128107132035269) (lf 128107132035269)) (lf 1144046262788145326) (lf 3506557)) (node (node (lf 130304007577765) (lf 1157562556342026308) (lf 130304007577765) (lf 130304007577765)) (node (lf 7583965261) (lf 8707773023381373927466) (lf 7583965261) (lf 7583965261)) (lf 69827243499579) (lf 7822320290746845429784)) (node (node (lf 64324987412501) (lf 93467883945996) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278219) (lf 9224434997425697816650) (lf 51133398278219) (lf 51133398278219)) (lf 3522833) (lf 6863008542915004121128)))) (node (node (node (node (lf 110512261177481) (lf 8855401018067335692328) (lf 110512261177481) (lf 110512261177481)) (node (lf 93694038668630720082395158) (lf 137448349712396) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14832804045) (lf 3326245)) (node (node (lf 972878685320454280) (lf 9150548933142830039098) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819325111) (lf 91262820859926) (lf 12819325111) (lf 12819325111)) (lf 15638012073) (lf 3490145)) (node (node (lf 89464347826477860678582280) (lf 141303753916436) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14631403723) (lf 137449960325156) (lf 14631403723) (lf 14631403723)) (lf 1675407239156768852) (lf 6198817656675055681552)) (node (node (lf 91276186993368266130636814) (lf 1157562559160598638) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327135158341) (lf 16509747250) (lf 64327135158341) (lf 64327135158341)) (lf 9445872513900345000124) (lf 7600815248872875294748))) (node (node (node (lf 112710479126669) (lf 8043618181331607306286) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416622761) (lf 8781532962685419290638) (lf 12416622761) (lf 12416622761)) (lf 14967070935) (lf 3506479)) (node (node (lf 52228882882575) (lf 9150548944137946316878) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564857) (lf 1125993373518610454) (lf 1564857) (lf 1564857)) (lf 68727060930605) (lf 3342703)) (node (node (lf 1400875) (lf 141298384650278) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 134151559610406) (lf 121509793849485) (lf 121509793849485)) (lf 69826975031351) (lf 7896107262643771342864)) (node (node (lf 8781442908838841073806) (lf 93467615510536) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 65426781003799) (lf 127556905664586) (lf 65426781003799) (lf 65426781003799)) (lf 9445881521099734106302) (lf 9371846795140289593372))) (node (node (node (lf 113261375783055) (lf 9371909855430677545006) (lf 113261375783055) (lf 113261375783055)) (node (lf 12819325099) (lf 127550328324116) (lf 12819325099) (lf 12819325099)) (lf 1827033) (lf 3473729)) (node (node (lf 1319057) (lf 9372081028500401651824) (lf 1319057) (lf 1319057)) (node (lf 178126521466949) (lf 15570108438) (lf 178126521466949) (lf 178126521466949)) (lf 69826572574767) (lf 3424633)) (node (node (lf 59927477723179) (lf 5503336481) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912858300559) (lf 8707746001783609655338) (lf 114912858300559) (lf 114912858300559)) (lf 136905775554777) (lf 6420178589958019465240)) (node (node (lf 11879686289) (lf 1044909887320637448) (lf 11879686289) (lf 11879686289)) (node (lf 5973385241) (lf 137454523727976) (lf 5973385241) (lf 5973385241)) (lf 3449251) (lf 7379481342685233922078))) (node (node (node (lf 1243022086335823893) (lf 9371846809433940754486) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12685058221) (lf 13556596756) (lf 12685058221) (lf 12685058221)) (lf 1958055) (lf 3457357)) (node (node (lf 3154452519) (lf 1157516373229092878) (lf 3154452519) (lf 3154452519)) (node (lf 128106595131529) (lf 1126030756914511894) (lf 128106595131529) (lf 128106595131529)) (lf 62129722695761) (lf 3408255)) (node (node (lf 130303739076749) (lf 17248911468) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448525) (lf 1098971775352061994) (lf 14027448525) (lf 14027448525)) (lf 139654890217690) (lf 9150503878454858579992)) (node (node (lf 134702591025317) (lf 1044912086343630860) (lf 134702591025317) (lf 134702591025317)) (node (lf 16846135515) (lf 9224444023316650246252) (lf 16846135515) (lf 16846135515)) (lf 3326229) (lf 9297978760649094119464))))) (node (node (node (node (node (lf 188425) (lf 8855337967672552390696) (lf 188425) (lf 188425)) (node (lf 1098981675520925860) (lf 882782498282045452) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1126021967399051466) (lf 3490073)) (node (node (lf 47830836387863) (lf 9298113876334496874550) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091037) (lf 16375513108) (lf 16980091037) (lf 16980091037)) (lf 66528037642281) (lf 3227987)) (node (node (lf 12282306727) (lf 1157554856136638478) (lf 12282306727) (lf 12282306727)) (node (lf 8560262142083443753096) (lf 9224119724561060380708) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132507192107241) (lf 5829855753602429288464)) (node (node (lf 8707709976289488486540) (lf 16778535034) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16174948557) (lf 9224443987032766529578) (lf 16174948557) (lf 16174948557)) (lf 2072701) (lf 9371909843336049639448))) (node (node (node (lf 109962438312073) (lf 9372026945722454507560) (lf 109962438312073) (lf 109962438312073)) (node (lf 1107989974287311014) (lf 9529622542) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 16980353181) (lf 3424553)) (node (node (lf 14698373277) (lf 9372080998813587701818) (lf 14698373277) (lf 14698373277)) (node (lf 17114325175) (lf 1062940778772611094) (lf 17114325175) (lf 17114325175)) (lf 8255283307) (lf 3228003)) (node (node (lf 128104447402149) (lf 17247387670) (lf 128104447402149) (lf 128104447402149)) (node (lf 42336231399437) (lf 909818389160411174) (lf 42336231399437) (lf 42336231399437)) (lf 136905641074869) (lf 7895963147455695224848)) (node (node (lf 97318524477583) (lf 765686706262409224) (lf 97318524477583) (lf 97318524477583)) (node (lf 102762974726248130400518164) (lf 13154009156) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 69826975227967) (lf 7822194192156302082076))) (node (node (node (lf 112161729937549) (lf 7600959373956556062766) (lf 112161729937549) (lf 112161729937549)) (node (lf 16711622809) (lf 130851414065166) (lf 16711622809) (lf 16711622809)) (lf 17114587351) (lf 3326259)) (node (node (lf 14966579343) (lf 9372081009808703979598) (lf 14966579343) (lf 14966579343)) (node (lf 1548449) (lf 127550328553494) (lf 1548449) (lf 1548449)) (lf 13429734148749316948012) (lf 3506545)) (node (node (lf 1342130966965354539) (lf 11141128230) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 121509793800333) (lf 9076707902657212792870) (lf 121509793800333) (lf 121509793800333)) (lf 17114800375) (lf 9298086833846011674640)) (node (node (lf 3288719401) (lf 8781532959386884407304) (lf 3288719401) (lf 3288719401)) (node (lf 135254830153943) (lf 137452510462026) (lf 135254830153943) (lf 135254830153943)) (lf 1056893) (lf 8855392004271011168284))) (node (node (node (lf 82209907429036952849072140) (lf 9371846808334429126708) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124085) (lf 137447140933652) (lf 4094124085) (lf 4094124085)) (lf 2105565) (lf 3260741)) (node (node (lf 160531650773029) (lf 141296371646472) (lf 160531650773029) (lf 160531650773029)) (node (lf 1646665) (lf 16778215446) (lf 1646665) (lf 1646665)) (lf 13503521126143666798638) (lf 3219847)) (node (node (lf 97318390292645) (lf 141303216980018) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071978771065200842) (lf 11409178666) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 9445854496202495295672) (lf 7895963151853741735960)) (node (node (lf 32439284441139) (lf 9395404812) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564368585) (lf 134156391448686) (lf 14564368585) (lf 14564368585)) (lf 3293453) (lf 9298239963929923944478)))) (node (node (node (node (lf 319511) (lf 8855364989270316662824) (lf 319511) (lf 319511)) (node (lf 34638307680295) (lf 111060070252556) (lf 34638307680295) (lf 34638307680295)) (lf 6241820701) (lf 3490077)) (node (node (lf 47832447049751) (lf 9371927874227233570870) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341791) (lf 747687700647411734) (lf 4228341791) (lf 4228341791)) (lf 1621361844068098088) (lf 3391829)) (node (node (lf 31338833174565) (lf 1157562552718147598) (lf 31338833174565) (lf 31338833174565)) (node (lf 12175328519692063703115) (lf 111061680865316) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 9445818464106941382832) (lf 7822104113566684741648)) (node (node (lf 26941189349415) (lf 1157554862176436328) (lf 26941189349415) (lf 26941189349415)) (node (lf 16174948497) (lf 1107993268392067122) (lf 16174948497) (lf 16174948497)) (lf 114852675792889672658419772) (lf 9372080980121890029592))) (node (node (node (lf 42333143965709) (lf 9371909854331165917228) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639543) (lf 1125977980355657742) (lf 8120639543) (lf 8120639543)) (lf 6376087583) (lf 3162411)) (node (node (lf 1794235) (lf 9298113886230101524552) (lf 1794235) (lf 1794235)) (node (lf 499761) (lf 11408850966) (lf 499761) (lf 499761)) (lf 7449960523) (lf 3178857)) (node (node (lf 128104984289445) (lf 5503197206) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344827939109294114897932) (lf 8707745999584586399782) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 136355885252788) (lf 7895990169053459496976)) (node (node (lf 105015105904783) (lf 882780298318888968) (lf 105015105904783) (lf 105015105904783)) (node (lf 134155184308437) (lf 134153572876356) (lf 134155184308437) (lf 134155184308437)) (lf 140204578889967) (lf 9297942725255005323292))) (node (node (node (lf 43432789811215) (lf 7896134300734210031662) (lf 43432789811215) (lf 43432789811215)) (node (lf 67623924949035) (lf 1071934784022396942) (lf 67623924949035) (lf 67623924949035)) (lf 778333) (lf 3359035)) (node (node (lf 270367) (lf 9371927891819419615318) (lf 270367) (lf 270367)) (node (lf 2105529) (lf 13153894422) (lf 2105529) (lf 2105529)) (lf 138554573168844) (lf 3342709)) (node (node (lf 11678351531) (lf 1157554857747251238) (lf 11678351531) (lf 11678351531)) (node (lf 1695823) (lf 1098969576328806438) (lf 1695823) (lf 1695823)) (lf 66528440393785) (lf 9372080975723843518480)) (node (node (lf 7583703081) (lf 129751499767816) (lf 7583703081) (lf 7583703081)) (node (lf 1777753) (lf 16375513170) (lf 1777753) (lf 1777753)) (lf 2105597) (lf 9372026939125384740892))) (node (node (node (lf 7674638256168252850316) (lf 7527109351664846848054) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107765) (lf 11408850964) (lf 8389107765) (lf 8389107765)) (lf 2105553) (lf 3490121)) (node (node (lf 98967590600869) (lf 1157552656979132428) (lf 98967590600869) (lf 98967590600869)) (node (lf 12101460473106039078920) (lf 1126010965704917014) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 17114718415) (lf 3416479)) (node (node (lf 130303739125925) (lf 13154394180) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465225) (lf 134151828045866) (lf 5436465225) (lf 5436465225)) (lf 68727732002875) (lf 8855256894083166552088)) (node (node (lf 1482805) (lf 1062926485121318924) (lf 1482805) (lf 1482805)) (node (lf 14564270233) (lf 137455329034356) (lf 14564270233) (lf 14564270233)) (lf 3440913) (lf 7895990182247599030312)))) (node (node (node (node (lf 40134926016521) (lf 8855392010868080934952) (lf 40134926016521) (lf 40134926016521)) (node (lf 65424633258007) (lf 130851279847436) (lf 65424633258007) (lf 65424633258007)) (lf 14832853205) (lf 3178789)) (node (node (lf 84628054252200188107194376) (lf 9372080996614564446262) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8523341879) (lf 1071946878649925654) (lf 8523341879) (lf 8523341879)) (lf 16175145129) (lf 3408225)) (node (node (lf 57728185999397) (lf 141303082745876) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410416455883) (lf 130852890460196) (lf 120410416455883) (lf 120410416455883)) (lf 68727597867061) (lf 7822122127965194256400)) (node (node (lf 61027123585067) (lf 1157560360003092588) (lf 61027123585067) (lf 61027123585067)) (node (lf 185823505596499) (lf 15838576690) (lf 185823505596499) (lf 185823505596499)) (lf 139105067245805) (lf 8855148809891132719132))) (node (node (node (lf 1207006484530069517) (lf 9150404811357684154414) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8120639513) (lf 93468018163726) (lf 8120639513) (lf 8120639513)) (lf 8523604047) (lf 3326251)) (node (node (lf 10478164998020239958028) (lf 9372081006510169096264) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1056817) (lf 1062942977795899414) (lf 1056817) (lf 1056817)) (lf 7181262891) (lf 3211631)) (node (node (lf 8560118009301034123428) (lf 141303753916438) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121509793849541) (lf 127554489745446) (lf 121509793849541) (lf 121509793849541)) (lf 69827109511255) (lf 9371765723749927010320)) (node (node (lf 131404458745999) (lf 7453232278088559411208) (lf 131404458745999) (lf 131404458745999)) (node (lf 65426915254355) (lf 8781713136357328388164) (lf 65426915254355) (lf 65426915254355)) (lf 140204578824383) (lf 9297978754052024352796))) (node (node (node (lf 113811198828687) (lf 8855401021365870575662) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685107371) (lf 180244) (lf 12685107371) (lf 12685107371)) (lf 663585) (lf 3375425)) (node (node (lf 1319071) (lf 9372081014206750490710) (lf 1319071) (lf 1319071)) (node (lf 1613893) (lf 1098986069003108374) (lf 1613893) (lf 1613893)) (lf 1135039063399170220) (lf 3309943)) (node (node (lf 59926672416811) (lf 1157555957527330858) (lf 59926672416811) (lf 59926672416811)) (node (lf 100949364644900102929465358) (lf 909820588183666730) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 113643749955258445145505848) (lf 7895909108658213191704)) (node (node (lf 11879702673) (lf 137448081276936) (lf 11879702673) (lf 11879702673)) (node (lf 5973401625) (lf 130857453863016) (lf 5973401625) (lf 5973401625)) (lf 3252619) (lf 7822176178857304195102))) (node (node (node (lf 46731190542357) (lf 9150422830154240180278) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107381) (lf 135247849472020) (lf 12685107381) (lf 12685107381)) (lf 2023657) (lf 3293515)) (node (node (lf 12081004709) (lf 1157562552583929868) (lf 12081004709) (lf 12081004709)) (node (lf 114912455598217) (lf 137447141425174) (lf 114912455598217) (lf 114912455598217)) (lf 1974385) (lf 3539325)) (node (node (lf 130304007577741) (lf 17248632906) (lf 130304007577741) (lf 130304007577741)) (node (lf 7583965257) (lf 8781559999676346351658) (lf 7583965257) (lf 7583965257)) (lf 13946306040904549089338) (lf 8855337958876459368472)) (node (node (lf 64325524299797) (lf 882782497342373900) (lf 64325524299797) (lf 64325524299797)) (node (lf 52232909905995) (lf 9224444004624952574026) (lf 52232909905995) (lf 52232909905995)) (lf 3178773) (lf 7379517376979811090472)))) (node (node (node (node (lf 110512261243017) (lf 9150548923247225389096) (lf 110512261243017) (lf 110512261243017)) (node (lf 93696104730989123407757334) (lf 1062926485121810444) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16980353237) (lf 3211559)) (node (node (lf 972878685320454280) (lf 9298122885732774887482) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819325103) (lf 882796790993436694) (lf 12819325103) (lf 12819325103)) (lf 132506789159081) (lf 3514795)) (node (node (lf 89464347826477860678565896) (lf 141298250317846) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14631420107) (lf 93469628776486) (lf 14631420107) (lf 14631420107)) (lf 1675407239156768820) (lf 7379409277394614468624)) (node (node (lf 91277957943850287122169870) (lf 1157562559697469558) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 46734814781461) (lf 16778215474) (lf 46734814781461) (lf 46734814781461)) (lf 9445872513899808129212) (lf 7822176177757792567324))) (node (node (node (lf 112711552868493) (lf 8855274920576303972398) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416622745) (lf 111060204470286) (lf 12416622745) (lf 12416622745)) (lf 14967070927) (lf 3162419)) (node (node (lf 10551960982613844549654) (lf 9298122896727891165262) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1564849) (lf 107756703334422) (lf 1564849) (lf 1564849)) (lf 62129722466349) (lf 3375473)) (node (node (lf 32438747504683) (lf 882796790993436705) (lf 32438747504683) (lf 32438747504683)) (node (lf 130305886871693) (lf 135251071254566) (lf 130305886871693) (lf 130305886871693)) (lf 1684415537923154006) (lf 8855337954478412857360)) (node (node (lf 8781505959783715651726) (lf 882780298319118344) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 65427317907479) (lf 129755928952906) (lf 65427317907479) (lf 65427317907479)) (lf 9445881521099733975230) (lf 7822338307344378200092))) (node (node (node (lf 927837191354318991) (lf 9298239972726016966702) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 138001528610987) (lf 129749620015124) (lf 138001528610987) (lf 138001528610987)) (lf 1827025) (lf 3506497)) (node (node (lf 1351717) (lf 9372081032898448162936) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 15838576662) (lf 117111747322053) (lf 117111747322053)) (lf 62129856700463) (lf 3449251)) (node (node (lf 59926403964941) (lf 8657715250) (lf 59926403964941) (lf 59926403964941)) (node (lf 131406606491851) (lf 8781532978078582079530) (lf 131406606491851) (lf 131406606491851)) (lf 136905775554745) (lf 7600770210677578252312)) (node (node (lf 16174686381) (lf 1071931485487513608) (lf 16174686381) (lf 16174686381)) (node (lf 8120901705) (lf 130857722298476) (lf 8120901705) (lf 8120901705)) (lf 3482023) (lf 7895990176750040891422))) (node (node (node (lf 1243039678521868309) (lf 9371864823832450269238) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12685058205) (lf 671764) (lf 12685058205) (lf 12685058205)) (lf 2023591) (lf 3359055)) (node (node (lf 3691323431) (lf 141296774037518) (lf 3691323431) (lf 3691323431)) (node (lf 128107668906121) (lf 1126035154961088534) (lf 128107668906121) (lf 128107668906121)) (lf 62129722695729) (lf 3473791)) (node (node (lf 130304812884109) (lf 17248927854) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027448521) (lf 1125993373518938154) (lf 14027448521) (lf 14027448521)) (lf 139654890217658) (lf 8855364980474223640600)) (node (node (lf 134702859460773) (lf 1062926485121548300) (lf 134702859460773) (lf 134702859460773)) (lf 138003676356811) (lf 3375385) (lf 9371765736944066543656))))) (node (node (node (node (node (lf 319497) (lf 9298059825442386935848) (lf 319497) (lf 319497)) (node (lf 1499191) (lf 8707745985290935238668) (lf 1499191) (lf 1499191)) (lf 6241869909) (lf 3522841)) (node (node (lf 3691192343) (lf 9371900852629469298742) (lf 3691192343) (lf 3691192343)) (node (lf 1564735) (lf 16509747220) (lf 1564735) (lf 1564735)) (lf 62129453998121) (lf 3277139)) (node (node (lf 12282355879) (lf 1157555955648282638) (lf 12282355879) (lf 12282355879)) (node (lf 1663051) (lf 93469494558756) (lf 1663051) (lf 1663051)) (lf 132507192107185) (lf 6420151563962208682000)) (node (node (lf 8707709974640019669132) (lf 17249026170) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432081) (lf 9224471008630530801706) (lf 14027432081) (lf 14027432081)) (lf 68727732084845) (lf 9298239960631389061144))) (node (node (node (lf 900812294652559497) (lf 9372080988917983051816) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3825655861) (lf 1071934784021889038) (lf 3825655861) (lf 3825655861)) (lf 1826911) (lf 3457321)) (node (node (lf 1532063) (lf 8855365006862502707272) (lf 1532063) (lf 1532063)) (node (lf 17114325167) (lf 1125991174495322134) (lf 17114325167) (lf 17114325167)) (lf 7315742795) (lf 3260771)) (node (node (lf 101716168335497) (lf 270358) (lf 101716168335497) (lf 101716168335497)) (node (lf 59929625469003) (lf 107763280150566) (lf 59929625469003) (lf 59929625469003)) (lf 139104664330421) (lf 9297915697060171284496)) (node (node (lf 105015105904807) (lf 9126969352) (lf 105015105904807) (lf 105015105904807)) (node (lf 134704738771141) (lf 127556503011396) (lf 134704738771141) (lf 134704738771141)) (lf 115457138711704186634616894) (lf 7600842270470639566876))) (node (node (node (lf 112161730035853) (lf 7896107279136445759534) (lf 112161730035853) (lf 112161730035853)) (node (lf 1531963) (lf 134149948997646) (lf 1531963) (lf 1531963)) (lf 17114587343) (lf 3391797)) (node (node (lf 14966841503) (lf 9298239993616737894484) (lf 14966841503) (lf 14966841503)) (node (lf 2105533) (lf 129749620244502) (lf 2105533) (lf 2105533)) (lf 13429788191944845393964) (lf 3539313)) (node (node (lf 1342130966965370923) (lf 17248337958) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 130305886822541) (lf 1044926379995054118) (lf 130305886822541) (lf 130305886822541)) (lf 1144050661371592886) (lf 8855391997673941401616)) (node (node (lf 7583703087) (lf 111059801817096) (lf 7583703087) (lf 7583703087)) (node (lf 16510550231) (lf 15570108498) (lf 16510550231) (lf 16510550231)) (lf 1056889) (lf 9371900838335818137628))) (node (node (node (lf 82209907429036952849072136) (lf 9371909858729212428340) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124077) (lf 11006148628) (lf 4094124077) (lf 4094124077)) (lf 1777873) (lf 3293509)) (node (node (lf 160532187643941) (lf 1157552656710696968) (lf 160532187643941) (lf 160532187643941)) (node (lf 57730333745221) (lf 111056177938454) (lf 57730333745221) (lf 57730333745221)) (lf 17114734831) (lf 3244411)) (node (node (lf 130304007577771) (lf 141303619682354) (lf 130304007577771) (lf 130304007577771)) (node (lf 999913480378728590) (lf 127554758180906) (lf 999913480378728590) (lf 999913480378728590)) (lf 2056315) (lf 7600842268271616311320)) (node (node (lf 168228903354419) (lf 1071933684510261260) (lf 168228903354419) (lf 168228903354419)) (node (lf 16711885013) (lf 135255903092846) (lf 16711885013) (lf 16711885013)) (lf 3326221) (lf 9372080983420424912926)))) (node (node (node (node (lf 1122313) (lf 9298086847040151207976) (lf 1122313) (lf 1122313)) (node (lf 65425170161715) (lf 9395912716) (lf 65425170161715) (lf 65425170161715)) (lf 8389369933) (lf 3359007)) (node (node (lf 5838921751) (lf 9298239977124063477814) (lf 5838921751) (lf 5838921751)) (node (lf 8523341883) (lf 11006148630) (lf 8523341883) (lf 8523341883)) (lf 1621357445551554600) (lf 3359063)) (node (node (lf 22542605918217) (lf 17247158292) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486246156383649867) (lf 11006525476) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 9445818463007429755056) (lf 7895891089861657165840)) (node (node (lf 61026184060971) (lf 1157555961688080488) (lf 61026184060971) (lf 61026184060971)) (node (lf 50033618231379) (lf 13556596786) (lf 50033618231379) (lf 50033618231379)) (lf 114852675792889672658288700) (lf 6715326497336932417564))) (node (node (node (lf 42334217707533) (lf 9372080991117006307372) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825639465) (lf 90169483231246) (lf 3825639465) (lf 3825639465)) (lf 6376054863) (lf 3244331)) (node (node (lf 119859250970780) (lf 8855401035659521736776) (lf 119859250970780) (lf 119859250970780)) (node (lf 466993) (lf 909820588183601174) (lf 466993) (lf 466993)) (lf 7449960491) (lf 3211625)) (node (node (lf 101716168319113) (lf 141302814277654) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912724082885) (lf 8781532975879558823974) (lf 114912724082885) (lf 114912724082885)) (lf 138554908508340) (lf 8855220860888101011472)) (node (node (lf 131404458746027) (lf 9126985736) (lf 131404458746027) (lf 131404458746027)) (node (lf 134154915848388) (lf 135253084520516) (lf 134154915848388) (lf 134154915848388)) (lf 140204578889951) (lf 7822239228152575868956))) (node (node (node (lf 43433863553039) (lf 9298086850338686091310) (lf 43433863553039) (lf 43433863553039)) (node (lf 11585104751533025091634) (lf 93461307113492) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 778273) (lf 3391803)) (node (node (lf 270365) (lf 9150666042126304673878) (lf 270365) (lf 270365)) (node (lf 2105521) (lf 107757643005974) (lf 2105521) (lf 2105521)) (lf 138554573168812) (lf 3211639)) (node (node (lf 12483657899) (lf 1157559255793827878) (lf 12483657899) (lf 12483657899)) (node (lf 61028331806795) (lf 8781713119864653971494) (lf 61028331806795) (lf 61028331806795)) (lf 66528440295513) (lf 5829873772398985314328)) (node (node (lf 7583703057) (lf 130851011411976) (lf 7583703057) (lf 7583703057)) (node (lf 5973401685) (lf 16509747282) (lf 5973401685) (lf 5973401685)) (lf 2105593) (lf 9372080982320913285148))) (node (node (node (lf 7674638256168252850312) (lf 7822257256844736544822) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094009373) (lf 93463991631892) (lf 4094009373) (lf 4094009373)) (lf 9445732885817342951584) (lf 3539273)) (node (node (lf 98967590600869) (lf 1157554856002420748) (lf 98967590600869) (lf 98967590600869)) (node (lf 12101532535098593320968) (lf 127550328815638) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 17114718383) (lf 3441021)) (node (node (lf 130303739125901) (lf 17248583748) (lf 130303739125901) (lf 130303739125901)) (node (lf 7583965263) (lf 135251339690026) (lf 7583965263) (lf 7583965263)) (lf 68727731871803) (lf 9297978751853001097240)) (node (node (lf 29140480991253) (lf 90169349013516) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711884953) (lf 137455463252086) (lf 16711884953) (lf 16711884953)) (lf 3457297) (lf 9297942731852075089960)))) (node (node (node (node (lf 40134926082057) (lf 9298113868637915480104) (lf 40134926082057) (lf 40134926082057)) (node (lf 65425170161703) (lf 134149814779916) (lf 65425170161703) (lf 65425170161703)) (lf 14832853197) (lf 3260709)) (node (node (lf 101165808427144) (lf 9371846811632964010042) (lf 101165808427144) (lf 101165808427144)) (node (lf 4228243487) (lf 1107975676205760534) (lf 4228243487) (lf 4228243487)) (lf 16712016073) (lf 3440993)) (node (node (lf 57727112224777) (lf 130849265950740) (lf 57727112224777) (lf 57727112224777)) (node (lf 119860593524939) (lf 134151425392676) (lf 119860593524939) (lf 119860593524939)) (lf 66528305913909) (lf 8855139796094808195088)) (node (node (lf 61026049810447) (lf 1157562559026380908) (lf 61026049810447) (lf 61026049810447)) (node (lf 1744981) (lf 15972810802) (lf 1744981) (lf 1744981)) (lf 139105067245757) (lf 6715371533333206204444))) (node (node (node (lf 1207006484530167821) (lf 7527109347266800336942) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12416639157) (lf 9529868302) (lf 12416639157) (lf 12416639157)) (lf 6375989279) (lf 3391789)) (node (node (lf 85837127663781805736230924) (lf 9372081008709192351820) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 96718788214909369626001440) (lf 1071950177184858134) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1941613) (lf 3244399)) (node (node (lf 8560118009301034123400) (lf 11006148641) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130305886871749) (lf 129753513033766) (lf 130305886871749) (lf 130305886871749)) (lf 69827109511223) (lf 7600959357463881646096)) (node (node (lf 7010555477762724118670) (lf 747672310437429256) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48934106587159) (lf 9224444001326417690692) (lf 48934106587159) (lf 48934106587159)) (lf 140204578693311) (lf 9371765730346996776988))) (node (node (node (lf 95668115996815) (lf 9150548926545760272430) (lf 95668115996815) (lf 95668115996815)) (node (lf 138001394393259) (lf 111055640641556) (lf 138001394393259) (lf 138001394393259)) (lf 106390194915959185433296928) (lf 3408193)) (node (node (lf 1319069) (lf 9372081016405773746266) (lf 1319069) (lf 1319069)) (node (lf 178125984563269) (lf 13556596758) (lf 178125984563269) (lf 178125984563269)) (lf 1957999) (lf 3375481)) (node (node (lf 24741897609229) (lf 409633) (lf 24741897609229) (lf 24741897609229)) (node (lf 12322920488879407095822) (lf 107763548586026) (lf 12322920488879407095822) (lf 12322920488879407095822)) (lf 113643749955257345633878072) (lf 8855139800492854706200)) (node (node (lf 16174686383) (lf 8707773004689676255240) (lf 16174686383) (lf 16174686383)) (node (lf 5973385289) (lf 134155988795496) (lf 5973385289) (lf 5973385289)) (lf 3350935) (lf 7895963155152276619294))) (node (node (node (lf 46732801155093) (lf 9297996782744185028662) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107373) (lf 13153894420) (lf 12685107373) (lf 12685107373)) (lf 1908903) (lf 3342667)) (node (node (lf 1368103) (lf 141296773791758) (lf 1368103) (lf 1368103)) (node (lf 128107668906181) (lf 1071986461069115414) (lf 128107668906181) (lf 128107668906181)) (lf 62129856946281) (lf 3359103)) (node (node (lf 103915460010125) (lf 2105426) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436416017) (lf 9224281857446180896810) (lf 5436416017) (lf 5436416017)) (lf 139105067032763) (lf 9298059816646293913624)) (node (node (lf 64324987297813) (lf 9395650572) (lf 64324987297813) (lf 64324987297813)) (node (lf 67626072694859) (lf 1071984262045827154) (lf 67626072694859) (lf 67626072694859)) (lf 3277077) (lf 7822239234749645635624)))) (node (node (node (node (lf 92369178460297) (lf 9298122875837170237480) (lf 92369178460297) (lf 92369178460297)) (node (lf 104465954168998) (lf 1071933684510769164) (lf 104465954168998) (lf 104465954168998)) (lf 14832803997) (lf 3227943)) (node (node (lf 1302685) (lf 9371909862027747311674) (lf 1302685) (lf 1302685)) (node (lf 12819325087) (lf 11140382742) (lf 12819325087) (lf 12819325087)) (lf 136904835670185) (lf 3539297)) (node (node (lf 97318121824421) (lf 141298384551958) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679437) (lf 9076563787469136674854) (lf 1679437) (lf 1679437)) (lf 1675405039931916340) (lf 7895918111459421437968)) (node (node (lf 97318524510375) (lf 76974940848136) (lf 97318524510375) (lf 97318524510375)) (node (lf 64327135158293) (lf 127550328815666) (lf 64327135158293) (lf 64327135158293)) (lf 9445872510601273245884) (lf 7895963154052764991516))) (node (node (node (lf 112711552966797) (lf 9150422825756193669166) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622837) (lf 9530130446) (lf 16711622837) (lf 16711622837)) (lf 17114587355) (lf 3195187)) (node (node (lf 10551960982613844549646) (lf 9371909873022863589454) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 2105535) (lf 409622) (lf 2105535) (lf 2105535)) (lf 68726792233005) (lf 3408241)) (node (node (lf 58827831877675) (lf 882796795087323174) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323589) (lf 137450094542886) (lf 130306155323589) (lf 130306155323589)) (lf 1684415537923153974) (lf 9298059812248247402512)) (node (node (lf 8781505959783715618958) (lf 9127215112) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12618104422856315822102) (lf 130855440597066) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 9445881518900173848766) (lf 7822347314543632957468))) (node (node (node (lf 113261375897743) (lf 9372062977818008420398) (lf 113261375897743) (lf 113261375897743)) (node (lf 16845889723) (lf 130849265860628) (lf 16845889723) (lf 16845889723)) (lf 2105567) (lf 3522881)) (node (node (lf 29140078370853) (lf 141296371138568) (lf 29140078370853) (lf 29140078370853)) (node (lf 13691846853) (lf 15972810774) (lf 13691846853) (lf 13691846853)) (lf 69826438094895) (lf 3473785)) (node (node (lf 59926672416781) (lf 141302814277682) (lf 59926672416781) (lf 59926672416781)) (node (lf 122609439694991) (lf 9002893906963499352106) (lf 122609439694991) (lf 122609439694991)) (lf 136905641238745) (lf 7895918115857467949080)) (node (node (lf 11879653521) (lf 8781713103371979554824) (lf 11879653521) (lf 11879653521)) (node (lf 8120901657) (lf 134156257230956) (lf 8120901657) (lf 8120901657)) (lf 3514795) (lf 7896026205547059920926))) (node (node (node (lf 1243039680132481045) (lf 7896134305132256542774) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16980091061) (lf 15570108436) (lf 16980091061) (lf 16980091061)) (lf 135255904026790) (lf 3457359)) (node (node (lf 3691372583) (lf 10805690382) (lf 3691372583) (lf 3691372583)) (node (lf 1044953874766045380) (lf 91270471270436) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 111225898279995991998988336) (lf 3506559)) (node (node (lf 6936768500368374268044) (lf 17248977012) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16174948559) (lf 8781713122063677227050) (lf 16174948559) (lf 16174948559)) (lf 1144052860663316666) (lf 9150539907251877609496)) (node (node (lf 103366442524836) (lf 1071933684510507020) (lf 103366442524836) (lf 103366442524836)) (lf 14967070923) (lf 3408153) (lf 9371783751342576058408))))) (node (node (node (node (node (lf 188431) (lf 7822347321140702724136) (lf 188431) (lf 188431)) (node (lf 31339772796967) (lf 8781532961585907662860) (lf 31339772796967) (lf 31339772796967)) (lf 8389369947) (lf 3375389)) (node (node (lf 5838675991) (lf 8043744286519220420662) (lf 5838675991) (lf 5838675991)) (node (lf 4228341815) (lf 16778215444) (lf 4228341815) (lf 4228341815)) (lf 66527500509225) (lf 3293523)) (node (node (lf 100067236446375) (lf 1157559254183215118) (lf 100067236446375) (lf 100067236446375)) (node (lf 50033081294923) (lf 11006263332) (lf 50033081294923) (lf 50033081294923)) (lf 132507057856721) (lf 7379382255796850196496)) (node (node (lf 8707709976289488437388) (lf 141302814277714) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16174948553) (lf 13153894450) (lf 16174948553) (lf 16174948553)) (lf 68727329366077) (lf 9372026936926361485336))) (node (node (node (lf 1155085) (lf 9371765739143089799212) (lf 1155085) (lf 1155085)) (node (lf 3825655849) (lf 9529638926) (lf 3825655849) (lf 3825655849)) (lf 6376087639) (lf 3506473)) (node (node (lf 1794207) (lf 9298086864632337252424) (lf 1794207) (lf 1794207)) (node (lf 17114325151) (lf 93461844148246) (lf 17114325151) (lf 17114325151)) (lf 7315742763) (lf 3309923)) (node (node (lf 128104447402121) (lf 1318934) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551710733) (lf 882796791933206566) (lf 59928551710733) (lf 59928551710733)) (lf 138555110105300) (lf 7822194185559232315408)) (node (node (lf 96218744414351) (lf 909801896485748744) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206597) (lf 129755526299716) (lf 134705007206597) (lf 134705007206597)) (lf 115457138711704186097745982) (lf 7822203199355556839452))) (node (node (node (lf 1171471) (lf 8855337970971087274030) (lf 1171471) (lf 1171471)) (node (lf 33539064487979) (lf 135249460641806) (lf 33539064487979) (lf 33539064487979)) (lf 14966972575) (lf 3473719)) (node (node (lf 122608365592719) (lf 9372081013107238862932) (lf 122608365592719) (lf 122608365592719)) (node (lf 1515697) (lf 130849266090006) (lf 1515697) (lf 1515697)) (lf 132507057627309) (lf 3178869)) (node (node (lf 102816082665643) (lf 91270270304294) (lf 102816082665643) (lf 102816082665643)) (node (lf 8117504253868195217548) (lf 1062940778772971558) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2039929) (lf 9298113855443775946768)) (node (node (lf 7583703085) (lf 9127477256) (lf 7583703085) (lf 7583703085)) (node (lf 135254830153943) (lf 15838576722) (lf 135254830153943) (lf 135254830153943)) (lf 1056881) (lf 8855401011470265925660))) (node (node (node (lf 82209907429036952849055752) (lf 9372080995515052818484) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107771) (lf 11140382740) (lf 8389107771) (lf 8389107771)) (lf 2105561) (lf 3342661)) (node (node (lf 160532187676709) (lf 1157554855733985288) (lf 160532187676709) (lf 160532187676709)) (node (lf 57729259970569) (lf 1062960569982205974) (lf 57729259970569) (lf 57729259970569)) (lf 16175194287) (lf 3375485)) (node (node (lf 103915460059301) (lf 141303753916466) (lf 103915460059301) (lf 103915460059301)) (node (lf 1071978771065200782) (lf 129753781469226) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 69827377979483) (lf 8855220865286147522584)) (node (node (lf 168229171789875) (lf 1107962482066096140) (lf 168229171789875) (lf 168229171789875)) (node (lf 14564368537) (lf 137454926381166) (lf 14564368537) (lf 14564368537)) (lf 3375377) (lf 6715398561528040243240)))) (node (node (node (node (lf 22541666230281) (lf 9371873823335123632168) (lf 22541666230281) (lf 22541666230281)) (node (lf 30239992635415) (lf 127552744914956) (lf 30239992635415) (lf 30239992635415)) (lf 6241755165) (lf 3490079)) (node (node (lf 13745439023113) (lf 9372026953419035902006) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309039) (lf 909817289648668694) (lf 4228309039) (lf 4228309039)) (lf 1621361843598065704) (lf 3318163)) (node (node (lf 57727112241189) (lf 2105364) (lf 57727112241189) (lf 57727112241189)) (node (lf 1486246157188956235) (lf 127554355527716) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 2007157) (lf 9297843639466133225488)) (node (node (lf 25841409253391) (lf 1157559260223012968) (lf 25841409253391) (lf 25841409253391)) (node (lf 185823237144659) (lf 671794) (lf 185823237144659) (lf 185823237144659)) (lf 114852675792889672121417788) (lf 7822131141761518780444))) (node (node (node (lf 42334217805837) (lf 6863008546213539004462) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825541145) (lf 91268994875406) (lf 3825541145) (lf 3825541145)) (lf 8523604055) (lf 3260715)) (node (node (lf 1286173) (lf 9150548940839411433544) (lf 1286173) (lf 1286173)) (node (lf 1056825) (lf 93463991631894) (lf 1056825) (lf 1056825)) (lf 8255266891) (lf 3178861)) (node (node (lf 128105521160357) (lf 141303082745878) (lf 128105521160357) (lf 128105521160357)) (node (lf 130306155323595) (lf 111061815083046) (lf 130306155323595) (lf 130306155323595)) (lf 1135043461982617780) (lf 9297942718657935556624)) (node (node (lf 131403384971407) (lf 90169080578056) (lf 131403384971407) (lf 131403384971407)) (node (lf 134155184283844) (lf 137452107808836) (lf 134155184283844) (lf 134155184283844)) (lf 140204578889919) (lf 7896026204447548293148))) (node (node (node (lf 43433863667727) (lf 8855392014166615818286) (lf 43433863667727) (lf 43433863667727)) (node (lf 11585104751533025091626) (lf 3355623444) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 761937) (lf 3522875)) (node (node (lf 270361) (lf 9298239994716249522262) (lf 270361) (lf 270361)) (node (lf 2105505) (lf 1062957271447273494) (lf 2105505) (lf 2105505)) (lf 131957301805228) (lf 3252619)) (node (node (lf 12483674283) (lf 1157560355305472038) (lf 12483674283) (lf 12483674283)) (node (lf 61029271330891) (lf 9076870032243798425638) (lf 61029271330891) (lf 61029271330891)) (lf 66528440295481) (lf 6715317487938654404632)) (node (node (lf 11879702701) (lf 134149546344456) (lf 11879702701) (lf 11879702701)) (node (lf 5973401673) (lf 16778215506) (lf 5973401673) (lf 5973401673)) (lf 2105585) (lf 6715371534432717832222))) (node (node (node (lf 7674638256168252833928) (lf 8043618185729653817398) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107757) (lf 1098971775351734292) (lf 8389107757) (lf 8389107757)) (lf 2900074) (lf 3162443)) (node (node (lf 11544101029) (lf 1071945231396356108) (lf 11544101029) (lf 11544101029)) (node (lf 99135754527527676485861384) (lf 129749620506646) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 140203773255855) (lf 3473789)) (node (node (lf 97318390243469) (lf 1071964470836232225) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465169) (lf 137450362978346) (lf 5436465169) (lf 5436465169)) (lf 69827243630651) (lf 9371765728147973521432)) (node (node (lf 64324987412517) (lf 91268860657676) (lf 64324987412517) (lf 64324987412517)) (node (lf 1794139) (lf 8781713139655863271498) (lf 1794139) (lf 1794139)) (lf 3490065) (lf 9371729708147047514152)))) (node (node (node (node (lf 110511187435657) (lf 9371900844932887904296) (lf 110511187435657) (lf 110511187435657)) (node (lf 65424633159703) (lf 135249326424076) (lf 65424633159703) (lf 65424633159703)) (lf 16980353243) (lf 3309861)) (node (node (lf 118759605141657) (lf 8043744288718243676218) (lf 118759605141657) (lf 118759605141657)) (node (lf 8523341871) (lf 765703198936973334) (lf 8523341871) (lf 8523341871)) (lf 16712016041) (lf 3473761)) (node (node (lf 57728185999369) (lf 141303619682324) (lf 57728185999369) (lf 57728185999369)) (node (lf 13826097355) (lf 135250937036836) (lf 13826097355) (lf 13826097355)) (lf 68727329169461) (lf 9297861653864642740240)) (node (node (lf 61026049777679) (lf 1157560360137310318) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933972369477) (lf 16375513138) (lf 48933972369477) (lf 48933972369477)) (lf 139105067180221) (lf 7379454319987958022172))) (node (node (node (lf 95118293082253) (lf 7600896323561772761134) (lf 95118293082253) (lf 95118293082253)) (node (lf 16711622839) (lf 107761669537806) (lf 16711622839) (lf 16711622839)) (lf 8523603999) (lf 3457327)) (node (node (lf 990895282853224588) (lf 8855401038958056620110) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564861) (lf 1107978974740693014) (lf 1564861) (lf 1564861)) (lf 68727060930637) (lf 3285391)) (node (node (lf 8560118009301034107016) (lf 11006910500) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 112713566560397) (lf 130853024677926) (lf 112713566560397) (lf 112713566560397)) (lf 66528440148023) (lf 7822320286348798918672)) (node (node (lf 8781505959783715651750) (lf 8707610875103090622472) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232641470487) (lf 13556662346) (lf 52232641470487) (lf 52232641470487)) (lf 9445881521099734106334) (lf 9298059818845317169180))) (node (node (node (lf 113260302041231) (lf 9298122879135705120814) (lf 113260302041231) (lf 113260302041231)) (node (lf 16845873339) (lf 5503107092) (lf 16845873339) (lf 16845873339)) (lf 1827037) (lf 3440961)) (node (node (lf 1319065) (lf 9372063014101892137072) (lf 1319065) (lf 1319065)) (node (lf 178126521434181) (lf 671766) (lf 178126521434181) (lf 178126521434181)) (lf 69826572574799) (lf 3408249)) (node (node (lf 59926403964965) (lf 2105394) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405666967755) (lf 882798990956462122) (lf 131405666967755) (lf 131405666967755)) (lf 136905775554793) (lf 6198817661073102192664)) (node (node (lf 11879686313) (lf 8781559980984648679432) (lf 11879686313) (lf 11879686313)) (node (lf 8120901717) (lf 135255500439656) (lf 8120901717) (lf 8120901717)) (lf 3416479) (lf 9297915704756752678942))) (node (node (node (lf 46732801187861) (lf 9371783759039157452854) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091067) (lf 1107993268392067092) (lf 16980091067) (lf 16980091067)) (lf 2023663) (lf 3391821)) (node (node (lf 30239724216359) (lf 1157515273717448718) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502109321) (lf 1126029657402867734) (lf 119310502109321) (lf 119310502109321)) (lf 62129856946225) (lf 3383707)) (node (node (lf 130304812884133) (lf 17248878696) (lf 130304812884133) (lf 130304812884133)) (node (lf 7583965201) (lf 1071950177185185834) (lf 7583965201) (lf 7583965201)) (lf 140204578660539) (lf 9371846792941266337816)) (node (node (lf 93089501971846011145191444) (lf 76971317280780) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 138003542139083) (lf 1126030756914511954) (lf 138003542139083) (lf 138003542139083)) (lf 3293461) (lf 7896026211044618059816)))) (node (node (node (node (lf 109961364504713) (lf 9371909852132142661672) (lf 109961364504713) (lf 109961364504713)) (node (lf 1107989974287311014) (lf 8781713105571002810380) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 16980353229) (lf 3260711)) (node (node (lf 1532061) (lf 9298239979323086733370) (lf 1532061) (lf 1532061)) (node (lf 17114325179) (lf 909818389160312854) (lf 17114325179) (lf 17114325179)) (lf 1117024664621220008) (lf 3162467)) (node (node (lf 101716168335525) (lf 3355713558) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928820162635) (lf 882796790993535014) (lf 59928820162635) (lf 59928820162635)) (lf 1675407238955171892) (lf 7379454313390888255504)) (node (node (lf 97318524510351) (lf 639585915219591176) (lf 97318524510351) (lf 97318524510351)) (node (lf 64327672045589) (lf 1126030756914511922) (lf 64327672045589) (lf 64327672045589)) (lf 2089087) (lf 9297915703657241051164))) (node (node (node (lf 94568470151309) (lf 9297996778346138517550) (lf 94568470151309) (lf 94568470151309)) (node (lf 12416524441) (lf 127552879132686) (lf 12416524441) (lf 12416524441)) (lf 14967070879) (lf 3277107)) (node (node (lf 86441664369572614550765582) (lf 9298239990318203011150) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548473) (lf 111055640870934) (lf 1548473) (lf 1548473)) (lf 13429788193594314408012) (lf 3457393)) (node (node (lf 10994736881380318609451) (lf 11140382753) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 114912724033677) (lf 8707773021182350671910) (lf 114912724033677) (lf 114912724033677)) (lf 1684412239320891446) (lf 9371846788543219826704)) (node (node (lf 8781505959233624260750) (lf 74772294025224) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135254830153943) (lf 134153975529546) (lf 135254830153943) (lf 135254830153943)) (lf 2105473) (lf 8855364982673246896156))) (node (node (node (lf 1187857) (lf 9372080992216517935150) (lf 1187857) (lf 1187857)) (node (lf 16845856939) (lf 134148203397140) (lf 16845856939) (lf 16845856939)) (lf 1810649) (lf 3547567)) (node (node (lf 1315079681447624741) (lf 10805641224) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14228717765) (lf 16375513110) (lf 14228717765) (lf 14228717765)) (lf 13503584177088541573198) (lf 3506553)) (node (node (lf 59926403915789) (lf 141303082745906) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532717199) (lf 9224254835848416624682) (lf 131405532717199) (lf 131405532717199)) (lf 9445854497302812229816) (lf 9297870665461944008728)) (node (node (lf 16174686377) (lf 78074720927756) (lf 16174686377) (lf 16174686377)) (node (lf 14564384981) (lf 135255768875116) (lf 14564384981) (lf 14564384981)) (lf 3547567) (lf 7600959365160463040542))) (node (node (node (lf 1243039680132513813) (lf 9298086854736732602422) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12684992669) (lf 15838576660) (lf 12684992669) (lf 12684992669)) (lf 1908841) (lf 3162451)) (node (node (lf 1324087980348211239) (lf 17248141326) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 972891882211803272) (lf 7453232293481722200100) (lf 972891882211803272) (lf 972891882211803272)) (lf 111225898279995991730552880) (lf 3539327)) (node (node (lf 8707709976289488486564) (lf 16510099574) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448465) (lf 9003074050948594499626) (lf 14027448465) (lf 14027448465)) (lf 138555311210682) (lf 8855401009271242670104)) (node (node (lf 1098981675520925860) (lf 1107962482066341900) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 16846151899) (lf 3424537) (lf 7600959370658021179432))))))
set_option maxRecDepth 524288 in
private def p20421 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19dc33c85d70bb61af437785010556071c0e58591104e1fec287851310c203a410145118b92058443d8137001a11ac16782cd00de162c3994303826e0034233846b05fd058609b800d1902172423382cf05960584489809b0ede023c4974161826e003464085c90b9e223c2e5889308d6119c23184b91926209c641873302c20d241818027007a11fc3da8511110a17641d1850f0761176609b800d0b9217344488467059e0b2c1ee8c968747172c2e4889304e2104406885cd112216fc1d145118b9617244498271082203442e688910b7e14441eb83a38aaa326436b41618b92173c44785cb112612e44138c93026e00342e688910b7e119c23182cf05960b1416982db110a14441eb840902c211fc2aa86d70bae1a2c1d1809b0ede01cc6444161826e00342358467060104de64085c90b9a22442e7888f0b96224c2358467059a0b2c2ec847f09061fec0b088e7060604dc25c84b7104e21ec07482db10c214bc28988e882c317242e7888f0b9a22442ec84830ff611fc2e588931922006c00c876f0e66033c1bb816110f6103425b858b004e019c2f485d70cee0cac1698bfa8b1717242e7888f0b96224c25b8c8111da00ac43b41618b92173c44785cd1122176424187fb00321ccc00d876f19223204235846302c20d2416d858b0c6a209c014887798f61ed231ac5c90b9e223c2e6889109061fec64085cb059a0b140c38c8501d214ba2c5c5cb0b92224c2e68891110a144464085cf111e0b3416288ed11e212e4297882701d2061a0b0c5c90b9e223c1bb80cf1902172c44985bf004e019c2f485d70c1218d43748c8d0f6a00f4413809f097209bc0b08c8b12be21dc125858a991b172c2e48893082209c405945d9990217242e7888f0b96224c2358463192a12e425b882710f6324c2ec8c8f0692009c01d803d0e661ed406881cd082209c464685e91933175c30480b2992717242e6889108ce0b3c16582331926325e04d876e8bb317242e68891110a172c44985110bb2149c47445d98b921734448888507ae172c44985110b7e155436e85db0c4a1b642ec85eb0b9e223c64a84b710f612e44138c8108d6118c16682c5192232341a4818705f2036c4c7811b0a5e03a43fd4c8d804e00ec39980d1191932566408978992708c411987fb00361dba648c1cb039a1fec00c8732991f32042e485cf111e172c44982db10f612dc47382f9131532361bb8066990317242e688910b9e172c2338463099632041eb83db110a21e416d83a89903173c2e584cb099a172423182cf058a322c6408c898f6a00f405b4c81990212d42e485cd1122173c44785cb112616fc23382cf05961044138859119121ba415682310466175c3fd876f0d7a026c280801b06e621e2645c5c90b9a22442e5889308ce118c287851107562212644c271082215542c886d7190f1bac3744c8388d60b3c166803b00dd314e2378c530d3d19963478664990317242e7888f0b9a224424088790b9632042658c8305b632162e585c91126173444888850a2225f2641c5c90b9e223c2e68891090221e423f8bfa8c0b177c3024c818b92173c44785cd1122120443c847f08d6119c17e85cf0b96132c2e4888f0b9a2244240887905b6149a48cc9190a92244263fc2d50cc311bc3308c7d8dc21a7a63dc463059e0b1405b4c798282174e31685d30d4612cc2374c7782a2301a63ac5c9088a11b23acc04d00961d62639c1cf030531c61f183aa8fbf0dec21d875b0fbe11b41898c6f87c60b82286c5cf070e14323b2c5cf0a191d6e209841505c101263ad80490ec9195632a82b4980f11bc6038140908713d427147df86f60d923ecc7df009a012c3ec47df8fbe012442146f58dea0ad2636c5df0d391f9e3fd82970fcd07de14381f68d33177434c84548deb194c322c6f70de907de131822503c60ad40fb86450dd6195224ec49d0ac531ae0eb827901d205f204ac0d7012931a620f859c98cf047c0784c658d6e18ba60ec30d183a050a04cc0d7013116a63388682876f170421785a8876b0edc1da84548c971bdc3254c638b8216a2630c5c709fe0ad435f86c10cb1317e2e185c709811b9636786e48d1b1bdc3464c5d8d7619ee37b867a8d5f1b843574c5b8ba21abc25f4c598d4211ba466c46b059e0b3401d806a8c67173c2e688cc8bab175431946218baa1882466c485090e2332338c6cf0ce118662ea861898af12b46084c55866e0b82629c5d10c26039a628c157189f039c619862a989b0b6460a867e988b173c2e58c448be71b842f94c4b83ce30fc1c846878d1e1a1a623cc4708dd31262378391188f1a94342c6b70d0931160b584cc98870cd42654c41872607a461fc6870d1e190261ec211184f11bc61381e891ff002447f4c3b841e24ca61cc21103d130de352846e985f07bc6178c3581ce18ec619c6e10c2530c6613846e985f07bc0f34c2d980a19c2615c1f1185311bc0f38c278d4a309635b863e984730240a14c21863a306242ec53910b9307e6068310983b18c460dc68f0ce53066606830e97ff12b45ff4c0d981a19c260bc3210cdf0c3c16c866f182b1b843304c1380d20162608c46f180e0512607c6cf0c5930362e98c0b8d4611ba5ffcbff181311bc603c62d180b1b3c3514c03801624a2600c6e30c352ffe0c8814497fb0dcc0e5848509fd2fee235846705f9) (ReplayFast.packedGroup 6 0x172c00b874b01a2003401b869b0bde019c05a86c50cbe18a435f86c10dba173446d85bf0072209400d81310f160f741cf8554816b009c3c385cb0b9216fc23584630a0212d41da896c8073046407a85e8806f17242e580170e9602e44bb82f906e2184400685cd11b61e1c2df86270d8613fc26a855101ea049c41282310231005e05c897705f2184400680bb0b9617242e688db059e11ac166806b0032005c01388250f1608c406783dd007209b4463844f105a00dc3e68073016a024c134860310ce1a6c0ff862701b6046a227c5c90b9622d43c385cf02a212ec269897884db02ec2338463076100e62e585c90b9a236c1ee80270176119c231803b007220b43e6826d0bd602d6039840b01690dc600680bb0b9617242e688db0f0e0b3c235846708c60b34228844f06ee0dc43a588b500d6006400b803b0072009c412878b105a1f34118826d016a01cc2f546118f0e172c2e481cb039a209400c874a8bd311c42a8c46b08ba0b3415e8550873f02ec2e585c90b9a236c233846305960b1410183b110ce145446340b98b961724459800d01760b3c22e82bd01921f943fd878b073e263c48080b912590e7e2e485cb0ff61e2c459800d0b9e173424f81270262172c2e4845d057a0b3c06487e5017607fc43385e9073e246c05c88f68bd302ec2f4439f8b96172422e82bd059e03243f281f5121a23d405cc0b90196172c2e485cd11b60f6c3c3848106e602ec2df846708c61174119808311a60f1c29885530db21b7436f86db0d821a6c34a86690c0611541778093073e0b4c2f5c3b1118d15461b381bd0b961724461878710be136c2e585c91186173c42f84f1009a24121e1c6c306071a6c2f740bb8176172c2e4846708ba0b2c15e84750ff61e2c239821f11260f1c30840bb859e0c0c28785cb0b92173446d85bf08ce1174165809f013a028445187e511aa025c1e1828b019610ac3c5853104660f742a886d50dee183405d840f81061ff2181c3030b92172c31243b586520d2445a43038b92172c28785cd11b61e1c2df82cf08ce0b2c16983b51166103c00683030466025c3c5440f8f0e172c2e485cd11b6120448882cf08ce0b2c04d88e50f16023c49643b58b92172c3e6846b08ce0c042e585c90b9a236c1da83bb846208cc412801b0f150ed6006850f0b9617242e688db0f0e16fc233845d0f721e2c1ee83b50906209400c874b039a0ddc2f585510a620efc46983bb116a0b6c4638073121d0eee066840f0056019c2f885ed0cbe1b0434e860108aa0eec04845eb8f0e0ddc0e685cb0b92173446d83dd019a1b6436f86db0d3617ac3018067012600ac03988b505b6231a1dac5cb0b92173446d87b90f160f7400680cd0a1e1e1c2df846708ba24444c3855500e61b6436f88c70db61a6c16d86950c0622d40488371081e0ed43fec3c111a51ee62e585c90b9a236c3c3801b104a120c4bb430386e612041ed83028c4b173446d878708d6119c17e862511650f0e2e585c90b9a236c233845d05960af41e1822111a604dc29b808b12651dde0d3805c8c6b1e1c2e585c9097200a43e646118b96172431a861111a502c62088271016119de2e685c90ced184604489328bbf177c308473f8f0e17342e488a109061ff20fbc7870b9216fc39f87b90eee225443180d1039a01c40fb421d85960af410e847b044102ce06680b290c3246448b40b5819e02d232bc2b50122195c2ffc6db0bfd1e1e16582bd0f0e088423d88608f0f218423d81370b9217342e788d708ce11743c38537078623423c3c5c90b9e1fec3c3846708ba24cc1e1887690c317242e787fb0f0e21842e785c908ce117416582bd043a04dc04483c111a121de04488d083ff0b2c16281fe90c3300c48e48278bfe1b6c2f546498bbe19223fdc2cf0596119c04b47b58dbe1bc634d86028cf325144a8819112f5182e33c896c8bd325944a682cb057a24c410e85e88bbb0e8c34845db8bb617b2058c5910de2177430580b08f131aec1d1c6f70c1902d604983a301691e0e2a0876f8c7a1b3637186cc8ba3174430980e28e67048407846e9871e30fc0f246d7925e257c16582bd0442264c345c213026d19e647082e712ed19de3c485370f0518d62e685cb0b92236c29b88d28c4b12044bb460992ce30ec4a745fd85f20b722f4c20f026d176612f857a8baf084409b458b8cc20b62289c69f08dd14462378c2d06190e8e30486eb0bf90cae2ed86be8607155417786dd05571b04334426f88ce118c1d541c78bbe18a209bc137191625f20b0c13101dd04de2e485cf111e1734448813710f212041b985cb112616fc2878161104e071c25c826f0a021af42eb86e90b22104420387b50142222a0b0c1610b9a172c2e781370a52127c16582c501d207f20b0c5c90b9e223c2e5889319021734448813710f212044c584b710f612e4413850f07b6119c16782cb02c2009c01d803d0e661ed41d18233055505862e485cf111e1734448813710f2120448885cb112632044c584b9104e119c23182cf059a0b2c1628187016e1ed40b082ab812e1dba0b0c0db0b92173c44785cd112204dc43c848107b616fc11980710aaa218436e80e90bb61fec31281cb002a046a09bc46b026e0034233830108fe0c0c16985c90b9e223c0b0887b06e2172c44984b7081a173444885bf05960b1428880270656)) (q (ReplayFast.packedGroup 6 0x15ea1cfc451123a18241098938836b06d44a842fd903218cc456428b8b9e173426941b78b42175a0dac2bd059606dc23d822105160b1415e8261036e261423d847512f606d41b882fd0202113c4c042fd88ce11741df81f7816e26020dac1b505160b1415e8261036e26144bd847b08ea0624083837103ee16844c041f788f611d42e785cb059e11ac2338463059a0b2c1628787026e13d436b84cb099a0cd419d82fd02fa31ac06d8121012e01dc037860b03ed0dc61dd8990836f08742e485cd036e1514233845d078106de0da828b058a0af413082cd036e26144bd82cb043e0dc426c896704960e7c20744d988ce11741df80b686e30af4165821f05160dc40c885a1127204dc109891c89a721543f5848310a50e7e15e82cb043e173c2e585c9108220fc41d882f0ace20e418984cb106a12dc1cf440f8b9e17342e48837108220f441d882f0a6a135c4cb428b92a206d4145840e8933311c1c9428b86be0c6c23c82c5057a09844a2847108f211dc4bb82bd0596087c22884990516261225ec4b11821126623c84710b9e173416682cb10e221cc24184810fe221a409a80a70032015a228c6090422085c491440f88f20f5e47f88f8836b25440da826d88f6088e6018944836b06d4111847504da0f5c4c0840f020a040416282bd04c226141dd897b089f1684145873e881f119c22e82cb057a0f1c11080b78b9a172405b43d788ce11741e38985130217342e4821d12f6080c2d08137118214dc45e43bb931a24b44ae85a10d150ed645e84d9116d088e0da85cd0b92119c22e82cd05960af40db83c7044619e44c080b7816e0ed429a853310610ed62e485cd016e04dc29b885887631b8c3594371932e06444a741b5836a25ca17fc481103506d60da81890966261414585d302890a2e1258956846323242b488ca83ff1aa423741b592e6173c2e484f1069606d423b847908e20b1415e84b304620bfc0ff826105160b2c15e821f06e20ec41cf428b8b9e172c26584cd063a054414543b18966173c2e5846f0d4e1a8c34786cf0ce618b41868143097a12ec44f439f9296264c108895e86e3172c09b886f0ace21d20ffc4b303fe0d962b8856d00190bfe25983ef03ff07fc18842318b9e172c2358467181a0c3418e84cb132a08c4190897105ba0c040348041013a0152177c4b30a210a2e2598c1c84df129c611426d88d6117423c836284d30484077423191e60c9c4ca420389ba136c3c341ff896630320dac46b08ba0d942e785c9059a0af42788479036904ce2e381cb090a1402093c1d900d503a621e85bc8177110c1df40b79066217442a40b58b8e13fa04dc38900d501de06a80b680eb051c639407183b2060a033c2710b1d018622482a708e616f201cc3e108820dec236403788aa177405f401183de07d4538400d858a0b2c2318467059e17242e580bb006e0ec40068039118e02dc03087cc801b004402385cb0b921e1c033800d00d21d2c03880d1039a0ddc03287cd0bce027c04e80a10dee228c3f288d50c1a0a2c21580bc80cf02ec16582c50b92172c233803708c60ec446385cd11b6019c2e485cb059e0b2c233809b0f1602ec4748917011e24c2038c0370176172c2e4846708c60b2c16283b1118e00e4030c07700c100de01b80398176172c2e485cd11b60b2c16289170072231c033c51500c100de033807105f200da038c0bb08ce118c1d582de80cf004402380bb0b9617242e688db0f0e11ac23382cb058a00e446383d712ee120424188b3104a0c0400c801b001a18443a5878b01a20ddc03282330bda1b04300809300ea01861008866807302ec1374017834e053a008c5c90b9611ac16682cf002e01b43a58467002200e41804011802217242e5846b059a0b3c00b806d0e96173446d878711661204033890111ca018447540678b92172c23582cd059e005c036874b007311d42f440118b96172403887cd004e11ac16682cf002e01b43a585cd11b61e1c23382cb01361e2c05a82d3002222cc1808039002e2382008c3dd06ee073406884810022019c17780b98be2197c33640b58b92172c16782cb08ce026c3c580bb08d6118c17f83b11166231c008807311b901c62e585c900e222cc23582cd059e005c036874b0176172c2e482cf08ce118c22e82cb01361e2c050801107560f0446a88e3118e0e344694071802e119c2358037060217242e582cd059e01b43a582cb013623743c58039801e126441240378176172c2e482cf08ce118c16582c501361e2c6388201118e01d443340178b9617242e688db0f0e0b3c233845d057a003400b8481090622cc4128611003600643c5874b019e08cc1ee8377006e019c2f686c10c020244064840f0fc900de2e485cb0f0e173446d8017090222cc241882500321d2c00d878b08d6119c23f82fd0c2200341678463058a009c01b81210aa2135401c80b70f9a00a4038882d01d2219a01cc0270f0e0ddc2e585c90b9a236c3c583dd0466033c05d85bf0126180c34d86c309fa31ec3e68635005620b445a80e905b6219c4638515122d00de01387870b92172c2e688db002e12044598483104a006c3c5847f059a0b2c09980370176172c2e485cd11b611ec43040378176172c2e482cf08c60b2c16280b704061f340388866802f172c2e485cd11b602e41dd80b90c2225dc17c83710b92) (q (ReplayFast.packedGroup 6 0x142431d434386860b82070c47901c104560ab811481c32f4c0708b128b7b0e54162c1eb0a5503862898c33181614d4607846f0d0e3164366856502ae317c0a18141048a062430582c5040a041c08480e103c625842de460b87722b722dfc5bf020d1826190839b05b1045608a80e28c070ee456c438d86420b641c6830e8c03158c31845f9850211722fac1ed0be917de1ce81f10dd117361cd85cc8beb30d40f245f198b21b3429f44fb89f6054c26145ef859a2c842378c590d0e1b3461b8c25153a17b610981e9048a0b122f5c5830af917a60ad83270bb2050c2338583048a179e1f7857e8bcb079c0a185e383d617860a880f28bbb0c8416c45d982b60c9c26244b78a92146425b84888baf0d2c18645d38d0e0e3a2e8c2e30b9f0c7416e45cd989a0e3a2e5c3270619172619082d48b7f081416245bd851e0894131824d0c96098408880e28b7713f419584d880c3172403040b1819a02c2024c7590091019e2e18066893b173424e45538b8a154a2d2c5c10b49169e2e085a680c7034403145018b8e1402049c0cf0125024606780908b1b170c2c645918b8616422c4c5c30b11163e2e1858e89fb171c27e45b98cbe193a2dbc69b0cd5167634d860e8b37194432145998ca217e22b4c6510bc9159e34785f68ac71a3c2f145618d8219f22afc6eb0c99155635b86c88aa31adc2fa45358d9e1ac228ac6cf0bc1142e37186ac8a131b8436344ff8dc21aaa237c6a708dd115634e845489b31a5c22a44d38d2a115225cc69308a90dce3488454856b196c15a406581a2019205fc0cb017d04ce1b9813281d31724074412781b2049a04dc0d9013501d613a80748907172c634406f81b201ba036c0d900d901ae06c806a8193034c06444818b9e142a235c5cf0a11119e259830e88c7171c5fe409781ae025a22ec5cb0b3911462e68562885717242de440f8b9a15821ebc5cd0abd0efe2e485ba877717242dc43b58b9216da1cfc5cb0b350dc62e5859885ff1b6c31142fd83d209b40a142cf8b0615fa166c3b915390b2e15a845518da1972162c5410726167c07cc3ef0b01037606e8b9301f2088c0ab8c0681f32c1c237869f0dc2184c07c429781ee038a07cc15701f1098632982b481bb09845888211052e11bc35086a30d4a1b8c36786b70c3618b431f80ff028203740f24297852e2f4215ec2b50cbe197214bc10f08de30f434f813b0ba10a2e0f4814504db319431f42618406088e0058a8c843b01a4021421987722a32101c15708de1a8c34f86cf0dc218b4309814101f303e407141f7821e055c07141bf88de301435a41b9966613d459a41b783720aec0df41b589560c320cdc19901c5051e14b831a820b05b40a64103866e0c5a05ec5490a7d02de35b86d0801b088c23d819b059a088c23c82bd001a011c05b81bb08ce117423d83bf08d60d9c2e585c9020a02f418d83ef036a15ec0a38103036e080c0fb41b78b9a17244cb898912a626644b1824b1882227429a8898828f1174235800d008e088c23c836708ce11ec1df82cd057a02dc0dd810508ea25dc0a3828a836b0034111847908ba11ac023836708ce11ec1df82cd057a02dc0dd8105043a02f20a3c20312f5041623d847908ea173c2e685c9116e22f445c83b5132e263429a848310fa040c40440b78b9617242ec822308f6066c1118147029e0404082814d08ce117423d83bf08f211d423181b508061174235800d008e0d9c18b80b7001a011c46682cf08d6119c1658301012e00720dac45d08d6003402383670b9a172418d81b7017a266c20788bc828f088c23d819b08ce1174111847b077e11ac006804708f20d9c2e785cb036a04140a384cd043202f4055831a816f261405b8370843317342e488bd117221f410c8535132506d6122846708ba088c23d83bf08d60034023847906ce11d40a58261017a0c5c18d88cd015206d4026804f0e3909862e685cb0b9222f445c88bb076a265c4b18989133214d41cf421d8b96172416282bd04c210042bc42198b9e172c45b88bb097220a20dac0470b9e17342e482cf08d60b34425885310b221543ed84d700962634395828b090201b400c8844817b02f44bd40b78b9a02dc10c413782ae050a05ec35112e502de2e682fd0c660bfa006c1b504da003405e847b08f211d40da85cf0b9a172c48588fb120a240448484a90b421e1c27a8903099a31140a888f718a607ac0f78529120d003605e847b08f203d40da8139059e11ac233845d05960b140d3814b029e02ac0528097077e087402e8055020e0d8c18c8c83024207f44c080b712f626142d08137001a084c494421985fa22bc2418800833311bc63e8612801b17242df800d0f0e04dc33b81c5051e033c11481990c6e1b0432c8647056a0864135808910c902f60da826d01790d962508c3684db17242e585d8836f172c2e481b706ca22742b3889a84631b3c35a41b78b9617241188896817b09b405e81b6873f159c62041b7857a0b2c10f897b130a26044a281b712ad0a5e054805c817b0af4165821f07ae06d409c85cf08ce117426a81af029e02ac05283c7073e04dc05e819b8776260205ec83111121f744438297038a032c21580bd0336183c34d8638876b173c2e483b51095113e0aa8142881f21f429a88b8877725d41dc892885fb173c17e41b5836a17242e585790156) (ReplayFast.packedGroup 6 0x11766058c0f0ce214d42f48035031212d450684791662063c51e845d000a0e3660989c681ab18dc2ec838d0c26302c33880350c4611a423383ef07e60fc406a463f97521824540438d88de199460586710c6e17641c646378bb212d41c086138bde17760058adc8bb3176423c85ef0312177431b8c0b181e19c429a85e90c9e190c1a5863f05ce002c309464f80162b2a31bc46f0cca2e943048a7c8c2726b460989e88bbb11bc33285d908f217bc0c78a370c12288a2ecc4790bde00d40c78189096a302c60786710a6a14362f4845d0a1a002c4f48005182626b2286cc590d9a00d42378687096a14342ee82de8a1b1434278859f0bb2289c10b85408bbb0e541c785d98772289a22ec34b09d60c34188831d07de0b842c08579048a09dc20d814308ba054429280f28baf1bd42d345c985ce1722286c50d03be076c07745cf825e16c60fc80f08a2f0e1409345158742177227dc15b006512de3098674822b0c3425d84e2806b00d408a44638baa1ae206ec191164900d601a8c0b02ae303c0a0819101ba14c459881571816303c0a08189028609142898c330a6a1354071847502122f1408384f50c160a8a202c66505b10a8e2bf857b054603a21cbc27d08b900d601a80dd04db11e45e4426b828607de13681e683170fbc18e8466806b00d408ac0dd161903861098c26806b15940ab80350642302c23785130ce214d43328c33061e131426182d505b2039c071840504d6145c231403581ba00d4070410b863a0b8201acba302ae302c607814302820a240c48513186614d4338851508e22d24329818f0316276c525803505f228742e785d7182500d60ab8327006a00cc2ec80e3061a130c066827106de043c0858c6081c303742898c3301c22ec40fb8b2681c303742898c3301c204540fb8bc4822b055c6058c0f028206240a182450a2614246198c590a1614d43388b45128e252408a84fb063a0b7417082e305e60bdc1ca84b716960e9c23685b10b0215ec21d858309e213cc26040e18a2630cc070431f8d5e144a08acb45022a26d20bfc41b0afd038606e8b4903ee2fd206ec63701c211bc343865f02fe302c338830f071e0e641cb83f1063e037423a8c0b0a6a190c1a6834f0aca24d449b8b0f097213d4643864e8c6f18dc18f8b088cbf0c7c10c465d83d607920bfc637063e05fa32dc38308d518de06e84750c6d19661be846a8c6f0c7c0708637181619c429a830d061e0d2c1a883ef161e28b427a85eb097e062402e8583014a15fa31bc31f043218da2d4c3110b520e422dfc59f0a810c7e06e80e102ae11bc60d8c0b0a6a303c0a0864d028606340c98c5f0b46144c61980e301ce04241168263063e11bc34381571816303c0a08143048a062462c86cd0b7d0c7e18f832507660ee449282ca8c17160c260453b89ea123228dc39d071d0bee109853a852f0be416f40e181ba11d407040dd8bde0374111417f86422c2206ec5ef02ae31642378c0b0a261b3460d8c0f0a6a30cc0a08143048a037418784c507de160c2be859f052e17bc2378c1b1816055c607814103221994305851b071903760ab85ef1816303c0a08191031e144c61986530c16146c25a8139063a0c9c1908a071472270c0348043008209fc0bf82c703ae0374010801d05f6025a327c4c3097e05642c6460b8a36193c30582228bd713d462c846f18160ec460d8c0f0a6a13841878145097e167c1f782450bd5184e2ea81408c17055c2378c0b0a261a1c6078c3302820644329860b01ba273417c861305bd182e0ab8c0b181e05040c8860a8ca704340714651832a0502327c64f15f9168e1f9834f0621103627a82ab05d6054c0ac8117864a045a175c1930b461382155c4f50286050426084c3051206342068267022f0c7c16584d90a9e0aac244848b022e0baa327c2cd08de302c60d8c0f0a6a13ec31bc31d0c6e186a326c30d09b6130a27dc15709f5174e2e986d28c8f085410482ca852f0a5c2a045618ac2136207cc14508ce091407c46438642144231fc6610b9118d616f82dd07be1064236446388c6163464386bc8a3711c428d453b83de079228dc5ef01bb12d406e44fb8c7e0fbc187448382ae039a06ac5130a12302c29a8c0f18b21b3406a8be30a9214ec2cf85790c7e160c0a8851b03d603ca06acc0b0a6a13ec607846f0d0e31643668611001a18fc0a8815b02b203cc07781fb023a0e3c24180d505a2108c14285810afe167c2c1853b097e17142a6854f09f20b2a06ac0d501b200fc4774483922a0e6c4b7446986422ea21c6c38d17510e06070862308de11e46058535181e1a1c60d8c590d9a142c3058635061e0fbc1f983f1070218fc0a880f301de0424234854917c511a629d848f0b3e0b8c2bc82dd04fa120a1c0cc0b0a6a13ec607846f0d0e31642858611001a18fc0a8815901e603bc0fd8109023a04841c7839505c20b7c1c082e306021234247846907960f841f585c709f2153c1688423050a160416582a70196033c3ae463f8286131412282ce8c730c7431bc39505c118d618e861305c118b60a8862d0c670424077462d863a12ec16e82e3091918a618e82e105ba0e5417184b68c4f152428e46258a9207c428e462388f22f4a30dc5d308dd184e1ca838e8847095c211461183f2319a307c1f103c9108e12e82d08507108c14180768c1b)))) (q (q (ReplayFast.packedGroup 6 0x5022f4c1a905f917861a282dc8a07052c14d814c81f3140c267400d801a03e22e4c00d0c69108e00684228073003401c45a3801a1f7a236c00d08d90b4600682d0897b092c25e458d849630a22a7c48d0bc2130a2a6c39d189114f60f882ac8a773164285853a8a671e44040875289b31e34041874e898b080407940d5894a035225fc069003d12ee12f814c896f0ee430d44998faa20240258722891f055c0718c33094e144a0dfc1bf1085122661281e488d31214071445d87721262206c19518210f6e0b480ee8767084c2f8438d8242008a18fc31f09890d3e2848512861b12cc25b830c864b054407142fd82da052a175cc8709710b2e165854085d3092c61342e587ea0e4a166c53d059702dc61b42ad98620792123c25f029d08de62c850b091d08560c88c06841b0cac37d420986760c5a0cdc155033506e612582fc831f13bc2154159846e103a08bc0d109b2134c2ed85ff00ca0ab4049401b803608fc04c411589ea0c7c26140eb86a2065406e40d581d611d406a40dd9816303c33882310229035601a80eb01aa302c60780dd166206440a0815101de04c422e40dd88de19946058c0f006a03ac06e8609022e05040a880ef0262299c091c005001626b208bc0dd01aa11bc33286090322299a06ecc0b181e00d4075812301ba05040a88b2501de001409889c081bb035409180dc81d7035407581590642045c321834b064211bc3328c0b0c3e14d433881890c9a056c5e285c9147a0e345064159824603ac5d141178bd62f12075c12301d611bc3328b870c1229c2075c0eb01aa302c33885a3186e309462c850b024600d40c7815102a6056407780f3021204840f581e503ce084c106813b022e17ac56c4117864212ec4b58ba512d2270429d82e9022d063e06a846f0d0e302c11885350ce2303c0a081430c9a0914190818f060e2b2c1dc8392831f0c441f785810b3e137c27a8ba481d703ac59080d5181606446078141028a05640a9815118b2300401a856501de002c08480ff042a0824126864b123e248413040eb81aa30dc6128c591802302c6078123006a063c0c8850d028218740f58151021203aa0c7c0d5181619c42d18c590a1608c429a84b5031e0424123834d16662c9449f894303720b2c29d848b064212fc175815302b20b942a7846908cd091e60586710b46091a0c7cc37184a302c29a8671181e00d407780f102a207ac0a081e50c9a0c840c742cb981619c42d18c590a1611bc34382310a6a303c0a08c5f0c9a0c84183893b16520e4c1d9840c848f31642858c0b046214d43388c0f0c860c3449d893d165213d429d848b07b610320c9c0ef01e205440f5826a831b03040d8805c824700d406a818d03260544077812301e607ac61b8c25048e2c840c885e8848f14340f282131539064e2378687181614d43388c0f028206443268475063a0b841ca8b31059a0e3a0c6c0d5006a091c0c6815101de04240ac815318b2142c60582310a6a19c40c9895b173a256427a862d09160bac25f830d061e153c2a68407069e0d34165419382a203bc084815902a631642858c0b046214d433885a3172213d4316848b05d612fc186830f0b8a153c2a68407069a2554165418d848e0354289850918b2142c2378687181608c429a8671181e15940a1814103260634326831d05ba0b8c1708395064a317c2998b9d12b213d431484890982153c133858c8a670e3c1c883b9060e14cc561424781aa30dc6128035048e054431980f303d607941098ad88b1b1634643865485570ee41c74247806a035460585350ce2303c0a0864d063a0b741718325031a050c124824718be30dc61285130a12316428585650c060aac31b8aed00062762155c0d5181614d43388c0f0282193418e82e1072a0b4c1554603981614d43388c0f0282193418e82e1072a06440c48c37184a0b4c1558b310242041c07882050cb90aae605853518be3164285846f0d0e19c460785a3071e0ecc1dc8603124a0aaa31bc4f50a7618a424484c10212153c2c680f10de607ac15e81e5042624aa299c4f5091214cc26f4633986e309462c850b02a218b407985eb03d604ec0f3461f846219c46078351032a045608a81408c27056c61145ef89da16022f0c1510c65105e2f0814283d3084c0f44381800a273a07cc279039e0b4206ac0d501f22f2206ac381021217bc07c80d518b2300407f8211171d0e0601a80ef02a20e021cbc5810af6105c1cb45ef81f2178e23c8b308703035463c40f981aa03e401a83811816303c005814102a203bc08485e3158d0e061c08475166d0e0625a85ef070211bc332863e81f311c407c45e99816303c0a0815101de042409885e30bbb00144de40f98bba035407c8c59180211bc33280350c2618242f4810914e2187610880fe8c2717a408480ff04222e1a286c21103c903e62ee80d50c26302c2868c0f0ce213b407c45e3842203fc30e861f181e30940a085e303c9143601a84b51816303c338853500121432309c03518163164607850b001605043168ad88bd331dc07745dd88f217ba2ecc1db08d5117600289c681ab035423a845d0bba2cda22ec47101a9063e58f82131535035606a845d1816303c3388535179217a4237866503122f145068ba30c860d2c23c8b31031e28f460985c9138d117606a8bc901aa1172234c4070595) (ReplayFast.packedGroup 6 0x166c04245e78bce3062043c5670d0e01f4043838e847f08fc010489d895612cc5be489b88020c62042c07d010a07923efc18f08021f7a413c15b0229174e0058b20808301a402040c9819202b22ccc5cd05b2199c2cc859b104d02f61dc82130ba602f242fc4a710bd22662a483b90765225e0058b38912b1994343860785b2181c1c8489380162bf2448c31d022921e61a58878911f084c37d488b873a0e42444c25b029d221e18e821c90cf219c0ff48858b06147a42fc4a116e51ed62508b408b7301a44204079819a033c03c45538aa61ed4048438d894e217a127c5b9049d05a60b4809f07191f761d087dc90df056c43745ab8b56160216ac155094e0ca416a487d8be618ea309c4a70c2521ee194858a90f306240df41478db606bc1af814690e30e6c438476583b61d9243bc1550d5921d630286f290e704640e386c490e30e6453744bf87c60f9c25f486f894e050a433c61910c52196200831a90c707b4072486187de0b3e167851e8fe318643f8485f8332120a42ec85d16b212b45d9413783da04da241c1ed0905217625084a716b52166034801c90ab01a401f4469801628ba16ac46f1816144c3328535186611a416a478384261e0a429c1ed0559212e0f8807c908b115c23083629083025400e483f8006271a41ec3a10b1520ee00189d09073128c2548bda906f20d45ed84ad16cd20d625084a716d111a623484c28f1b0e641cd8a82880b0c7420243eb873a186a04ac095012e0fac0104451847a1142243c33b090e082239fc6610f1916162c284a30e7d0b5e16b8512906730fc1c7483181420112417c4ad03fd20b6074857a86730a64168433186620ce2414c21305591b2e3658626904f079440dc08900f91ff65238549147d185633284a108dd17a60e9806c8913122430a417b82f605cc1684487887617a4321837f06cd0b5e6198c150a12039416b84870a391836306851e8ff730543c647f18b361b3a3f5c4a50cc218223f2c41308320c621d7c00513410eb61d7845f07591f7e12f85808fbb1294190858a8fb70fd42578c168f730fd42578c48826f092c0ab8c4f026d1e466198c250d910ce619c846c8ebb002c513474f801628a235fcc490b16181e1f786068c9b129432645eb894a17aa0dfc4a1037d195e06786568b7703442dd42218532088229dc4a10a75037625280dc88ab0dac22a409b8242026a112c26304490f6e14d83da81d712940754035894a00d231bc3790eb9018e0e68062838b07143a74633866a1afa0d2c1a50c6d06760ce86328163170c058455387ba154a27ec37709f91b8e0ad860280cf1044033427f84fe1b8a064c2a7019112761f4849c8c030e2c30043bf853e0efa121c41f0485006e1f5801a8f1b0b9c16b423f803e08fc04b47878502106c1cf475d86f60b72031c37700c60f0c27e4759847608023a9c17901dd1d3e26d80b48e970cb416e837b062d154e11985528caf0f7411986568b2310442c8414982d6052239fc5130a12147a395c15518a5085625682148b7316e4379471d86be0c6a27ec1cd09f916ee0e683770b751bee2d085408def0cec18c4607863a0c62270c24f0c96181a1d8c3b109c11bd61fa8c18861b0d440ca830c88d711ac2388764830f073c0c34031819a034401846eb832a12b42714455879e10b422a46e3807a01da370c1d900dd1b7e1d283a708d91b7619a8318826f129c09b46db835e053a36cc27903f91b5e18c837906351b562c9857e8da712b423746d18356067c168409f813e011218ac33706291b3e0f686c981ce079c0a8824502991b1e1cd83908d83128428946bf87da10ec18c44ed8b2615fc2bd82a509da03a235cc25b0d2a160235bcb3509422cda35ac1ed1895045625081148d670ee42e646b187723102356cc3503cd1aae0f68c288d370dfc34d46a982f203ca0c2c01d00460e24093418183020b040c246a7839a0ddc05a43c9904e01921e2c3c908b20f12064c44901911a9619b82dc82eb05dc0b882d082df05bc0ba82d08d470d7c18b409b813608ec078438d82d2053204dc01d01360e32350cb9506a22e3234fc14d029e059c0b181a505a11a760b4814b029a140c1ed469b83a60144035469782d205ac1a443bf887a15dc1df4695854a0a7c0a7463587d20f9416f42a1854218d20c7c2a5031d110634a831687bf10e423683e107be0b7a01cc03908820b7c1ef846c8d2b0b8418c82dd07c610ec209837b08d91a4e1c2806e8cd713d4261442182d613421edc16907b619ac21080f28d23161428f45a987ea16a2347c3f5072119f60a6814b01de03cc33b82730cf9108613984208d17097c2bf467d853610860e882d080ef108403b4679883a01da33bc0f3047203ba33ac12d01dd19ce09680f08cdb0b9c16a466b82d20f6c11c80f28cd30e1c240465f84fa18b232ec1210cab03bc13c80f0831f11140c74125824a041a0d4c1a902950c461a883108c8705b4021463f829e052c0eb827505a118de08386358532053a319c1630295035e06c80d702420072274c0d901ae00721bec4cd099e09f420f837083ab0df427481d5090118b62688629899a187e1c1848085d312c4174449d84821272112c287044a195230ec14f029609d40ec81868c07129c0a043ed866a0c5a121c28109920e7a04cc3ed04860262300c1e100dd17c60ad84fb0c02)) (q (ReplayFast.packedGroup 6 0x197406b812104d2058c0d240878b32021c5c680bd09562e54005816988f22c8205ec08714e20e6c05e84b7173102f62e680878b3201d4190889709da0e6c043800b02d208841dc8213119617dc1c782450d021a24366859b0a8207942cf81eb0ade12cc25584a5017a15ec23c859317b515be58587330add08865e084b3094a08820b4c16909662cba043c4ed112e0c840f680870c2e190407381e503ce1b3c109813d16d913b644b83210b3201d44928a79150a16fc25984a514d613b453f48978642166423b847b0016105a2f6cb1309562c2a20bcb3709562cba190c89f0bda0e6c2cc8897082e11bc30d81eb0cca0ee416c8bc1162e0c8419180f317be05e450b489f8bda0e6c2cc8897082e11bc0f5866505b2002c23d8b2f15fa227c19186a913dd227e59787eb1669225e2f6839b03da105a043c39b03da021a2ccc5990b9a29c403a88d11731173623d85d28b3301d4169889f125a24941cd84c508020c6418e88c90b3217340f583b9112e2fa446d87df0b262db42538bde912f0b4c23b847b112e236c2c9800b0d6d249603a892514ca12b42508a6b14fe05ac25d492d91ae17b244fc89f125a24bc492ca8108f22492497c92f113e01d425684a114d629fc49a84ed150924be44f89350b7d24b644f85ed80ea07fc2378c590b361a1c3668935150a0ee42f649258016299a44fc075073607b444f85988b7f2a142df8a829243129c3b7c4ad17b514fe3b7853e921b11ec59946c78b26134203ac07515c601d45cd80750d8e2c64543839b130624340058b3d08f22f9c48384a111c22f82486c61b00160ee440dcb3d0fb711ec5f646c780ea2a1c1cd81ed082e248400589251679105e289861b055a17cc40d407580ea105c55e407b819a033c03d44178fb61b1c12584b100ea24b40ff890b0baa166c0f381eb03da105c547490b87361ee23edc92d12161b1e03a892d15561b1c56a88d711f6128c48146c787360fd43ed86c712061fc4344490395b62a3449388e091f70e6c0f6892e91f3000c4e446fb81e203cc08f816e8c2b000c4e5456f80062712194c9f5094621ea03ac00b00ea24b41cd8b2108f62e6423c88f9172908864818b6c817b2dac58a82c317b901d6496839b00ea12c4499861a80eb24b41cd8615001624340b48937000602f4308807504260ee425b856f071d01d65b6897f13a2238434e869f024209a41108075020d02f649b88fb073611e41948213077202f437d8be286532db44bf8be912061a744648329142d24de58b847904260ee437d8b1291f711e423a8bd717a61ace10988fa82d305a43598b3a921b07b4486859b0d9207941098b6c921b0e6c34489230d8e0e3c1fa83b917811856496839b001624dc23d8b1b02d211dc48682d90c2a2cda0b4c31d16362bf44868169065227ba49bc47b03da0e6c58d86c90d12248c36383f5165d06960d282d08adf1a0434486cd0b3615042b781e8926b002c23d8a6692670234174492d94a624b453849318016294a497c6c9124524b60058a6708f62a1410983b90df611e4540492b80122922494c4a717c1249623c89069247199c344860692432e6c0f686c90d12199c18488631785247e23b8b6c923b000c4de45578aae149a48dc00b157924660848106922f11ec48ac47517ad244e23b8b98890f121c37b4911800e2af2358c2130d61243e25884a316cd243659a894111c22bf2481c97f12062f7a485c4b111ad24264848bc309662dba484c4b1095e2d82483c90717ce12b45b74907896212a45b44905955612c4571490391c22c5a480cb3709522cf23efc7df048d23fe2c984ca91f70ee437d430987361a2433381ff0d8e0c2416c48f9895212da418c4ab095e2e7a0eec6f7067605e4418406d83ba01b2316c5930daa15ec31688f7857603a247ac4b309562ad2419c4af03fd15d60b681050dee0cec2ba84d0854f0a9c215463d8b26230c22285788b7f0ee41cc883305f513b61dc82130b2613b412281e9188218f41f786cd0b7e15e2276c4ed029d236e29685290fca236a479c16d0676133a374c21307721ba237dc4a90df5234e25b82130772234a478c151099d230e2c988c30da913161cd831706360c741f784c491df164c296484390862dc2262cc4d0d8d0b261f786d4835305ac0d442c391c205ac16182c9098921f643e807c91db23b45bd84a916ed23b625884ad17ed23ae25884ad17f123a65ba84a916e5239e47384af09562fe2473cbf109522fba2b9c4dd0ae51aae12586aa91cb1a341de48e381f60792470c16b0cf9237625684b315d1236e1f283a891af0e6c35f48d589422fca431c39b0c0d1b2630c859b0d911226244886291a70ab41d982c5872a0b12305c4f50c15153e250854e91a310041dc8319063a1732466c2ad058b151c16246fb986e02dc37d48cb877220cc0f447fb8ff61b02464c39b1191153e27a854e8bbf318c05f85df0dfd23260f885988f0f14ac3c38528918f002c52b469183e21a42461c5790daf0a7c21543498dae0c642bf841f069123060fd80f28e9f00243a748bd8a8e14a245dc009146922e60f88b14916f18ec2848626916b002452248b3801228ea32bc5c50cad22be1398200842f085c5394843895a2fba16bc4a1108507d61d081f505ad228e25581fe91430e84536485f894a217a3dac4a50f69227e18e889a810b) (q (ReplayFast.packedGroup 6 0x108a299c42d06d6170c1754383870614cc24044e587fe11b21dfc593099a0efc272862c8c1b002c56b43e78c1a079a1efc4a10cd5007e17b82df07ce007a01cc441065a0ccc1ef80390635197e19a8c6f0d9918fe193811487b7128436084f518b5041608283db05f9096e12d82d08c670ff418a43d782620be41eb44638b260b74363866709950b5e0ca856b08c60b5a1c5c1570cc509861308a5f15a60e6c578426184c2295c1d08acc84c30e741cc8a5084531a342fd421b8a720a4c11480890716098410d438b8a720e2a312c7ad0f8214e43e242b3852a0aca235c85f149d10be216842f101d0a3e3f38293051e1fba229c46b08a61cda235c013001e1dc21dbc6250fbe2de21c5c293076d07861c581e108d5189e22d846507811706196846c86f7040c3528c5506f617021f6c6330dbe0d641f6458d869e189a1a0c17906821b1a2afc37b0712015a1bfc4af0f4501461bf8050862312c42c6412b825603ba0dfc351037d0896255831083c7098c0f182250abe09322fec2d102ea197c079433984e60ce22f4c43b06f211b22efc1630d2a0b420e8c1d1058e0aec31f45d783e222dc28645c18dbe0b6c1fd83188347068c08345ab868a17f2242c25f0be210042d541d585fa23cc0ea820880a301442f442378a9208da154c1550cc5008e01182a905bd10de12f86da85cf0b9c4e343c9869e14721e1c36b11290d562e082630ae2175a099c1330026121443942b3886e013c26e85de838b071402782950f110a461b684db038a31741aa40bf852210d405f427784ee0b42157c6a707861eba08bc117055e0acc049c3c9012509d613a82d104b6060a2c8c2710b211a66219836b0d310bae066841105d6019a24dc1df093619a23e7c2f505bd1d8e5d7824b16a91d862ae846c8eaf032c1b7804b086a00da263c385098d02063ab80810ec6022c3b040818102020c3fb47578faa1d5c04487ce912b10b41aa47af86ee1eba43ec87d10e22d9c0af89f090fb2c444f6815b160921c60ab815514211e0e139829b05a11b961f686dd0b461b32345c4010d151a0e0ce82d104b21a7a2d4c337088107a63c181e88ae70fd4259824b0b520e443418c0f0dca15cc0a247898f1202fa42fc20f04222982421c34505c10fde1fb83188c4b18945ab839d14d11f7e4388b5c82fb0aec0be47af839a0192160c2c1058e08021d8c4f507623162178c2f105b91e8e1fa8c1e8e57002451941a184e60b42069c0d303410ce606983388df7034c37d472781a6238234ec0d30d390cc6069833082f7034c0bd46df81a61b7a0b7c0d302dd1a7e069869e82eb034c0ba46d181a61b4231fc0d30c7d0f7e06983de87b7034c1ed403981a600e233ec0d30cf911060698440801b034c00645c981a61722211c0d30845168e06985a28dc3034c63a446d81a611b2168c0d305a1199e0ed8668898f00ec37043d781de03c416e82df098e127c23983e50a4608f41eb465182e214ce0ef80ee89d313cc47840d98a661eba069c0d9124e034c00386510cce23f4274810100a90b2642f82c88ccf199c46f46ff82d603ba328c6511281172e25285ca8da7129447346cf8fda203402787d680571e8c0158726891307b424446cd866a0b72333c003124d198e25981408ca3002c493456b895a1942229c0150e15113633386630cca166c2aa846f03ce15ac28f41d783ae04d21b8c41907550ac631a840e85530f9c04b420d84fa0dc205ac45305620aa422684d7016a08342d346818b2614a2324c1630c1f04a4077441d883a0eaa19cc235067106b61ce81f110fa183a0d0c1ad0341086610c8b16845b098c11642618c921bfa116c22d04c10fa6296852707d208f4207408f811e01f2312c399114117c63ef88648b77171c2dd45bf894e17c20dcc4b103710b26164884281370b1c04d4309894e23aa164c4a5113907161b681c48343068416841f58b2615e209eca130942284204fc13101e1021e2508bba80eb12c40a24059810e2af402c808700ea294c56a839b03ea2a342df8ae105921fac4818adb155612cc2378c49186e19941f7855505b20c7419189e9027a05e404f86d48593021c23a8a9d010e16fc57081f514a60e6c02c8ad500ea08443f5830912062b6c2cd8aab1872183c259824515be0b2462445bf810e07d45468a530736016456a807508ee2b7425585bf096a240c23d8aab153a228c0c88215189217540a2815107de091407986770daa15fc13e82008b7f021c52980590b7e2b520fac08714a6016456a81f515ba11dc57086810c4907d604386cd15b2294c0f6839b00b22b5403a84ab03ea162c62987eb15be0c740a886c715b51b360438a5300b22b542398ae10d021a5e23a8a9c8d0307b4286859b061116fe3f58ada80b3021c55e85bf073622542628059010e1b4c56e835f144e0024312c479153904f656f862515b1016609e80db0b7e021c555890300b22a7446b84a10c0f11e456e4059810e04f406d89030b7e01d416988d709422b7402c85cd8012289a09ec5bf0736021c54681ed124623ec30c859b1556039c0f3813d11ad16fe0438a528b3311e45ca456f895a1caa2a0c47916d113b625984ad17790e3e2c984cc864307e433942218c821b3a02cc35f035e0c5c18d805902960fdc1c28696834b144c6138c33040a246407140d78d12199c1cc8606817b) (ReplayFast.packedGroup 6 0x12e02580b10f6e1c5c3e487ab02661eca049c4430dad018e04184710b26155c031809303ea110c461409380c6164c29380830aba155c049410d87b20f543ba40d99156231444187470266214205fc5010d761b0c35e86450606321c06c8409017e02e206cc71308a6019205fc7cd0f660a4c21984d70b4d02c62c4840908961f0c3de87a7038a1e3a025c6e70dde0e8c195804b0147072c280404b8f7e1ec43c98715009602fa031c5930a4e23bc11e827304f2132c041855d0aae0344065829500d611d4238811708fe12d4287856500c603641b4845b065e230c2bb80a3021a02c431284090dde0cac21181c10a021f2c3d885390f8d02c62c984cb0a4e020c2ae855701a2032c477823d04e609e414a806b00c612d428780b0821b164c2658527010615742ab80d1019623bc11e827304f201ac23881a100b611d418e8151096a143c0b280b1021905965a78b4314620c341238b1c821b016c5238bc117ca065c1a887a481b3164c26580d90106155c068817a81b3164c2658527010615742ab80d1019623bc11e827304f20a54035846d03b2016c23a8471092e020418e815101b205cc0b8816505320d1c14b8a670566043453242b3934e26a44d1830d133d0a662c984cb0a4e020c2ae855701a2032c432428f819a170c1758667079e22a20ecc47100c210fc0fa406b870a076401d806b08da0b44063805c80c723bc2c98527047a09cc14a80830aae11d42388117092a132c2ae80d10196125c04084b501720a3c236842500c50a3e25a85930996149c041855d0aae034406588ef04e6125c0408495047a11d42388117052a02e423f836908b6230c0d0857700b60734467885b111a1f8c46c808b0a720aca0e6c1cb051e140436185b70532073205cc8a710fe21343a18133117d018e04185930a4e1254265855d0aae03440658497010211fc03188b10e92231442d83d506d6004c0e4804d05da02e403240638b2623bc293823d0106155c23a8471022e1254265855d01a2032c24b808108fe12d414782df00c50a6626d804d14490a3e398872f01ee136c59b406383960a3c36185b70d7619ec1b68063039b214442b8849079a004c176406386da136c026835300c60c140e642918afe10f42bd428f86da1402068c4710829032e1bc85e90dc207d2040c5930a4e020c2ae8557010202ec05ac1f5012710e41e340818106164c293849510ca164c4778527047a020c2ab847508e2045c23f84cb04e612d4287856503420a641b483850102124404980b510121f544008811103a10d418940b5816a10b421887d0816b02d4333880d10421fb43678290816b1fd43e987e9100e136440940938196034438c408185320da4040808308e206842c988ef0a4e08f42ab8475022e11fc13984b50a1e15942bd829501460a3c05a842f0b3a024c2e184110a721e543f985b50fe910463468816816b202440f88011022207440c80b508660c4e1ea84568533020c23880810b26132c2ab841502f7149c2ae84e48127209429c87f88103020c23881a10b26132c2ab841511de149c11e8475022e09cc0fa86d511860a7c22d80d902f607641a382970132020404941a1810601840d0411785460a6410f4093810611d42c982730a4e23bc11e84b50aca045c2bd81f501460a54049805b144d024e0498a9c852b0a6c00640938a1e024a0e6c027068d045e47785930a4e08f4139849100b6020c23a84cb096a143c2b28a9d04fe289c049c04909320f4c52986a7082201cc0cb87e88107164c26588ef0a4e08f40e6840f07d20c4c43284ea809f033c21684570f92216c2058073009a045a01bc40b00e600dc39d88ad1162229442387e10b860a540418756806f171c04987290e6a1c6c1b68295009e1ce4067842d010600da049c1cb045e003c3ec8377012513f63ba80731155104635384fd0e3e201440088030ffe10442d244fd8a661a541ba85c30b220bac377832b09fa2064216880a8a671c8c39085330e491a9e3cc87970e221e6c3ce879f085a0dac06884568d2b205440e880d1042102c2d2466b8e2a01cc3a245bb80ce01cc46245a5885a16ea25cc70d0e021c2438385330e1d0c4e2c981cd07d223bc293823d081e132c25c857f062613ae477827304f2164c293823d05be117c0bc81fc897312e42c9852711de08f40e6840f08b20a7c275842a8973164c29388ef047a073420783e9099607d42c9857b11de09cc293823d0802108c16f817308bd07362c988ef04e609e4293823d09720b442d7825d0af504ce0e681328b3b167440887f50fa6022c335459d8d1a169437c86fd190e1674204881d0ff21f5c367880d011602fa346c81f104a203c41187a1079a170c1b682ea8cd7205c3e987e90566201a2a1c5430af5199e1e684568b6b0f5417544b991de09cc13c85930a4e08f40b881fc881310242c444578b86102422b445f88be11941a341db83b6120222bc4b9190e162220ac457082a230a26cc08b03891246152800c8267089c07b8132877f164c0ed842305a215fc2bd85b30b6a16bc1fc83bf08ca141c20743bf8ec212020d0c5930af602a40fa40d983ea1b542da81a0809301243848703009e1c12044c0d909b2022c044874c870723dc24042738b261334293849104e615fc2bd8543077d09ce36388ef0b26149c2668273092208f40fe83830a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x28e0518ace86ab0cd4268419787ba065a05cc0db017108ae214835480c308ac0304243894a0a9a107c00b01722a32072c55b0a5502e600580b881bf18dc12140b9957a02e41fb84bb02a2083c52940b981be043c55e83f7017212cc4338a528173293443380b911ea11dc55b40df957a0fdc06f8a5901ca2ac2204c4b303350e2e087819a81bf246c06f83f7126212ec0a8820e81bf0ebc48d83f7063211c400584b314a62b740f681910716001456d89ad0b5627a40aa80df02810ebe1d7860c87f7138c18e84e887ef014c1ac43ed895612944ee420f857a17d4255820f04220f86570847715b90f6620c83a881cb07b425980e481bf18ac3178c33184a238c06f43d5895612945ed43cf93ae12844ea43cd800a26921e3c245052103960ff80e505590f060f6886701f60ab2072c61901f603920c5c6d503161b1a1dfc59304be091c148857b0856004e2c98012871731441c543b5868a0bf40b684e7099d06d61a881b48763003c522435980162b52101c0d311120b42032c39b07322a22029c0650c1900f6200889b10ca0e8c12f82470976014c01e80ac80cb019444d8337075d0196111889b075e0cbc19a83a310fa019444d8335009e08541014065865e0ebc44d8335074621f418e886506b20d7402789f116d22d9c250806503fe04544dc861916ca0a5c07386df00210ebe02c864e8747226c12384bb02661a2a1cfc05916110cc61cf831706360fec198439f86ba03dc19883f686cf141c1b34389800a27221c3c211148d080e5b48bdb094e080a1c2c05917510dfe0e682dc8443185c1104379872a0e740078baa86e7002c56d436d894221ea117c0051371040e3528337045e040a1b5c00914810da600289ca86af00144e0435380120eba1a3c3fb06350cbe004875c86570024521431980162aaa18ac009147d06be0d7814a86270fd4153430d82a22242181c34508c50bfe109885285db0d1410e42e587720b92175c39d0b190b361a8837e854f31241ca82a6857b1fc40ff42b38dbe149a0f2c1ed03c90a9e61082e080c30f7403042a5811218e43dc4199849630f2032c19900c90a6e2848884852b04841348295020d01d612580748533129461b41cd85ee0732149c90f16dd030e0618056842f217c10b846a851f05540dc4287888a0ed2140c15702aa27ea13fc1150ba214ea13bc399079109ce0bc80f8819b0d5c066424f870e1b3207bc35901ed090e02a844706c508ce18b822f8b460c62113c211037107f629581fd0a4d086e121839f04fa03ca0fec27d073d078e1608279030507660798677115d074e12581e8839b0bcc23641cb866617020e4c10f0171071e19e82f305b9071619e82f083830c740a886eb09e6133a0dbc12b05a106ae318862b0ac61abc01982af0985047608e811f05a1068608e811f0df607ec168419f866a197c36e82e10eb60fb41d54197846602420c3c5950a5100be16f837105b900b61fd8580805300a4389802d0f7500a6014802f0e81020e04188e70946235208cc78d02322f2a006c19f035600343c1814c82f7168405f4173801627a20b2c00913bd056e2e185c50a31056614d8276807700ec28b4133850213240c3410d82060d64086411b87c20f0208cc3a114f5045e2a482cc821b315435281030fca0f8c07bc35d08d903662c188bc81a3129c0ff40cf866e1a8a066c35b08d9032e0058ad8817f12841d840bb8a920ee4109853f05f502e61088488816b000c56540b18696064406e40a982b618fa051c05915dd0286294852d07ca056204cc56d049e163a049c1670bbd022e1ce85d6811312bc37a4083860a1b4a040c449054d01b62f0834502f21d4c24d84ce80330e2400c806c80e720bc2ea856a80d7029c18a406582be194a031c1b703a6140c0de4061841e08442a94011806e2e5c0088b06809f0d7c4324021885a0082025c28703c5012654e8b3b07722cc201bc03703da07bc541403791722992010c3cf06d600564728372801f23bc139800f0b26149c11e8279077d004e152829b0af5003e2c985270106155c2ae800f0af602ec2c988ef0a4e08f4041855708ea11c408b84cb01a21574007829108da15fc1b4857b01d20a141398279019612440358061092a125c040847f096a1594010805b0a1e028400980cf045e012402580b901b204340398037039a00543a4804f119d012e2e1827100ce1bbc379832b057a028c0e181c90e590126044804a8027012403280630392004c37784090b221d42032c0b90ebe1e143b687810ed2022c21a81c480c712e438683cd0e15003e2c988ef0a4e08f4139800f053e05d436c40138bb60cac03280a300261dca007c09311de164c293823d04e6018c2658279010615742ab80d101960a54035847508e2045c24a8497010211fc28781f50042003c1b484e4801f09fc11e829504f212d42b280990396028c05886c50d7a071c64380a9009208bc0fe80db0236114c00a800f08121cf204cc0b50392070c33587048043008404c40b5816a02fc06687a8817f089c07b80bf0f8e1efc3e5875509ba086a05fc0bf0dda0bfc08c845300e61dfc3c2877b085a0a3a05ac76b110201cc3d840938b26149c041855d0aae11c404980b4819b213c0398766817f16ec2c887848163171c05f80a3019a1b0c35e8c870b2202e406c84fd021a01cc20586990f15) (ReplayFast.packedGroup 6 0x2aac0f68829016d02960088b0500b22da45aa819f021a2d9c43e86c11866039c0f68a6a802300c419f80a50022062e02c8a75159607b40c5847b175a0de4374418b871a2e9a008c1a508f6068c14684b303162a1410980e108ba09141f782ad0daa00420c5c1ed0966302c237851303fe0ab433886871866166c109808d01ce079c28d8151048a062c5f4428d977a29e45e084ad05fd068e5298add11ba07b41e3851310ce0ab44f48c3308ea042410285e1068a039c0d1866911e106961648287051a11ec0d281ed071a20a45ef428d97760e3453c426f801e164c14886de814b0cfc02c803108f609bc2178ba9095a11d40528ba484df11ec19f8059008209bc5d6828711a60a22137c041006211ec19f810d10fa09bc143828983fe166c1448a85071a2f7a144c21305f60794541428795b60e34529426f88f611d43a5843f05be0b841f4831d0b060c7c5ef8adb07720a320cdcc0b181e164c227819b055209140848189045b0a8c08341db88f62e620d2ca6b14fe00d4542418186aa076c62140a5975a29d405281ed05d62eaa052c00f072a1f941d48c4908b20fbc4614041906a1dba018c04100622c345c781a7029605440a7824508f206945e784a91791010623c803116c600c44768b0d0082112c5c788ed049611ec0708bcc80832f3c018c059014a2e1c052804108f200c402c8b091742107c15e8a74814b11e401880a5171a2e6c4188312814b11fc0208181014a08b20f4c47b17c9029625783f508f202945298a8108f6005c5428245077207a2116c04108fe060423c8031177a12a415e8a78830311e40188be7178612ac15e8a86814b07b400b8245014a079c62587770c820e541a58c1b05c20c741854041806201640208181170e01645aa8ba1175e0fd43b1890914ea07b413581e7084a05443208a01183602d4443846683030e7c020c47900620fdc116804116c20fd40c08aaa808308b401883f708fe0104047c313171901061fb824b00820fd404786b1015e07b423d8a84815f079c6258641072a306c187408f84962b745298573026e07b41ca8adb084a0b841a289e88083092c53c8ad5026e07b45dd842503ce282c32083450ace0b841ca808f00fe27140578040845b00c41fb847f17ce2e6c5b78ae3150e0f1c50c838d17c20d141708395096e1f6a0c0c45d016d00c623c805908fe00c40d3814f029609140a88181045a2e1c5d484a9034908b60188181038701645d74181833e111a018c059006206045aa4031806211fc0e18181045909360ab826e845b01645c38059049629d45658137174e1bdc1f786b103a711ec5d6406b88621a9462a83e3074e1b7c07b806b0abd070e02c8baf0303043401840b788f62db2018c47b08f2016401881c3016e2d541e2819f16da2da42d0818110fa2aac1dc882a816f11e4018847f00b202dc50084b100b2074c5c58a770496115a0e9c05903a62e241478ad083a70164565846b170d02de23c81c3006211fc0cf8181016e09340e989ff144204dc4f341d3878a08b42d081d2849b27944fe8137143d074e41581570502074c4f540b7849a02da131c13714c109360aa83c5045a20ac2d0824d051e2e52126ca5d158e04dc57a422d87722af456d813714a5070e143818d077500c65b7847f08f201645d7819f0612067c50c815517c2123c0688c0b0ad218642ea85350062039c0a1860318be098c0e18289045a192c1268483150d11fe23c833e888f0434223446d8496113a208c47517210fde1fb841088072114201446b8772110a22dc47917cd115e0f6842483ef242c5c3407583da092c0fb807488a711d456c444b95e62b043558a56878f07b42b7433f807a2c4a16bcbb509622d6a05ac0b5138102de5b68b9917da2a1409b8bde807b00f41cf8b0c807b2c1c586833f016e00f458582d7089628b410c8475161e12ac1238189151a06fc1e38b10889710ec22540eb832a03ac1778b1085af02dc16b844b841e2bf216bc33f160e2c3401e8b0b160a0b5c58784ab016e2a341e38b11006a112a1e3c1c708f62c5c44c8b15001e164c1ca86df078e232a16bc47508a500f605b82d7007a10d6119833707450b5e05b805315fa11d45878b05086a28b443284570dca0d2c16b8b10886b02dc0298afd08ea2c3c0cf810d162221f421a44578802226c36e833710f910ee0d382468433002457e40b796322c1c546889309522c3461b80b708f62c5c10c888e880710ec201445384462bf2225c47b162d0cfe4d7800315190bc619f82f080c705b419d82fd00c6190a224c3f50485111e0d380170c3a029402a42b38ab20aca222c31706360ff40e54443849607a221fc3a5074e1b7c21ec0f7068d10d6448889a88670e74348443186ba18ca217c19f0dc90c3e085830e884b055413543fb873a1092044c32701110d46368814e85df0d442558c0b00e60bbc11883fa885b0554039442b8496308a214c39d0d9510960f8858c81fb12f407e82e8883f12bc2558bb48833144c3c88c36882b2cfc2558b4c83d316840f44411882223a42568bf2881b12a4125840c851f084c1474411896223a2205ca8f01722a7a0ebc0f103ae03ca203c1df0c3d0fde25984ab095e2e0a026c5cb064e1b8c02684fa87bb1904318824b0bc90a3610988cd07650266203809884570a34115423384660b7210dc41f0435)) (q (ReplayFast.packedGroup 6 0xc0e2b88392841b0df4240861f08c2083421041bb8da2053c0dd814a85ff2e142518b7e85df12cc21542eb849612c416bcc3703fe30942ea85e485ab05bc07740d989421b0427a84ff0d5e036213ac27506a10b360ba860f05a10b26211857a81b3130406c848a85672d542538ba6855301645574291800a271406a89ca81bb17ac06e830704850a3e4898b94851300144e84287894e0da2139c34502f21d4c33b84cf0ca204d2136cb63094e2f1a127c24f00d9099e22c843c83bf077c09a424f868a09ca016c275012600b20dbc175036d089611284a5095e2f82095c163025508ce22c835d08890036006814a844b2eec2518bc28443092c437402382620be4011421998361a1c23386390d1d076e0058ae28217042c1ed41c186b6034c27841bb82c60964168409984ce02620dac4590565026e04d8030802300440184181830228b20d2c1c704dd068e1f7825f0bde091a0c0c0310431040e01e8a9281f30b5c25684a916bd03ae25184a115f103a6621824f030103263e781ca81431004432847908f618f2039c47b0be1013626780f906cd00c623f803105d5010e3438862806300c40218a49147a01cc51980a114760fd40268a22814328f4511824b096207b409b804d084a29041f786f713bd01ce52480731445013612584b103da04dc2128c4b1482277c1ca839b009901ce23c80eb1485010e02180a100e62d8c206826c80e7010c03980310142242414886ab16c20b342a040438062001c57140198032010a050c0a114f611e403980a114f203241668a80819300c454380a180e6028423c81ed0192040c07440c988f207b40648bbc820711e41fa82211836001c1128adc814301cc0188bc308f22f9c25582bc80e701cc01880a10346040c05d41a383da040c0c581a300b20c445b141a383da2d543b184b11851062e0e18bce814301cc01884870206062c05080bb817629ea050c1a303da02820d1c8fb174e128c15e418b82062f3c5d788fb150d050e1548bca81430324136407388ea00c403980a1028610340d141438962302423640a1943210b422d4073814201cc5b140eb83da0322050c0a100e611e416481ed01d32f24064c4a9083102860398031179d01ce0188073014211e4064805916a903261c284a9057a02ee02c8a74814311e4018807301421b9405d8b69057a2a0205dc0bb13e20af44f140bb817621f4629800703da293205dc233063a0a3c15e800714b5028625184a908f21b945ed407394322f640e186e517c211e40af823311222f9a01bc4a117cd00c60188037160d00c601b8b8f006e00c4020c059170d00c6018803700822e342598a3500e62e4c6058c0f0ce208c423c8b8d172a1a842b581c1036901ce01b8041171a00c401a81da808300dc0188a3500821b945c9404182ae01cc2cc403788f200dc516803100822c2c0758b12806f01040188037017628f451d8475096602845208479001e0e54521882f189217541f786d5048a315c0a18c270312054410281070d8e101c1c740a1806a028205dc037148a28f40f78a2714460e7437480a188f6291a026c843146d00de0208031006e06ec23a8479031602ec181804c806f06ec23c81a5006e0a1c05d84b303160a9c0ff83ef0b36079c12280a10bc20d1417b82e10756107420d80c90af9028605080e8850f001c56a419b88f213b2026c479009a282c074c0e91425013623c815509da11ec23781ff0ac6306c2ea856b177a066c0268bda84f311d450740e98272065403982ef10f902860aa847909da10b462981ef17c501060188041145a0a8c2178a41071a288a020c47f00620104050837b031606ea050c04108f200c413c80a101d109e637280bb800e0a1a020c04108f6040c05d81bb800e2b5a05dc05917562eb405d817d88ea2e9205dc05901762b2a020c031008205f423c80e882fb01640038aca80831b9423d8031027211e41438041051103a6506842d1791028623a8031027211ec0dd800f0b2602840f582d5048a18b436a857b04f205f407442d5801e0e5462583ef0c7a21920ddc139008221c40ff85d50ad62f4c5d48a1305aa2f6a050c52901420f942078241020e0ae416381ba85f70cd444d403180620bae4888a3481cf26fc02c89ba806311fc0188a33000e2aaa018c0e700620a8c23c82eb05f601645d084ab17510bee5db84ab17910bae17581fe80630a8c23c82eb03fe00c424383a285d71b240f68a7500b20b260038a56855301645d542a3947a016451b40318546016401842a3975212845d340e788f210d40738a3b148612ac15e8a2281cf0a8c21a82a908f611e4073847908f611d415482c909562f245f28bd301762b72164cbb717822ee416480e7877e039a164c1ef01761b242148a54855311e404382a383fe1b240f68291800e294a147c15f022a001c56c428d939a12844e541a58002001c4d641a388f2284a086c6610cd900c65e384a117910046018843b0021039e5df84ab17c5021e1ea8087177902961f683ce802300445c7847908f600445b18bc9095a2f345868ad705fe29ea008c47900222d440088031172a12b40528b9308f62e642378687157a29c41558395073a003c5cb40a5960e00c40ab8b95095a11ec360882f049a123c35785d5048a04243018189020e11d4151860b172100460088b05014a2da45b084ab14d6) (q (ReplayFast.packedGroup 6 0x1ee12f8401069101e6242814706d6019e1a781c2805f011400a802f0cfa110419985f902a20c743458373069e2f9c08a8bd8805f12140a3892b069e0daa010ca15008a1c9c306839d002a00bc26289f50016019c5078a13142204f43fd802080cf0d7c0b2402f8c1a0e7400a804500ce01e40f8807b140e28141b284a1069e15546248c2b005e282203dc045002a019c220867d063a05445078a13022a284203cc9f913e627ec4fe8441061a19f2033c60d13ea11dc507808b142d006e217835700361772019cb9306522e6a00dc3a103e200ca00ac0a300360054030cba100b22eda019c3e703ce160c32084050841005600d8143008a1c9c019801b00c2002c033801500b22e9a033cbc7094a144c60a8515174501860058b8f17261fac55d4033803601143938283006600140058a11094a0082019ca1b0fba280a017c3ef048a0b3a00dc01b06b100861ce81f1186e15341f5853d079215442138211040e0f4442583bd0452024200dc01b00162b7a00dc0450e4e006c0f88045027200bc005860d073a1ee400a8005004200cc108850d035a190431d85670a1201fc28e851f00ce21d40cb403397be11dc1ea4021873a07c40ff8c37055a15342cd8555041602640f34015873a07c4252854d07d60a64193853d18b20f241f883f30aa2144410880050a1603ec2e283d100f2212c00a802100c213e4246402f808a04e400d8a0d0166284200dc045058627d4004800500162e4c5c7839d0f72011409c80f5094a15341f58299064e07fc2378c0b07e20fcc2a885550a2215a43108c1b0a6a01ec0ad801b005e035c03e81eb03e603cc0788151021200cc2618377055e193427b864701fd01f6298815b00f607fc2b483c90a3e01f42a585370b0e02442fd86f10bfe181432584d308aa09441b7803302a205740ec8677056a0a1410f886b10da0b6c43440d7864e12942c681eb01e603c40a881090c7e00cc11b83c306ea1582017c28f069a005200dc3cb07a20f4c017851d03d603c400d849d0efa0dc43bc40998132147a059c39d0f7207c4252854d053214f461583f10aa21554105807f0a3e09c427080b281471a74022405789ce1332022c0a314d6028c0228057009e07740a285a901ae0edc0738b7f16ba2de45c084a10d7d039e07388370d7e2d8a073c1f110ba039c5ab40d781462dac0228057014607c40a98b6301ae166c286891e82a7011402b804f0b52028c5aa41458146011402b804f03ba16a41db814502a60bfc35f8b7882a7028c02b8045009e07742d483b703e20e4a0a2cb5f16ba2d641a78b568147011405181dd009e0a2c2178b868147028c0a98145009e028c022800b0b5229420a9c059118d051653880a3870a028a058c05904d9028e02b804f008a16a4159804500ae013c2d4800b0012144c60581530be61424607824f008a015c02785a915a20644002821517fe09941248ad3014607c41ce884b01620512127ca370e3a0fbc1308c4882a7002c566405785162e1c02285a90551006602b801881cf30ac2a68c37048a0fbc2aa82ce808b011418c40198ea605e41a280190bc102c60a9860280af05e4176824e808b0d6402b82a90d521d4c11c820104fa02c4005827b02f200240228855054501162598513182a0014022831d1356098416c405780ae02760058ad715b6294c3f58aca80af048c15480570012002c16b824b144e01a400f8ae315b62b5c01780d505f22b8456c847715ba064406e40578552015c354875302f208e4100827b013a215445d409d8d521d4c11c82010d5209f404e80b182f20d14268409d800a039a02bc8bb09660aa42ee8c3718161a146078b9300ae035401f80b1051d015e5cb8b8f17360d54538403f80d2304c02b8189013a198c0a8803e875f092c16bc4b305ad0a0e4f089f713f61fac4f94071826216e4038427f821209fa015c0f301e2075c120878680530a0c30080290055025e2328096875718dc1b1411b8c4e046c2e442dd85ba31c417042e78c6a11420d9c1b3182503061738bc480ab030402a40778cf201dc170439f941e163450b439396de16145b34273896224a2127c24f04e50c1e168816f0c1d0bde3fe83c88553013c48d429b970e0a2e02c8b8e84cf1d2c220843f0666099c04ac2e105be0bdc0e540718262058404f8655060e01c411d809481f303e402c88ec834b0aa4554404f809e0c6202fc0711081013e1d7838f00be013c253800b05f62b6a02fc04f0016017a06cc1c702e2108c137405f89662b52027c0d9071e0ebc091800911360ccc18e886505f6002c56d89e9144e013c07b8add003e064402f85be828b195c28e40d99262048c1d7838f0016036412289e900162b5456b814515c20f842398ad901522b6c0e3826f15be07c41ce854d07de144c14d857e828b2b5c06a8adb07ae071c56c826f01162b7a06cc00b187a0f840c88145051618bc07d8c2503ce07ac0f880f301e2027c3398adf02a204a456c80d90846069456d438f81fa076a1c3c05917890e16005837d80b22b5a1bdc31f0d8d0de602c8bc886d307ac188436789620f72171c2e30a9d0d3e251834f08650d561fa888a86a3160404080ac863f117c1ec43178cb2196c18b430f80160c2e57184af15a90c261c382ac83330664523430781de1954038801c806f20e401b8be081d703ac57a84a915ed) (ReplayFast.packedGroup 6 0x43c5d7807910662d5403fc619064a06ba03ec5e308f2011a03dca2f000e2a7203cc0fd00e312c4016400d829e073c18d833706660cd435c85810afe13bc0c785f9026600340de4051800626c2027c05108f62c8401cc04f00722cba034cb2500b22cc2027cb370956013a028c0db00222c8402880db00222cbc06d801100d212ac59b406981b6004459d80db0022299c0f688291539018e59c800f1679014606d80111642036c00880398072013e15e8a66808f0164592403981b6004401c86b7008b0bf419d82090c86018c0348050807300e406d83a280872d242508b468073036c0088900805f2cb42508b2a805b00b402c800b158100b60048a35003200bc5c3842f172600140ab8047042a2e5406786a313ea0c741c581ab019e1c741af8281014e00b40a0402f970e2e3c00c80b9011e2e6a016c18900b9007e00a8b0c803700541114019960e005602180190036077400f80150b9e1a740388122803f007c016801900361a740ee80b0803f007c00d869d0e5600b4169801f003200bc00a801b0d3a03d423e86a3009e0c7403f402d805a002400d801f0d3a28ca016c01f00361a745aa801f0032005400d869d005a08ba00fc02f01ea006400a804508fa006c03d8321003e0aec2d98038808b006400d81dd04e600bc0228079001600240cc8a2a80f70d4c022c07b0036006400a807d005a011203ec38900f700bc07a847d003600640ee80150b521a8c18e804f06ae002c143807a809f013c00f407b821a26b203cc8bb005e006c00c801501ea177400f847d009f0d7c0d94045870e2e92017c02f0087006400d85a900120a8a017c123005e005400c801b0d3a00b400581a4805f006c0918019002a0c8401783310ab212fc29581fb060e0aec2d780398802108c2c0402f802a006400d8123005a246c0178191097a062a017c019002a11dc00d8123005a0de40058ad0805b0cdc62a83a708620dfa00dc01b0e4e0aa2015c1f5053e1b52011c32100f1006e00d802305a602ea011c01b14ea011400c8015005e008c0a88039003603d4016844100560c741968a81008629f408a8a7e808b006c1e640398036048c0178a750032005401181670642192416882a1012600e422080770a8a156404581ca805f006c0278a7080370e143278019002a03d4022801b08820cb4016802b013203d400a80190056110410d867d02a20c7404a802e805b19f40b1844100f611f42e7802d013901ee33e816702c61104199832d040607e42d882410a560e9436f80cd068d00ae238867d08820cb43b2807b02ce0ccc01581f90562024c0e086df03f9011600c801b088219f407a8015001a054418e847308ee00be1b5832b022a0c52006c67d02ce058c2208333065a11cc006802f04360c840da82d100fa072a00dc04f008a027c23889f517262e1c5c7801b1729027e00a801905521104022832d08e20266021809906a5027619686df0191026633e816702c6173c168844106660cb40a386d10086053c263829d00b60d7407b86df0f9d011614d804500320aa4220867d063a05445c98b91022a2e5204ac67d02ce1104196823303761b7c0e581f90c6a14ba006c441065a10fc00681f901c9022e1fe80c504b202b203ec0f7018e1b4402e402f88820cb410d81b50cfa059c0b18039005e0c040fc82df01260b4429182a10a8901ee33e816708820cb4190809303821b7c04a404580320aa40a388ba803324c400c8358805f03cc02281d6803f0c840b788c1060d0066017869d003201ec00f8753026208ba00fc02f0d3a01ec03e8015005e1a7400f807b00320bc4021822e80f70054017801900f6022c2c9875302f2124c266408b8966005401780190b9e246c34e808b013e11cc0f5800900e20c22045c01900f611cc1488288803f11c400cc015005e01ec07a801f0132006200fc015005e01ec07a80190b261aa43a9808b03f607e409483070b660b2200cc09d005e1a7418c801f005e01ec07a80190c1a032c0058add0322037456d401f802a00bc091801f065d02662c986a90ea605e404884cd03f2077a048c5930ea605e41a084cd02521202045c5930d521d4c0bc84cd03f2141409a404382c204c404f829705f21764021408980d2037c609407b805e1a7403d407f96ca2d5408689b880fb2d9c5b187eb16a901ee03d838f063101ee5cd802f171e0fd407a81f70032090c5c9401f80d2007c03d823f05e6073436f834280f701a41b080c280f305d446082cc80cf0dec00740458ab61e1a017c2a90e4e0dcc1ac860d05520cbc00a81730016001425a808915c600bc4d640438a46127a006c00d0067058c0e880ee805f1924190800d801a00960b38274801b003407940238c92052c0a686750f0603ca010c131013e0be4011823d0476127c0f08024802b24c4051801480370e6c1b64015808a0054010802f02d605841c0816b029a091400d402f802a0114306802f0066285403f8bdc806701ec1ce803303e20e7403c8067174e2f8441c844d008611ba019c033170d00be0108045025600542388317065e19f40b38441046606ec0e5812f0c6a0bd424f4021808a1c9c01780210c1a00545ea8bdd00fa01fe5d5839b098a0db40048be306be291203ecbdd002a0114220867d063a054408a8be3028e22d2017c0450e4e011400a860d123600bc03d806706e5)))) (q (q (ReplayFast.packedGroup 6 0x12b43034001801a0014008816b005e000400440058086001454e40438006002201bc08f163500be0d3814a803f118c19e826e801b003400f802f00e600da000c0030002289a01bc0050d6e007c0068009000a01f2017c005006e11e4027401f803e248400f84a7001a09cc029809e803f20dc006829300a611e458d40178c22068416a400d801a001400b8b2e801b003400bc479010d003603d8005800a00260068009002e0892004c00d00e21c9c00f802f095e0022017c043005e005c5974043802e005400f88b2801329240048043005e005c2578b2e808700bc0068b3c805f005c0388011005e05ac1348479014900be00b800d08f2020a00bc071002e00bc34e8010805f0034017804f002e01c40828045003e010a00bc071009a1c9c00c8016809b0134017800d009f2cf42518b34809b01c40068011009a013c23c828c809f048405e80f1013608d40d38106809b06740d4816b0296053423a804d02b2047c07681f9041901360b58629084100be00a801f005e128c1b5804d002a007c45d404d80e210bc00a801f030200243a78a3711f6288a021c1d504120cec0b6835b0099005e00f8043002e0caa021c011001a240200fc00d003e010c2578b9a80870034021801f00220c3c591401f80860034187801f00860044597401f80e200440068139095e007c59e404380e2051c00b8b13002e2a040388011002e010c0278bc9001a002c47d805715a1013e0278b0080872e5400bc4a90086005a02bc42f01d5010e254802f801a076a00bc071002200340278b02801b00340388073002d00960908025017a03c40d382350249003600b807100ae006412f80530086003402c802e801b053422084010019026654e8053802a014a02bc071002e15d41d1872700e1005e02b80170132005403880b1025a1bfc05d40b180ae005c04c801500e226cc25289b702d619da02bc017013201c405880b3002a015c05dcb2f094a005459a405782d60524069859700ad02ce04c8017002a105a058c25f00e1022e045869e802f11e404c8071002e0094052c9cd09562712045c25504b5009605e869d0135005e04c80710116067423c81a7002e1a740a5816b004a029409283390ce5022e0388099086e0054038872701150266038801901620264008804f15fd0266255801101322c02058c019017217b204fc4791669026605c804e81171ed420a407b894a2cd2038c07100f6005402980b9161601c403d8015017212cc582407b8032241a01dc03b108101c60388479106e01c4008807108f201c403d808b137212b44e6408b83ba048423a865d04d203c40458335033e03a417081850a4a1d62045c08b014203e204bc841030a025c093408b824203c432e81dd120e00760908201047608d4092801d0d36219203dc07100f612ac259854080f701c40cd8b6080f30ce414a407180322c6c2568b36809718440ba80ef01e607ec08e4049802a02e40258049067d012e2b2808e803f12bc00f808f0956005405c8b130093005405c84370301007e2578b6f009212bc18280151256007c58c81af048a054435681ed150d012625584af17cd007e48486db1255006602489310092007c03c84770032012c05c807117820a945f64071817211c403881ed039214345ec8bb90c821a1c1728ad880e302e4005830b08e22e44038810f03fe18640718151035e1732038c0b9121200b45b08313011d012e00d8048803301e4024801508ee014c2d4804b03022c5c00c8b19028e067c1088b0510fa06e2025c079009200542d4847700a611c40258bd717b2283c0388b65028e0c52038c155044e01c2025c04900f216a400a8053001610bc0258147065d012e087801510fa038c61989050a25012603c847914ce012c0248b3500f616a44f7815f0116314c04ac1ed1641022e23c8049166a01ec23b84a3094e2cf42f88b1a80f711e42388049003e11dc5998b35165e129404c404b812a11e457e4049803e11e423b8079009616a41a283b5165e0b8458d83950966012430d404b80f2007c04a80b108f211dc59d8afd08e22ccc49f89430aca13544f7809f165e022c0e3807b163612cc0aa8409054e314c611811302220914025822b04de045c59c407b803e0254058847915fa15940d1807b0db606bc1228151164230bc03183950d6a299a058c01f00f211e459e809f01470a94597409f88f201e419a86a300f501f60a3807c812b007c23c8477012a2cbc2388b3300f210bc59a809f167a121458d8b21094e024a04fc4a30133024c590409580f2007c23b847108f205a40458095038e2ccc59d80990e4e2c6c04e8b3d013e02c4094812d084609bc05140b1863a03c407781eb02a2132413582450bcd027e59d809f01472ce41fd8a66813f0c8406c86c6813b0d9c1fa82188133025423c84b30e4e2c6a04ac47908e22ccc0b4847908ee007c59a84a5012711bc3438b3b153a012410983b311320aac15685470b7a2ce2045c479136201fe0018a9c80fb0004517401f88f22cc423b8bcd08e22e3c00f8bc5039229ea03cc07d002a01fc0298009011628dc5d78079028e2d52045c059002a014c3a78bcf028e01e45b1407f80fa0054238808b178a1d3c5868bb70172043c5e78079106601fc5b1408b80b2022a047c015160a02e45b7408b80fa002400a847116122e9451b8ba10172) (q (ReplayFast.packedGroup 6 0x3d40008005003a0ba45314035956e2bec1318a948057005407a80490172102c01a8a948053007c56a800515b6008c5558029005603545704029800a007c0148023003e00dc5578ae515422bcc1d78010806f008c002801f008e004401b8aad05d62baa01bc011004600da00bc0170079011e54f8aa3154a2a5c04e824b049a2a2a01bcad7155602745714029957e2b1456084491591009e0fd81868047001400f8023002a2a7423c847515aa2b6c56e8ad915ae009c12382a515c5009e0c481a7037e289a011ca8d00222a7455e804314a500160118a9d00220014013402381ea008c0008019002a040c05c8add14a62b8c555819100e9008e55e8019002a00a4081400985760ae415b80770012063431b83ab080601bc01180790e65000654c8001154d009e00f8ad50e4e2aac55e8ae3013a2b5a00fc019003610bc56d8027157a00dc2298add003e006c27a807b012217541188ae115c616a42d0817b13d2021c0c4822106962aac18d80ab029d00f632e82690242017a013c027002a2a72013ca9d003600dc55e801f085e040c013803d0422085c03e8ab6807b2af403d859b007a2a4c0f28a5c807b01ec2cd803d03ca294a01bc037003610bc220831d0b5202640398adb15ba2b64555882713d100ee2d480730e6609a40f1844104ce00c201bc0530d2d007e00f802b88f62a7200fc015151a006c217847700a6246c013801f005301f45294027803a296c5318a5d02ae034412581910baa020a00ec1ed0622007200fca4d018e043c2398ab0803b0e3457b401b86fa2b2a00bc7330242013c2dc4013872a02b2007c00f003e02e400d400f81ea001c14d8007003e005c009800f003a226c53c8bbf03e211d423d8026801f0284007401d8052004c008817902ee005c003802b08ea1ccc23d81eb003a009a015c31d007500a600b80071742028423d8475006d004e008801704d200ac0098007063a226c36384d1099e2e845058bb7075a01940144013802211d40038269008e028423d8013006d011e003802b002e011c5d0402b8022005c00381dd00c1009e5d08bbf17722f045db85490191005e1828017004e003e00884750b26003c0b88179000e0c7c47f861102ea108c015857b07f216bc2d9838308ca0ea2013c475002e00440bc800708f6009c01bcbab174a29d45d180df1759009e08c80b3064628544f181f101b9005e01b8305002e009c1918047800e00440338269007711d4009c0b300261e340604037800e2e8c00b8027060a001c0338bab14ea11ec5d680df02f9005e0038017002209a405a4017806e0c7401d8059002e29ec06c8bca802f003c0088395002e00ac1f780c2807700dc18e8279002209a406d899c806f1b1c01b8a15002228341348399133a11d406b8a0e806f004436386a909a219dc2cb8200803f2cc40238007800a004400f803b006e006402d8b3b16622cdc01c8b1b000e07bc03f856f136227bc2d58054800f00dc00280110076016c00c8b3100722c6c0038a6680b70014008803b1641015659980df14cd00de01b803b800a083a01bc00500222bf200fc005002211dc17d8565067e02e401f8b2f14ce2c8459b8b310072228c01b859b000e079c122804d0a1202ec1ce8860800b001400f803b001e164c00c86df04de0ffc12b825d0af216b423e85cf036d00ee002801500762cc200fc461038a0cf416e801908c5001623c8004801306c402a400588f611d4002825d003e0aec15c82b700da1c9c17d820100ee018c39980f301e20d4418e833d0d26054408083ef07fe029c1b1805b0012026c03d85d5177a15ac5b0400588ea01b423d872705f6012c00281eb058217f415f811f046a19dc03b8151010a091408381890112025c03d8c250baa079c3318b508113025c03d8c250baa079c0418b52810b018c1a884c91059018e16e82e1082605fa01dca6716722c841ce8a9d018a023404f4031806209a40908611007500fe04a8a66800f2a740f68b39000e09141258b3d00c61b541ca83ef072219fc34485f30109001e0f68877019a27bc001800702a226c410e8059068a2c92016ca67166a19943048b2501aa2cec23b8a9d166e0c1459a8003000e26c42398b33015201ec4f785d5011221e401f4001800200b206fc00107f5024e000809281bb00041cf40db8002043206cc0011079035e000873e81a7000441440af800202ba067c00105950336000826a8197000407040c9800209da063c00110cd0316000853c8187000433740bd8002226205dc0010a9902ce000858a8163000415640ad80023122052c0010765027e000861a8137000460c4097800230da048c0011815023e00084c0810f000426f4083800204fa03ec001057901ee00081fe80430f5c0104071800212da02bc2e105be0c74171404f847608e442c4007800e11a2017c0010325008e06280ac8027000463f400988f600c451e8009146e291c23a801303d603c408f82b1146a1a040008a3f148a22645134013946a00041568a470426289a004c2d3009e004c23a8008802700c423a8733002607ac0174013806211d42c9809100460484399809b0576004c03c822c809f0e541cc83b0809b00042894045800211ba021c001078100be522800105ed003604b8268801300044d08a370e7e28fa002c0f101e605dc08e4001800a000400480031556) (ReplayFast.packedGroup 5 0x8c05e8beb0c220064217806d0096002400189d302420032011c0130016206c00c800b004607a459b402380460064005801500222bf401c8b1b001e2cd41c68a668047002c0118025001e11ec59a4025801e2f7a011c015012e30940488231004200d40f581e7048a008c25a8021004a0e5c2bd85830a4a042a012c4f50032167c04080bf010e06241a5814f00ba2db40ca8a468047005404b8c25004200d40f581e7048a02c410284f5096a0244118804d0d5e0114005801d08f6008c012859f0b5e02fc04381890696009c0a78b1b02760f7c18e8062804f002c00d802703f20b440198865163600b459740258b02151421c811a80470b9c29085428043002c00d8059164a074c00d801500020ee405e80d3014a01c416281428027006400d805900422ea4009801500021acc0e940218036004c00c8015000211ec022868700422f941dc8213019e0c0c01140218026006c00a8011004211ec01280010d6620ea010c0210032004c00d801500022da435980b68043006400980210052004400a824b004607a400a8369006900a6015802916cd00ae0088001004a1852014c011002a00041258003005e04844e5402180260044217872700220054000802116c20c4400181eb0e662712010c2a50035004e005801b00b22c940098b3900422cd421780a2802700640058b3700360164592801500522bf40158b1b0e4e2cd404b8c25006a07ac0f3801302a219f2009c01b0d821abc27a83df011e0c742b6801305c100d607980f102a209fa015c01b00160164592801900522bf459b801504960274597842f166a184c20689ef00d628ba014c0190016005401c8b1b007e0c42011c01501960002010c00b003600541a78a66803f1a0c129869e803b0004005847500a20074005847515fa002c23a8015000211cc59d803f01a500760108475001601a200ac0010ba6104400d8001002a0a6c00e801108f211ec3938b9517322e4c36083b909fe1abc04f839500ad005600d804116a2002c590801f171a10bc2d48011002a000401e891c803f007423d8b9900360a945cd800701aa2e4a00ec00b1641006e00d800b1661006e23d8011171e00045e680d303d61ccc41f400b8016000200ac2c7057e060c33b4005833a022a000c01b0046007c0148001155a2abc02482a515710006002801d0052008c07a8001002a00ac23b81028057007c05c815700562bac09b8a54805702e4177804314c50016011802901ea000400a8005003e2b9c5778ab31522296c05c81ed15ee0fd412580ae803b001456d8029004603d40008015003e00ac01a8aab004600a407a80010422005454680290046))) (q (ReplayFast.packedGroup 3 0x1c48a80098772084c2fb8a7c800f000c00e800b1219001600e800b00062ccc48b801d0006000400d8059174a002c59980110c2200145b2800717a203545dc803b11f1000e005801b002a008c29880030022024a001c009002a006c0008023017a0034001800f17b9000e00680090002008c010800b000e2cd4308800500260e5417080031396005c018401380162cd4000801500361ba40f587330c29003600a801b0002008c05e82130772008400c80a5013e02c42a3839503d600d42958be28013008c01080130032002c00a8001167a2f9c008800917c200d40f580d28013004c00080210036002c59e8011002a) (q (ReplayFast.packedGroup 1 0x600a80010006006c00e800b1666001c48a800517b20ee4221862280130074001801500360024000400580360074005800316660054000800517aa) (ReplayFast.packedGroup 0 0x1600740018b330022001c48a800917aa1844000801f16c9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20421 : (runProg 6 (evenMask 217) (s20421,get4 s20421 0) p20421).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 24] [63] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h35 h50 h51 h57 h66 h73 h77 h99 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u74 := (R u77 (R u73 (R u65 Z437 65) 73) 77)
  have u75 := (R u77 (R u73 (R u65 Z443 65) 73) 77)
  have u89 := (R u77 (R u73 (R u65 Z449 65) 73) 77)
  have u105 := (R u77 (R u73 (R u65 Z450 65) 73) 77)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have good : Claims4 f s20421 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5376,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z6992 u35 35) u99 99),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u77 Z2341 77),Z3436⟩,⟨⟨Z518,Z5689,Z518,Z518⟩,⟨(R u96 Z1560 96),(R (R (R Z7261 u35 35) u74 74) u99 99),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2645,Z3699⟩,⟨⟨(R u115 Z969 115),Z6148,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R Z1869 u99 99),Z7497,(R Z1869 u99 99),(R Z1869 u99 99)⟩,Z2866,Z4733⟩,⟨⟨Z1144,(R (R Z6596 u35 35) u99 99),Z1144,Z1144⟩,⟨(R u112 Z2067 112),Z7682,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3157 u117 117) u121 121),Z5045⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5413,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1409 u75 75) u89 89),Z7029,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,(R u112 Z2389 112),Z3506⟩,⟨⟨(R u77 (R u73 Z651 73) 77),Z5751,(R u77 (R u73 Z651 73) 77),(R u77 (R u73 Z651 73) 77)⟩,⟨(R u96 Z1603 96),(R (R Z7325 u75 75) u105 105),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u49 Z2682 49),Z3767⟩,⟨⟨Z1018,(R (R Z6251 u75 75) u89 89),Z1018,Z1018⟩,⟨Z1930,(R (R (R Z7579 u35 35) u89 89) u99 99),Z1930,Z1930⟩,Z2985,Z4791⟩,⟨⟨Z1178,(R (R Z6739 u35 35) u99 99),Z1178,Z1178⟩,⟨Z2156,(R (R Z7733 u35 35) u99 99),Z2156,Z2156⟩,Z3222,Z5087⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5541,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1457 96),(R (R Z7140 u35 35) u99 99),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2432 112),Z3560⟩,⟨⟨(R u77 Z764 77),Z5836,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u96 Z1649 96),(R (R (R Z7346 u75 75) u89 89) u105 105),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z2756 u50 50),Z3830⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R (R Z6414 u35 35) u99 99),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1966,Z7608,Z1966,Z1966⟩,(R (R Z3025 u51 51) u57 57),Z4869⟩,⟨⟨Z1201,(R (R Z6839 u35 35) u99 99),Z1201,Z1201⟩,⟨(R (R (R Z2237 u75 75) u99 99) u105 105),(R (R Z7774 u35 35) u99 99),(R (R (R Z2237 u75 75) u99 99) u105 105),(R (R (R Z2237 u75 75) u99 99) u105 105)⟩,(R u48 (R u32 Z3274 32) 48),Z5172⟩⟩,⟨⟨⟨Z354,Z5597,Z354,Z354⟩,⟨(R Z1514 u89 89),(R (R Z7186 u74 74) u75 75),(R Z1514 u89 89),(R Z1514 u89 89)⟩,(R u112 Z2478 112),Z3632⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z5996 u35 35) u99 99),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z7368 u35 35) u75 75) u99 99),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,(R Z2809 u51 51),Z3866⟩,⟨⟨Z1119,(R Z6517 u89 89),Z1119,Z1119⟩,⟨Z2023,(R (R Z7652 u35 35) u99 99),Z2023,Z2023⟩,Z3103,Z4940⟩,⟨⟨(R u96 Z1247 96),(R (R Z6906 u74 74) u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2273 112),(R (R Z7790 u35 35) u99 99),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3375,Z5273⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5391,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1369,Z7000,Z1369,Z1369⟩,(R u48 Z2360 48),Z3452⟩,⟨⟨Z522,Z5694,Z522,Z522⟩,⟨(R u32 Z1574 32),(R Z7269 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R (R Z2649 u50 50) u51 51),Z3706⟩,⟨⟨Z989,Z6164,Z989,Z989⟩,⟨Z1879,(R (R Z7522 u35 35) u99 99),Z1879,Z1879⟩,Z2890,Z4743⟩,⟨⟨Z1148,(R Z6640 u105 105),Z1148,Z1148⟩,⟨(R u112 Z2074 112),(R Z7693 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3179,Z5055⟩⟩,⟨⟨⟨Z261,Z5482,Z261,Z261⟩,⟨(R u32 Z1419 32),(R (R Z7061 u75 75) u105 105),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2404 48),Z3515⟩,⟨⟨(R u77 Z660 77),Z5770,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u32 Z1630 32),(R Z7333 u75 75),(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R u49 Z2692 49),Z3774⟩,⟨⟨Z1027,(R (R (R Z6260 u35 35) u75 75) u99 99),Z1027,Z1027⟩,⟨Z1943,Z7591,Z1943,Z1943⟩,(R (R Z2994 u114 114) u121 121),Z4816⟩,⟨⟨Z1187,(R Z6760 u74 74),Z1187,Z1187⟩,⟨(R (R Z2184 u74 74) u105 105),(R (R Z7737 u35 35) u99 99),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,Z3236,Z5111⟩⟩,⟨⟨⟨Z308,Z5549,Z308,Z308⟩,⟨Z1477,(R (R Z7144 u35 35) u99 99),Z1477,Z1477⟩,(R u112 Z2437 112),Z3579⟩,⟨⟨(R Z775 u75 75),Z5855,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1653 96),(R (R Z7352 u75 75) u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2780,Z3847⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R Z6424 u105 105),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1976,(R Z7614 u105 105),Z1976,Z1976⟩,Z3054,Z4899⟩,⟨⟨(R u32 Z1218 32),(R (R Z6850 u35 35) u99 99),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2241 u75 75) u99 99) u105 105),(R (R (R Z7778 u35 35) u99 99) u105 105),(R (R (R Z2241 u75 75) u99 99) u105 105),(R (R (R Z2241 u75 75) u99 99) u105 105)⟩,(R u112 (R u96 Z3300 96) 112),Z5188⟩⟩,⟨⟨⟨Z380,Z5653,Z380,Z380⟩,⟨(R u32 Z1531 32),(R Z7228 u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2483 112),Z3656⟩,⟨⟨Z920,Z6020,Z920,Z920⟩,⟨Z1838,(R Z7373 u75 75),Z1838,Z1838⟩,Z2823,Z3874⟩,⟨⟨Z1127,(R (R Z6533 u35 35) u99 99),Z1127,Z1127⟩,⟨Z2030,(R (R Z7656 u35 35) u99 99),Z2030,Z2030⟩,Z3109,Z4977⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z6923 u35 35) u75 75) u99 99),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2285 112),(R (R Z7794 u35 35) u99 99),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3393,Z5333⟩⟩⟩,⟨⟨⟨⟨Z159,Z5397,Z159,Z159⟩,⟨Z1375,(R (R Z7004 u35 35) u99 99),Z1375,Z1375⟩,(R u48 Z2364 48),Z3467⟩,⟨⟨Z590,Z5706,Z590,Z590⟩,⟨(R u32 Z1578 32),(R Z7315 u75 75),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u115 Z2659 115),Z3758⟩,⟨⟨Z1002,(R Z6212 u74 74),Z1002,Z1002⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z7534 u35 35) u99 99),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z2958,Z4752⟩,⟨⟨Z1161,Z6668,Z1161,Z1161⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z7699 u35 35) u89 89) u99 99),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3184,Z5067⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5526,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1431 32),Z7105,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2408 48),Z3524⟩,⟨⟨(R Z694 u13 13),Z5784,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u32 Z1639 32),(R Z7337 u75 75),(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R u49 Z2699 49),Z3813⟩,⟨⟨Z1031,(R Z6284 u75 75),Z1031,Z1031⟩,⟨Z1954,(R (R (R Z7598 u35 35) u99 99) u105 105),Z1954,Z1954⟩,Z2999,Z4847⟩,⟨⟨Z1191,(R (R Z6809 u35 35) u99 99),Z1191,Z1191⟩,⟨(R Z2188 u74 74),(R Z7748 u105 105),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3251,Z5134⟩⟩,⟨⟨⟨Z336,Z5570,Z336,Z336⟩,⟨(R Z1491 u13 13),(R (R Z7178 u74 74) u75 75),(R Z1491 u13 13),(R Z1491 u13 13)⟩,(R u48 Z2465 48),Z3613⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5859,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1658 96),(R Z7358 u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R Z2785 u114 114) u117 117),Z3855⟩,⟨⟨Z1095,(R (R Z6460 u35 35) u99 99),Z1095,Z1095⟩,⟨Z1993,(R (R (R Z7634 u35 35) u89 89) u99 99),Z1993,Z1993⟩,Z3075,Z4914⟩,⟨⟨(R u96 Z1232 96),(R (R Z6854 u35 35) u99 99),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2248 48),(R (R Z7782 u35 35) u99 99),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3318,Z5200⟩⟩,⟨⟨⟨Z471,Z5659,Z471,Z471⟩,⟨(R u32 Z1535 32),(R (R (R (R Z7239 u35 35) u74 74) u89 89) u99 99),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u115 (R u113 Z2602 113) 115),Z3665⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z6092,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1856,(R (R Z7380 u75 75) u105 105),Z1856,Z1856⟩,(R Z2837 u117 117),Z3878⟩,⟨⟨Z1134,Z6568,Z1134,Z1134⟩,⟨(R u48 Z2044 48),Z7662,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3121,Z5014⟩,⟨⟨Z1317,(R (R Z6973 u35 35) u99 99),Z1317,Z1317⟩,⟨Z2300,Z7811,Z2300,Z2300⟩,Z3399,Z5352⟩⟩⟩,⟨⟨⟨⟨Z186,Z5404,Z186,Z186⟩,⟨Z1381,(R (R Z7008 u35 35) u99 99),Z1381,Z1381⟩,(R u112 Z2385 112),Z3496⟩,⟨⟨(R Z616 u75 75),Z5740,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1599 96),(R (R Z7321 u75 75) u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u115 Z2664 115),Z3762⟩,⟨⟨Z1014,(R Z6228 u74 74),Z1014,Z1014⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z7538 u35 35) u99 99),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,(R (R Z2967 u50 50) u57 57),Z4768⟩,⟨⟨Z1169,Z6700,Z1169,Z1169⟩,⟨Z2144,(R (R (R Z7703 u35 35) u89 89) u99 99),Z2144,Z2144⟩,Z3207,Z5080⟩⟩,⟨⟨⟨Z288,Z5537,Z288,Z288⟩,⟨(R u96 Z1450 96),Z7133,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2428 112),Z3542⟩,⟨⟨Z742,Z5825,Z742,Z742⟩,⟨(R u96 Z1644 96),(R Z7342 u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2749,Z3825⟩,⟨⟨Z1042,(R Z6408 u89 89),Z1042,Z1042⟩,⟨Z1959,(R (R Z7602 u35 35) u99 99),Z1959,Z1959⟩,Z3018,Z4862⟩,⟨⟨Z1197,(R (R Z6820 u35 35) u99 99),Z1197,Z1197⟩,⟨Z2205,(R (R Z7770 u35 35) u99 99),Z2205,Z2205⟩,Z3259,Z5156⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5576,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u77 Z1506 77),(R (R Z7182 u74 74) u75 75),(R u77 Z1506 77),(R u77 Z1506 77)⟩,(R u112 Z2473 112),Z3617⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5871,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z7364 u35 35) u75 75) u99 99),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2796,Z3860⟩,⟨⟨Z1104,(R (R Z6505 u89 89) u105 105),Z1104,Z1104⟩,⟨Z2007,Z7647,Z2007,Z2007⟩,Z3081,Z4923⟩,⟨⟨(R u96 Z1241 96),(R Z6863 u105 105),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2255 48),(R (R Z7786 u35 35) u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3333,Z5225⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),Z5671,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1556 96),(R (R (R Z7257 u35 35) u74 74) u99 99),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u115 (R u113 Z2614 113) 115),Z3675⟩,⟨⟨(R u3 Z942 3),Z6120,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1860,(R Z7394 u75 75),Z1860,Z1860⟩,Z2852,Z3882⟩,⟨⟨Z1140,(R (R Z6584 u35 35) u99 99),Z1140,Z1140⟩,⟨(R u112 Z2058 112),(R Z7670 u105 105),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z3152 u117 117) u121 121),Z5026⟩,⟨⟨Z1348,(R Z6986 u89 89),Z1348,Z1348⟩,⟨(R u77 Z2331 77),Z7845,(R u77 Z2331 77),(R u77 Z2331 77)⟩,Z3420,Z5361⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z5378,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R Z1359 u74 74),(R Z6994 u105 105),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R Z2342 u105 105),Z3437⟩,⟨⟨Z519,Z5691,Z519,Z519⟩,⟨(R u96 Z1561 96),(R (R (R Z7262 u35 35) u74 74) u99 99),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2646,Z3701⟩,⟨⟨(R u115 Z971 115),Z6152,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨Z1870,Z7500,Z1870,Z1870⟩,Z2867,Z4734⟩,⟨⟨Z1145,(R (R Z6598 u35 35) u99 99),Z1145,Z1145⟩,⟨(R u112 Z2070 112),Z7684,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3158,Z5046⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5414,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1411 u75 75),(R (R (R Z7044 u35 35) u74 74) u99 99),(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R u112 Z2390 112),Z3510⟩,⟨⟨(R u77 Z654 77),Z5752,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1605 96),(R Z7327 u75 75),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u49 Z2686 49),Z3769⟩,⟨⟨Z1019,(R (R Z6252 u75 75) u89 89),Z1019,Z1019⟩,⟨Z1931,(R Z7580 u89 89),Z1931,Z1931⟩,Z2988,Z4793⟩,⟨⟨Z1180,(R Z6752 u74 74),Z1180,Z1180⟩,⟨Z2162,(R (R (R Z7734 u35 35) u99 99) u105 105),Z2162,Z2162⟩,Z3229,Z5095⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5543,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1458 96),(R (R Z7141 u35 35) u99 99),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2433 112),Z3561⟩,⟨⟨(R u77 Z765 77),Z5837,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u96 Z1650 96),(R (R Z7347 u75 75) u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R Z2757 u50 50),Z3831⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R (R Z6415 u35 35) u99 99),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1968,Z7610,Z1968,Z1968⟩,(R u115 Z3030 115),Z4881⟩,⟨⟨(R u32 Z1206 32),Z6844,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2238 u75 75) u105 105),(R (R Z7775 u35 35) u99 99),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,(R u48 (R u32 Z3280 32) 48),Z5174⟩⟩,⟨⟨⟨Z377,Z5616,Z377,Z377⟩,⟨(R u32 Z1520 32),(R (R Z7187 u74 74) u75 75),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2479 112),Z3637⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6004 u105 105),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1818,(R (R (R Z7369 u35 35) u75 75) u99 99),Z1818,Z1818⟩,(R Z2810 u51 51),Z3868⟩,⟨⟨Z1122,(R Z6520 u89 89),Z1122,Z1122⟩,⟨(R Z2024 u99 99),(R (R (R Z7653 u35 35) u99 99) u105 105),(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z3104,Z4946⟩,⟨⟨Z1255,(R (R (R Z6908 u35 35) u74 74) u99 99),Z1255,Z1255⟩,⟨(R u112 Z2279 112),(R (R Z7791 u35 35) u99 99),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3378,Z5308⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5393,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1371,(R (R Z7001 u35 35) u99 99),Z1371,Z1371⟩,(R u48 Z2361 48),Z3456⟩,⟨⟨Z531,Z5701,Z531,Z531⟩,⟨(R u32 Z1575 32),(R Z7307 u75 75),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R (R Z2650 u50 50) u51 51),Z3708⟩,⟨⟨Z991,Z6168,Z991,Z991⟩,⟨(R Z1892 u33 33),(R (R Z7531 u35 35) u99 99),(R Z1892 u33 33),(R Z1892 u33 33)⟩,Z2891,Z4744⟩,⟨⟨Z1149,Z6656,Z1149,Z1149⟩,⟨(R u112 Z2076 112),(R Z7695 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3180,Z5056⟩⟩,⟨⟨⟨Z262,Z5498,Z262,Z262⟩,⟨(R u32 Z1420 32),(R Z7067 u75 75),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2405 48),Z3517⟩,⟨⟨(R u77 (R u73 Z663 73) 77),Z5772,(R u77 (R u73 Z663 73) 77),(R u77 (R u73 Z663 73) 77)⟩,⟨(R u32 Z1633 32),(R (R (R Z7334 u35 35) u75 75) u99 99),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u49 Z2693 49),Z3793⟩,⟨⟨Z1028,(R (R Z6265 u75 75) u105 105),Z1028,Z1028⟩,⟨Z1950,Z7592,Z1950,Z1950⟩,(R (R Z2996 u114 114) u121 121),Z4820⟩,⟨⟨Z1188,(R Z6769 u75 75),Z1188,Z1188⟩,⟨(R (R Z2185 u74 74) u105 105),(R (R Z7738 u35 35) u99 99),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,Z3248,Z5113⟩⟩,⟨⟨⟨Z309,Z5560,Z309,Z309⟩,⟨Z1484,(R Z7154 u105 105),Z1484,Z1484⟩,(R u48 Z2456 48),Z3589⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5856,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1654 96),(R (R (R Z7353 u35 35) u75 75) u99 99),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R Z2781 u114 114) u117 117),Z3849⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z6432,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨Z1977,(R Z7615 u105 105),Z1977,Z1977⟩,Z3056,Z4903⟩,⟨⟨(R u32 Z1219 32),(R (R Z6851 u35 35) u99 99),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2242,(R (R (R Z7779 u35 35) u99 99) u105 105),Z2242,Z2242⟩,(R u112 (R u96 Z3306 96) 112),Z5189⟩⟩,⟨⟨⟨Z403,Z5654,Z403,Z403⟩,⟨(R u32 Z1532 32),(R (R (R Z7229 u35 35) u74 74) u99 99),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2484 112),Z3658⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z6080,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R Z1840 u35 35),(R Z7376 u75 75),(R Z1840 u35 35),(R Z1840 u35 35)⟩,(R u115 Z2830 115),Z3875⟩,⟨⟨Z1128,(R (R Z6535 u35 35) u99 99),Z1128,Z1128⟩,⟨(R u48 Z2035 48),(R (R Z7657 u35 35) u99 99),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3114,Z4998⟩,⟨⟨Z1307,(R Z6927 u75 75),Z1307,Z1307⟩,⟨(R u112 Z2286 112),(R (R Z7795 u35 35) u99 99),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3394,Z5334⟩⟩⟩,⟨⟨⟨⟨Z160,Z5399,Z160,Z160⟩,⟨Z1376,(R (R Z7005 u35 35) u99 99),Z1376,Z1376⟩,(R u112 Z2375 112),Z3488⟩,⟨⟨Z591,Z5707,Z591,Z591⟩,⟨(R u32 Z1579 32),(R Z7316 u75 75),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u115 Z2661 115),Z3759⟩,⟨⟨Z1004,(R Z6216 u74 74),Z1004,Z1004⟩,⟨Z1899,(R (R Z7535 u35 35) u99 99),Z1899,Z1899⟩,Z2959,Z4761⟩,⟨⟨Z1163,Z6684,Z1163,Z1163⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z7700 u35 35) u89 89) u99 99),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3189,Z5069⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5529,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1432 32),(R (R Z7109 u35 35) u99 99),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2409 48),Z3525⟩,⟨⟨(R Z695 u13 13),Z5788,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u32 Z1640 32),(R Z7338 u75 75),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u49 Z2700 49),Z3820⟩,⟨⟨Z1037,(R Z6288 u75 75),Z1037,Z1037⟩,⟨Z1955,(R (R Z7599 u35 35) u99 99),Z1955,Z1955⟩,Z3005,Z4848⟩,⟨⟨Z1194,Z6810,Z1194,Z1194⟩,⟨Z2192,Z7759,Z2192,Z2192⟩,Z3252,Z5136⟩⟩,⟨⟨⟨Z346,Z5573,Z346,Z346⟩,⟨(R u77 Z1500 77),(R (R (R (R Z7179 u35 35) u74 74) u75 75) u99 99),(R u77 Z1500 77),(R u77 Z1500 77)⟩,(R u48 Z2469 48),Z3614⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5862,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1712,(R Z7359 u75 75),Z1712,Z1712⟩,(R Z2786 u114 114),Z3856⟩,⟨⟨Z1099,Z6480,Z1099,Z1099⟩,⟨Z2001,(R Z7635 u89 89),Z2001,Z2001⟩,Z3077,Z4915⟩,⟨⟨(R u96 Z1235 96),(R (R Z6855 u35 35) u99 99),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2249 48),(R (R Z7783 u35 35) u99 99),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3322,Z5201⟩⟩,⟨⟨⟨Z472,Z5660,Z472,Z472⟩,⟨(R u96 Z1546 96),(R (R Z7246 u74 74) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u115 (R u113 Z2603 113) 115),Z3668⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z6100,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1857,(R (R Z7382 u75 75) u105 105),Z1857,Z1857⟩,Z2840,Z3879⟩,⟨⟨Z1137,(R (R Z6572 u35 35) u99 99),Z1137,Z1137⟩,⟨(R u48 Z2047 48),Z7663,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3131 u57 57),Z5017⟩,⟨⟨Z1326,(R Z6982 u89 89),Z1326,Z1326⟩,⟨Z2306,Z7814,Z2306,Z2306⟩,Z3412,Z5353⟩⟩⟩,⟨⟨⟨⟨Z187,Z5405,Z187,Z187⟩,⟨Z1385,(R Z7017 u105 105),Z1385,Z1385⟩,(R u112 Z2386 112),Z3500⟩,⟨⟨(R Z617 u74 74),Z5741,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1600 96),(R Z7322 u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2673,Z3763⟩,⟨⟨Z1015,(R Z6240 u75 75),Z1015,Z1015⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z7569 u35 35) u99 99),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,(R (R Z2968 u50 50) u57 57),Z4774⟩,⟨⟨Z1172,Z6712,Z1172,Z1172⟩,⟨Z2145,(R (R (R Z7704 u35 35) u89 89) u99 99),Z2145,Z2145⟩,Z3208,Z5081⟩⟩,⟨⟨⟨Z289,Z5538,Z289,Z289⟩,⟨(R u96 Z1451 96),(R (R Z7137 u35 35) u99 99),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2429 112),Z3553⟩,⟨⟨(R Z747 u13 13),Z5826,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1645 96),(R (R Z7343 u75 75) u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2750,Z3826⟩,⟨⟨Z1044,Z6409,Z1044,Z1044⟩,⟨Z1960,(R (R Z7603 u35 35) u99 99),Z1960,Z1960⟩,(R (R Z3020 u51 51) u57 57),Z4864⟩,⟨⟨Z1198,(R Z6829 u89 89),Z1198,Z1198⟩,⟨Z2208,(R (R Z7771 u35 35) u99 99),Z2208,Z2208⟩,Z3260,Z5158⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5582,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1507,(R (R Z7183 u74 74) u75 75),Z1507,Z1507⟩,(R u112 Z2474 112),Z3618⟩,⟨⟨Z883,Z5872,Z883,Z883⟩,⟨Z1749,(R (R (R Z7365 u35 35) u75 75) u99 99),Z1749,Z1749⟩,Z2797,Z3861⟩,⟨⟨Z1105,(R (R Z6507 u89 89) u105 105),Z1105,Z1105⟩,⟨Z2017,Z7648,Z2017,Z2017⟩,Z3082,Z4929⟩,⟨⟨(R u96 Z1242 96),(R Z6865 u105 105),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2259 48),(R (R Z7787 u35 35) u99 99),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3335,Z5229⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z5679,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1557 96),(R (R (R (R Z7258 u35 35) u74 74) u99 99) u105 105),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u115 (R u113 Z2616 113) 115),Z3680⟩,⟨⟨(R u3 Z944 3),(R Z6128 u89 89),(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1864,(R Z7397 u75 75),Z1864,Z1864⟩,Z2853,Z3884⟩,⟨⟨Z1141,(R (R Z6588 u35 35) u99 99),Z1141,Z1141⟩,⟨(R u112 Z2061 112),(R Z7672 u105 105),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z3153 u117 117) u121 121),Z5032⟩,⟨⟨Z1351,(R Z6987 u89 89),Z1351,Z1351⟩,Z2335,Z3432,Z5362⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5380,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1360,Z6996,Z1360,Z1360⟩,(R u48 Z2349 48),Z3439⟩,⟨⟨(R u3 Z520 3),Z5692,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨Z1572,(R (R (R Z7263 u35 35) u74 74) u99 99),Z1572,Z1572⟩,Z2647,Z3703⟩,⟨⟨(R u115 Z980 115),Z6156,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨Z1871,(R (R Z7503 u35 35) u99 99),Z1871,Z1871⟩,Z2870,Z4737⟩,⟨⟨Z1146,(R (R Z6600 u35 35) u99 99),Z1146,Z1146⟩,⟨(R u112 Z2071 112),Z7686,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3163,Z5052⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5417,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1414 32),(R Z7049 u74 74),(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2401,Z3512⟩,⟨⟨(R u77 (R u73 Z656 73) 77),Z5764,(R u77 (R u73 Z656 73) 77),(R u77 (R u73 Z656 73) 77)⟩,⟨(R u96 Z1607 96),(R Z7331 u75 75),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u49 Z2687 49),Z3771⟩,⟨⟨Z1023,(R (R (R Z6257 u35 35) u75 75) u99 99),Z1023,Z1023⟩,⟨Z1932,(R (R Z7588 u35 35) u99 99),Z1932,Z1932⟩,Z2991,Z4797⟩,⟨⟨Z1185,(R (R (R Z6755 u35 35) u74 74) u99 99),Z1185,Z1185⟩,⟨Z2176,(R (R Z7735 u35 35) u99 99),Z2176,Z2176⟩,Z3234,Z5107⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5545,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1466,(R (R Z7142 u35 35) u99 99),Z1466,Z1466⟩,(R u112 Z2435 112),Z3564⟩,⟨⟨(R u77 Z766 77),Z5848,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u96 Z1651 96),(R (R Z7348 u75 75) u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R Z2759 u50 50),Z3832⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R Z6416 u35 35) u99 99),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1969,(R Z7612 u105 105),Z1969,Z1969⟩,(R Z3048 u121 121),Z4885⟩,⟨⟨(R u32 Z1210 32),(R (R Z6848 u35 35) u99 99),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R Z2239 u75 75) u99 99) u105 105),(R (R (R Z7776 u35 35) u99 99) u105 105),(R (R (R Z2239 u75 75) u99 99) u105 105),(R (R (R Z2239 u75 75) u99 99) u105 105)⟩,(R u48 (R u32 Z3283 32) 48),Z5177⟩⟩,⟨⟨⟨Z378,Z5642,Z378,Z378⟩,⟨(R u32 Z1521 32),(R (R (R Z7206 u35 35) u74 74) u99 99),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2481 112),Z3639⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6008,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1832,(R (R Z7370 u75 75) u105 105),Z1832,Z1832⟩,(R u115 Z2818 115),Z3869⟩,⟨⟨Z1125,(R Z6524 u89 89),Z1125,Z1125⟩,⟨(R Z2025 u99 99),(R (R Z7654 u35 35) u99 99),(R Z2025 u99 99),(R Z2025 u99 99)⟩,Z3105,Z4971⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6913 u74 74),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2280 112),(R (R Z7792 u35 35) u99 99),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3380,Z5312⟩⟩⟩,⟨⟨⟨⟨Z141,Z5395,Z141,Z141⟩,⟨Z1373,(R (R (R Z7002 u35 35) u99 99) u105 105),Z1373,Z1373⟩,(R u48 Z2362 48),Z3460⟩,⟨⟨(R u3 Z532 3),Z5703,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u32 Z1576 32),(R (R (R Z7311 u35 35) u75 75) u99 99),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R (R Z2651 u50 50) u51 51),Z3716⟩,⟨⟨Z992,(R (R Z6172 u74 74) u75 75),Z992,Z992⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R (R Z7532 u35 35) u99 99) u105 105),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z2892,Z4745⟩,⟨⟨Z1152,Z6660,Z1152,Z1152⟩,⟨Z2084,(R (R (R Z7697 u35 35) u89 89) u99 99),Z2084,Z2084⟩,Z3181,Z5061⟩⟩,⟨⟨⟨Z263,Z5508,Z263,Z263⟩,⟨(R u32 Z1424 32),(R (R Z7086 u35 35) u99 99),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2406 48),Z3521⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z5775,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u32 Z1636 32),(R Z7335 u75 75),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u49 Z2694 49),Z3794⟩,⟨⟨Z1029,(R Z6272 u75 75),Z1029,Z1029⟩,⟨Z1951,Z7593,Z1951,Z1951⟩,(R (R Z2997 u114 114) u121 121),Z4822⟩,⟨⟨Z1189,(R (R (R Z6770 u35 35) u75 75) u99 99),Z1189,Z1189⟩,⟨(R (R Z2186 u74 74) u105 105),(R (R Z7739 u35 35) u99 99),(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,Z3249,Z5131⟩⟩,⟨⟨⟨Z310,Z5564,Z310,Z310⟩,⟨(R Z1489 u13 13),(R (R Z7176 u74 74) u75 75),(R Z1489 u13 13),(R Z1489 u13 13)⟩,(R u48 Z2460 48),Z3591⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5857,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1656 96),(R (R Z7355 u75 75) u105 105),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z2782 u114 114) u117 117),Z3852⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z6440,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨Z1980,Z7623,Z1980,Z1980⟩,Z3060,Z4904⟩,⟨⟨(R u32 Z1221 32),(R (R Z6852 u35 35) u99 99),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2243 48),(R (R (R Z7780 u35 35) u99 99) u105 105),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u112 (R u96 Z3309 96) 112),Z5192⟩⟩,⟨⟨⟨Z404,Z5656,Z404,Z404⟩,⟨(R u32 Z1533 32),(R (R Z7231 u74 74) u105 105),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2487 112),Z3660⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6084,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R Z1843 u35 35),(R (R Z7377 u75 75) u105 105),(R Z1843 u35 35),(R Z1843 u35 35)⟩,(R u115 Z2831 115),Z3876⟩,⟨⟨Z1131,(R (R Z6536 u35 35) u99 99),Z1131,Z1131⟩,⟨(R u48 Z2038 48),(R (R Z7658 u35 35) u99 99),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3115,Z5000⟩,⟨⟨Z1315,(R (R Z6950 u35 35) u99 99),Z1315,Z1315⟩,⟨(R u112 Z2287 112),(R (R Z7796 u35 35) u99 99),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3395,Z5338⟩⟩⟩,⟨⟨⟨⟨Z161,Z5401,Z161,Z161⟩,⟨Z1378,(R (R Z7006 u35 35) u99 99),Z1378,Z1378⟩,(R u112 Z2376 112),Z3493⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5716,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u32 Z1580 32),(R Z7318 u75 75),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u115 Z2662 115),Z3760⟩,⟨⟨Z1005,(R Z6217 u74 74),Z1005,Z1005⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7536 u35 35) u99 99),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2962,Z4764⟩,⟨⟨Z1164,Z6688,Z1164,Z1164⟩,⟨Z2136,(R (R (R Z7701 u35 35) u89 89) u99 99),Z2136,Z2136⟩,Z3191,Z5076⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5533,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1440 96),(R (R (R Z7119 u35 35) u89 89) u99 99),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2410 48),Z3528⟩,⟨⟨Z697,Z5816,Z697,Z697⟩,⟨(R u32 Z1642 32),(R Z7339 u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2734,Z3821⟩,⟨⟨Z1040,(R (R Z6365 u35 35) u99 99),Z1040,Z1040⟩,⟨Z1956,(R (R Z7600 u35 35) u99 99),Z1956,Z1956⟩,Z3006,Z4860⟩,⟨⟨Z1195,(R Z6811 u105 105),Z1195,Z1195⟩,⟨Z2193,Z7765,Z2193,Z2193⟩,Z3253,Z5137⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5574,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1501,(R (R Z7180 u74 74) u75 75),Z1501,Z1501⟩,(R u48 Z2471 48),Z3615⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5868,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z7362 u35 35) u75 75) u99 99),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2787,Z3858⟩,⟨⟨Z1101,(R (R (R Z6497 u35 35) u89 89) u99 99),Z1101,Z1101⟩,⟨(R Z2002 u35 35),(R (R Z7643 u35 35) u99 99),(R Z2002 u35 35),(R Z2002 u35 35)⟩,Z3078,Z4917⟩,⟨⟨(R u96 Z1236 96),Z6858,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2253 48),(R (R Z7784 u35 35) u99 99),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3328,Z5202⟩⟩,⟨⟨⟨Z475,Z5661,Z475,Z475⟩,⟨(R u96 Z1547 96),(R (R (R Z7248 u35 35) u74 74) u99 99),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u115 (R u113 Z2605 113) 115),Z3670⟩,⟨⟨Z936,(R Z6104 u74 74),Z936,Z936⟩,⟨Z1858,(R Z7388 u75 75),Z1858,Z1858⟩,Z2841,Z3880⟩,⟨⟨Z1138,(R (R (R Z6576 u35 35) u99 99) u105 105),Z1138,Z1138⟩,⟨(R u48 Z2048 48),Z7666,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3141,Z5019⟩,⟨⟨Z1327,(R (R (R Z6983 u35 35) u89 89) u99 99),Z1327,Z1327⟩,⟨Z2312,(R Z7819 u105 105),Z2312,Z2312⟩,Z3417,Z5356⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5406,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1407 u75 75) u89 89),(R Z7018 u105 105),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,(R u112 Z2387 112),Z3501⟩,⟨⟨(R u77 (R u73 Z645 73) 77),Z5742,(R u77 (R u73 Z645 73) 77),(R u77 (R u73 Z645 73) 77)⟩,⟨(R u96 Z1601 96),(R (R (R Z7323 u35 35) u75 75) u99 99),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2674,Z3764⟩,⟨⟨Z1016,(R Z6244 u75 75),Z1016,Z1016⟩,⟨Z1924,Z7576,Z1924,Z1924⟩,(R (R Z2970 u50 50) u57 57),Z4778⟩,⟨⟨Z1175,(R (R Z6722 u35 35) u99 99),Z1175,Z1175⟩,⟨Z2146,(R (R Z7712 u89 89) u105 105),Z2146,Z2146⟩,Z3210,Z5082⟩⟩,⟨⟨⟨Z293,Z5539,Z293,Z293⟩,⟨(R u96 Z1452 96),(R (R (R Z7138 u35 35) u99 99) u105 105),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2430 112),Z3555⟩,⟨⟨(R Z748 u13 13),Z5827,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1647 96),(R (R (R (R Z7344 u35 35) u75 75) u89 89) u99 99),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2754,Z3827⟩,⟨⟨Z1051,Z6411,Z1051,Z1051⟩,⟨Z1962,(R (R Z7604 u35 35) u99 99),Z1962,Z1962⟩,(R (R Z3021 u51 51) u57 57),Z4866⟩,⟨⟨Z1199,(R (R (R Z6830 u35 35) u89 89) u99 99),Z1199,Z1199⟩,⟨(R Z2214 u35 35),(R (R Z7772 u35 35) u99 99),(R Z2214 u35 35),(R Z2214 u35 35)⟩,Z3262,Z5165⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5585,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u77 Z1508 77),(R (R Z7184 u74 74) u75 75),(R u77 Z1508 77),(R u77 Z1508 77)⟩,(R u112 Z2475 112),Z3619⟩,⟨⟨Z894,(R Z5964 u74 74),Z894,Z894⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z7366 u35 35) u75 75) u99 99),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,Z2807,Z3862⟩,⟨⟨Z1111,(R Z6512 u89 89),Z1111,Z1111⟩,⟨Z2018,Z7649,Z2018,Z2018⟩,Z3092,Z4931⟩,⟨⟨(R u96 Z1244 96),Z6874,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2261 48),(R (R Z7788 u35 35) u99 99),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3337,Z5252⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z5681,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1558 96),(R (R (R Z7259 u35 35) u74 74) u99 99),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u115 (R Z2626 u99 99) 115),Z3684⟩,⟨⟨(R u3 Z953 3),(R (R Z6134 u35 35) u99 99),(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R Z1865 u99 99),(R (R Z7492 u35 35) u99 99),(R Z1865 u99 99),(R Z1865 u99 99)⟩,Z2864,Z3885⟩,⟨⟨Z1142,(R (R Z6592 u35 35) u99 99),Z1142,Z1142⟩,⟨(R u112 Z2064 112),Z7678,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3155 u117 117),Z5039⟩,⟨⟨(R (R Z1354 u74 74) u89 89),(R Z6988 u89 89),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R u77 Z2336 77),Z3433,Z5372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5390,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1362,Z6997,Z1362,Z1362⟩,(R u48 Z2351 48),Z3451⟩,⟨⟨(R u3 Z521 3),Z5693,(R u3 Z521 3),(R u3 Z521 3)⟩,⟨(R u32 Z1573 32),(R (R (R Z7264 u35 35) u74 74) u99 99),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2648,Z3704⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z6160,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1873,(R (R (R Z7513 u35 35) u89 89) u99 99),Z1873,Z1873⟩,Z2878,Z4741⟩,⟨⟨Z1147,(R Z6632 u105 105),Z1147,Z1147⟩,⟨(R u112 Z2073 112),(R (R (R Z7688 u35 35) u89 89) u99 99),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3176,Z5053⟩⟩,⟨⟨⟨Z247,Z5453,Z247,Z247⟩,⟨(R u32 Z1418 32),(R (R (R Z7059 u35 35) u75 75) u99 99),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2402 48),Z3514⟩,⟨⟨(R u77 (R u73 Z657 73) 77),Z5766,(R u77 (R u73 Z657 73) 77),(R u77 (R u73 Z657 73) 77)⟩,⟨(R u96 Z1608 96),(R (R Z7332 u75 75) u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u49 Z2688 49),Z3773⟩,⟨⟨Z1025,(R (R (R Z6258 u35 35) u75 75) u99 99),Z1025,Z1025⟩,⟨Z1934,(R Z7590 u105 105),Z1934,Z1934⟩,(R (R Z2993 u114 114) u121 121),Z4806⟩,⟨⟨Z1186,(R Z6756 u74 74),Z1186,Z1186⟩,⟨Z2179,(R (R Z7736 u35 35) u99 99),Z2179,Z2179⟩,Z3235,Z5108⟩⟩,⟨⟨⟨Z300,Z5547,Z300,Z300⟩,⟨Z1471,(R (R Z7143 u35 35) u99 99),Z1471,Z1471⟩,(R u112 Z2436 112),Z3577⟩,⟨⟨Z770,Z5852,Z770,Z770⟩,⟨(R u96 Z1652 96),(R (R Z7349 u75 75) u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2776,Z3842⟩,⟨⟨Z1070,(R Z6422 u105 105),Z1070,Z1070⟩,⟨Z1972,(R Z7613 u105 105),Z1972,Z1972⟩,Z3052,Z4887⟩,⟨⟨(R u32 Z1216 32),(R (R (R Z6849 u35 35) u99 99) u105 105),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2240 u75 75) u99 99),(R (R (R Z7777 u35 35) u99 99) u105 105),(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,(R u48 (R u32 Z3284 32) 48),Z5179⟩⟩,⟨⟨⟨Z379,Z5652,Z379,Z379⟩,⟨(R u32 Z1523 32),(R (R (R Z7218 u35 35) u74 74) u99 99),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2482 112),Z3641⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6012,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1834,(R Z7372 u75 75),Z1834,Z1834⟩,(R u115 Z2820 115),Z3873⟩,⟨⟨Z1126,(R Z6528 u89 89),Z1126,Z1126⟩,⟨(R Z2028 u99 99),(R (R Z7655 u35 35) u99 99),(R Z2028 u99 99),(R Z2028 u99 99)⟩,Z3108,Z4975⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6915 u74 74),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2281 112),(R (R Z7793 u35 35) u99 99),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3392,Z5328⟩⟩⟩,⟨⟨⟨⟨Z158,Z5396,Z158,Z158⟩,⟨Z1374,(R (R Z7003 u35 35) u99 99),Z1374,Z1374⟩,(R u48 Z2363 48),Z3465⟩,⟨⟨Z567,Z5704,Z567,Z567⟩,⟨(R u32 Z1577 32),(R Z7312 u75 75),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R (R Z2652 u50 50) u51 51),Z3756⟩,⟨⟨Z993,(R (R (R Z6200 u35 35) u74 74) u99 99),Z993,Z993⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z7533 u35 35) u99 99),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z2946,Z4749⟩,⟨⟨Z1160,Z6664,Z1160,Z1160⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R (R Z7698 u35 35) u89 89) u99 99) u105 105),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3182,Z5066⟩⟩,⟨⟨⟨Z267,Z5521,Z267,Z267⟩,⟨(R u32 Z1430 32),(R (R Z7098 u35 35) u99 99),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2407 48),Z3522⟩,⟨⟨Z671,Z5776,Z671,Z671⟩,⟨(R u32 Z1638 32),(R (R Z7336 u75 75) u105 105),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u49 Z2698 49),Z3810⟩,⟨⟨Z1030,(R Z6276 u75 75),Z1030,Z1030⟩,⟨Z1953,(R (R Z7597 u35 35) u99 99),Z1953,Z1953⟩,(R Z2998 u114 114),Z4824⟩,⟨⟨Z1190,(R (R Z6797 u35 35) u99 99),Z1190,Z1190⟩,⟨(R (R Z2187 u74 74) u105 105),(R (R Z7740 u35 35) u99 99),(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,Z3250,Z5132⟩⟩,⟨⟨⟨Z320,Z5568,Z320,Z320⟩,⟨(R Z1490 u13 13),(R (R (R Z7177 u74 74) u75 75) u89 89),(R Z1490 u13 13),(R Z1490 u13 13)⟩,(R u48 Z2462 48),Z3596⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5858,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1657 96),(R Z7357 u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R (R Z2783 u114 114) u117 117),Z3854⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z6444,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨Z1991,Z7628,Z1991,Z1991⟩,Z3061,Z4909⟩,⟨⟨(R u96 Z1229 96),(R (R Z6853 u35 35) u99 99),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2247 48),(R (R (R Z7781 u35 35) u99 99) u105 105),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u112 (R u96 Z3310 96) 112),Z5196⟩⟩,⟨⟨⟨Z405,Z5658,Z405,Z405⟩,⟨(R u32 Z1534 32),(R Z7235 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3661⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z6086,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1844,(R (R Z7378 u75 75) u105 105),Z1844,Z1844⟩,Z2833,Z3877⟩,⟨⟨Z1133,Z6553,Z1133,Z1133⟩,⟨(R u48 Z2039 48),(R (R Z7659 u35 35) u99 99),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3120,Z5001⟩,⟨⟨Z1316,(R (R Z6962 u35 35) u99 99),Z1316,Z1316⟩,⟨Z2295,Z7808,Z2295,Z2295⟩,Z3397,Z5339⟩⟩⟩,⟨⟨⟨⟨Z185,Z5402,Z185,Z185⟩,⟨Z1380,(R (R Z7007 u35 35) u99 99),Z1380,Z1380⟩,(R u112 Z2377 112),Z3495⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5738,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u32 Z1581 32),(R Z7320 u75 75),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u115 Z2663 115),Z3761⟩,⟨⟨Z1009,(R Z6224 u74 74),Z1009,Z1009⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R Z7537 u35 35) u99 99),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,Z2965,Z4766⟩,⟨⟨Z1167,Z6696,Z1167,Z1167⟩,⟨Z2138,(R (R (R Z7702 u35 35) u89 89) u99 99),Z2138,Z2138⟩,Z3193,Z5078⟩⟩,⟨⟨⟨Z287,Z5534,Z287,Z287⟩,⟨(R u96 Z1446 96),(R (R Z7128 u35 35) u99 99),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2411 48),Z3540⟩,⟨⟨(R Z723 u74 74),Z5824,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1643 96),(R Z7341 u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2748,Z3823⟩,⟨⟨Z1041,(R (R Z6367 u35 35) u99 99),Z1041,Z1041⟩,⟨Z1957,(R (R Z7601 u35 35) u99 99),Z1957,Z1957⟩,Z3009,Z4861⟩,⟨⟨Z1196,Z6813,Z1196,Z1196⟩,⟨Z2202,(R (R (R Z7769 u35 35) u99 99) u105 105),Z2202,Z2202⟩,Z3258,Z5155⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5575,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u77 Z1502 77),(R (R (R Z7181 u74 74) u75 75) u105 105),(R u77 Z1502 77),(R u77 Z1502 77)⟩,(R u112 Z2472 112),Z3616⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5870,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R (R Z7363 u35 35) u75 75) u99 99) u105 105),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2795,Z3859⟩,⟨⟨Z1102,(R (R (R Z6500 u35 35) u89 89) u99 99),Z1102,Z1102⟩,⟨Z2006,(R Z7645 u105 105),Z2006,Z2006⟩,Z3080,Z4921⟩,⟨⟨(R u96 Z1238 96),Z6859,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2254 48),(R (R Z7785 u35 35) u99 99),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3331,Z5206⟩⟩,⟨⟨⟨Z478,Z5662,Z478,Z478⟩,⟨(R u96 Z1549 96),(R Z7255 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u115 (R u113 Z2612 113) 115),Z3672⟩,⟨⟨Z941,Z6116,Z941,Z941⟩,⟨Z1859,(R Z7391 u75 75),Z1859,Z1859⟩,Z2844,Z3881⟩,⟨⟨Z1139,(R (R Z6580 u35 35) u99 99),Z1139,Z1139⟩,⟨(R u48 Z2050 48),(R Z7669 u105 105),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3147,Z5020⟩,⟨⟨Z1328,(R (R Z6985 u89 89) u105 105),Z1328,Z1328⟩,⟨Z2329,(R Z7829 u105 105),Z2329,Z2329⟩,Z3418,Z5357⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5407,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1408 u89 89),Z7027,(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u112 Z2388 112),Z3503⟩,⟨⟨(R u77 (R u73 Z650 73) 77),Z5748,(R u77 (R u73 Z650 73) 77),(R u77 (R u73 Z650 73) 77)⟩,⟨(R u96 Z1602 96),(R Z7324 u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R Z2680 u114 114),Z3765⟩,⟨⟨Z1017,(R (R Z6249 u75 75) u89 89),Z1017,Z1017⟩,⟨Z1927,(R Z7578 u89 89),Z1927,Z1927⟩,(R (R Z2971 u50 50) u57 57),Z4789⟩,⟨⟨Z1177,(R Z6731 u74 74),Z1177,Z1177⟩,⟨Z2155,(R Z7729 u89 89),Z2155,Z2155⟩,Z3211,Z5086⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5540,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1456 96),(R (R Z7139 u35 35) u99 99),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2431 112),Z3559⟩,⟨⟨Z749,Z5833,Z749,Z749⟩,⟨(R u96 Z1648 96),(R (R Z7345 u75 75) u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R Z2755 u50 50),Z3829⟩,⟨⟨(R Z1064 u17 17),(R (R Z6413 u35 35) u99 99),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1963,Z7607,Z1963,Z1963⟩,(R (R Z3023 u51 51) u57 57),Z4867⟩,⟨⟨Z1200,(R (R Z6832 u89 89) u105 105),Z1200,Z1200⟩,⟨(R (R Z2236 u99 99) u105 105),(R (R Z7773 u35 35) u99 99),(R (R Z2236 u99 99) u105 105),(R (R Z2236 u99 99) u105 105)⟩,Z3264,Z5168⟩⟩,⟨⟨⟨Z353,Z5586,Z353,Z353⟩,⟨(R u77 Z1512 77),(R (R Z7185 u74 74) u75 75),(R u77 Z1512 77),(R u77 Z1512 77)⟩,(R u112 Z2477 112),Z3620⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R (R Z5994 u35 35) u99 99),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z7367 u35 35) u75 75) u99 99),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,(R Z2808 u51 51),Z3863⟩,⟨⟨Z1114,(R Z6516 u89 89),Z1114,Z1114⟩,⟨Z2019,Z7651,Z2019,Z2019⟩,Z3101,Z4935⟩,⟨⟨(R u96 Z1245 96),(R (R Z6892 u35 35) u99 99),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2269 112),(R (R Z7789 u35 35) u99 99),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3339,Z5269⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z5685,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1559 96),(R (R (R Z7260 u35 35) u74 74) u99 99),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2628,Z3697⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R Z6136 u35 35) u99 99),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1866 u99 99),Z7493,(R Z1866 u99 99),(R Z1866 u99 99)⟩,Z2865,Z3886⟩,⟨⟨Z1143,(R (R Z6594 u35 35) u99 99),Z1143,Z1143⟩,⟨(R u112 Z2065 112),Z7679,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z3156 u117 117) u121 121),Z5043⟩,⟨⟨(R Z1355 u89 89),(R Z6990 u89 89),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u77 Z2337 77),Z3434,Z5374⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20421 ok20421)
