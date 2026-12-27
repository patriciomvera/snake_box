import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s35007 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 8043618171436002656284) (lf 1138821) (lf 1138821)) (node (lf 7583703085) (lf 909809593067249686) (lf 7583703085) (lf 7583703085)) (node (lf 1695823) (lf 7453367388276404027404) (lf 1695823) (lf 1695823)) (node (lf 65978684325942) (lf 97863917256730) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 13892837515) (lf 8043699245025388494892) (lf 13892837515) (lf 13892837515)) (node (lf 101717107957911) (lf 111061479538726) (lf 101717107957911) (lf 101717107957911)) (node (lf 990910679573217476) (lf 1062939679260966932) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3416479) (lf 882795693897973796) (lf 3416479) (lf 3416479))) (node (node (lf 50031738740763) (lf 8855355991966666555450) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107357) (lf 1062960569982205985) (lf 12685107357) (lf 12685107357)) (node (lf 1126021967331868874) (lf 134148338384916) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3408241) (lf 115456640434214) (lf 3408241) (lf 3408241))) (node (node (lf 12416524453) (lf 1157507577001721868) (lf 12416524453) (lf 12416524453)) (node (lf 1761487) (lf 6567716507153875517452) (lf 1761487) (lf 1761487)) (node (lf 65978214719528) (lf 882787998256103446) (lf 65978214719528) (lf 65978214719528)) (node (lf 6198808653873847435288) (lf 945853786202193970) (lf 6198808653873847435288) (lf 6198808653873847435288)))) (node (node (node (lf 13490135173) (lf 7527046288075924013086) (lf 13490135173) (lf 13490135173)) (node (lf 31889461510195) (lf 97859890585626) (lf 31889461510195) (lf 31889461510195)) (node (lf 5436448785) (lf 8707809035685718540300) (lf 5436448785) (lf 5436448785)) (node (lf 68727731871803) (lf 1098989367538040858) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1450129) (lf 8855355985369596788782) (lf 1450129) (lf 1450129)) (node (lf 8120639513) (lf 882798990016725025) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631447) (lf 801734195516096532) (lf 122609976631447) (lf 122609976631447)) (node (lf 3391773) (lf 9002956954059747770404) (lf 3391773) (lf 3391773))) (node (node (lf 52228882915351) (lf 8855419050058031251528) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819325103) (lf 1157559258746617938) (lf 12819325103) (lf 12819325103)) (node (lf 16980353229) (lf 738672804811276310) (lf 16980353229) (lf 16980353229)) (node (lf 3473789) (lf 7748434245155675324458) (lf 3473789) (lf 3473789))) (node (node (lf 1417261) (lf 882782501436162060) (lf 1417261) (lf 1417261)) (node (lf 50033081294923) (lf 945832893064888332) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554573168812) (lf 82471291781142) (lf 138554573168812) (lf 138554573168812)) (node (lf 7379409281792660979736) (lf 9002956971651933814852) (lf 7379409281792660979736) (lf 7379409281792660979736)))) (node (node (node (lf 13624500363) (lf 9372062969021915398174) (lf 13624500363) (lf 13624500363)) (node (lf 29140480991253) (lf 141304022384666) (lf 29140480991253) (lf 29140480991253)) (node (lf 6040485971) (lf 82465922400276) (lf 6040485971) (lf 6040485971)) (node (lf 114852675792889672658419804) (lf 129750291808282) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 2080579607) (lf 9371765743541136310324) (lf 2080579607) (lf 2080579607)) (node (lf 67624059232283) (lf 882803392157089842) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564368585) (lf 1098976173398310932) (lf 14564368585) (lf 14564368585)) (node (lf 3391803) (lf 93465870680102) (lf 3391803) (lf 3391803))) (node (node (lf 1319071) (lf 9298239990318203011150) (lf 1319071) (lf 1319071)) (node (lf 1564861) (lf 1126029657402867745) (lf 1564861) (lf 1564861)) (node (lf 14967038159) (lf 945838390623125526) (lf 14967038159) (lf 14967038159)) (node (lf 7895891089861657165840) (lf 9224281857446180896810) (lf 7895891089861657165840) (lf 7895891089861657165840))) (node (node (lf 103915460059301) (lf 17247289364) (lf 103915460059301) (lf 103915460059301)) (node (lf 42336231399437) (lf 738667312621846540) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722695761) (lf 90166933094426) (lf 62129722695761) (lf 62129722695761)) (node (lf 8855419023669752184856) (lf 9002956974950468698186) (lf 8855419023669752184856) (lf 8855419023669752184856)))) (node (node (node (lf 95118293082253) (lf 8855419032465845207080) (lf 95118293082253) (lf 95118293082253)) (node (lf 9002857885867424759972) (lf 90170758905892) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135158341) (lf 107756703137812) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826975227967) (lf 1098968476816818212) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 819742003801809042) (lf 7896134305132256542774) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 138001260109995) (lf 945863679390810145) (lf 138001260109995) (lf 138001260109995)) (node (lf 67626072629275) (lf 111058593857556) (lf 67626072629275) (lf 67626072629275)) (node (lf 3490127) (lf 1062957271447273510) (lf 3490127) (lf 3490127))) (node (node (lf 98967322140804) (lf 9150666042126304673878) (lf 98967322140804) (lf 98967322140804)) (node (lf 46734412161093) (lf 76968364245004) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827025) (lf 9224137731262988501014) (lf 1827025) (lf 1827025)) (node (lf 8043492064049366286352) (lf 8707746006181656166450) (lf 8043492064049366286352) (lf 8043492064049366286352))) (node (node (lf 8707709976289488486540) (lf 134148203487252) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713566560397) (lf 7748398199865981878284) (lf 112713566560397) (lf 112713566560397)) (node (lf 65978550091828) (lf 137447141064730) (lf 65978550091828) (lf 65978550091828)) (node (lf 7895963154052764991516) (lf 9003074072938827055186) (lf 7895963154052764991516) (lf 7895963154052764991516))))) (node (node (node (node (lf 1155205) (lf 9371864809538799108124) (lf 1155205) (lf 1155205)) (node (lf 11879702701) (lf 1062938032812687382) (lf 11879702701) (lf 11879702701)) (node (lf 12322920488879407095882) (lf 882782500161093644) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 66528440295513) (lf 909834881834975258) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 113260302041226) (lf 8043735273822407524396) (lf 113260302041226) (lf 113260302041226)) (node (lf 855785096552530070) (lf 115459526115366) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1098999269854716100) (lf 1125990074983677972) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3547567) (lf 882795694837497892) (lf 3547567) (lf 3547567))) (node (node (lf 49481915809819) (lf 9371873833230728282170) (lf 49481915809819) (lf 49481915809819)) (node (lf 16980091061) (lf 1157559258209747018) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 82465922433046) (lf 6241820749) (lf 6241820749)) (node (lf 3506545) (lf 7919697958) (lf 3506545) (lf 3506545))) (node (node (lf 3087368235) (lf 738667307118895116) (lf 3087368235) (lf 3087368235)) (node (lf 57730333745221) (lf 675616916899020812) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727060930637) (lf 8707773012386257649686) (lf 68727060930637) (lf 68727060930637)) (node (lf 6862891440528599253016) (lf 1098976173398802482) (lf 6862891440528599253016) (lf 6862891440528599253016)))) (node (node (node (lf 13490266257) (lf 7822203200455068467230) (lf 13490266257) (lf 13490266257)) (node (lf 102816619602099) (lf 111055640731674) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448525) (lf 9224317869750525509644) (lf 14027448525) (lf 14027448525)) (node (lf 68177976049722) (lf 1062964968028782618) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 14161207443) (lf 8855419035764380090414) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 945849385739436065) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 93465468026900) (lf 1777753) (lf 1777753)) (node (lf 3522847) (lf 1062939679395774500) (lf 3522847) (lf 3522847))) (node (node (lf 86441664369572614550798358) (lf 9372081006510169096264) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819292319) (lf 1126015363751493665) (lf 12819292319) (lf 12819292319)) (node (lf 6376087631) (lf 7453223278585886048278) (lf 6376087631) (lf 6376087631)) (node (lf 3383707) (lf 882798992432857130) (lf 3383707) (lf 3383707))) (node (node (lf 33538124898341) (lf 1062926485121409036) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410416455883) (lf 1098955282677186572) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826572574799) (lf 1062931983351250966) (lf 69826572574799) (lf 69826572574799)) (node (lf 8043492068447412797464) (lf 1098986069003403332) (lf 8043492068447412797464) (lf 8043492068447412797464)))) (node (node (node (lf 42334217707533) (lf 7379517376979811090472) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325524299813) (lf 141298250334244) (lf 64325524299813) (lf 64325524299813)) (node (lf 120410819158163) (lf 909809593067159572) (lf 120410819158163) (lf 120410819158163)) (node (lf 114852675792886373586534460) (lf 137447141654554) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3691241495) (lf 9371927873127721943092) (lf 3691241495) (lf 3691241495)) (node (lf 67624193450011) (lf 909824989921361970) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564270233) (lf 945863679390810132) (lf 14564270233) (lf 14564270233)) (node (lf 3473729) (lf 882803388063301670) (lf 3473729) (lf 3473729))) (node (node (lf 1351717) (lf 9298122900026426048596) (lf 1351717) (lf 1351717)) (node (lf 2105535) (lf 141303619682414) (lf 2105535) (lf 2105535)) (node (lf 14966972575) (lf 1098960780235423766) (lf 14966972575) (lf 14966972575)) (node (lf 9297843639466133225488) (lf 9002956957358282653738) (lf 9297843639466133225488) (lf 9297843639466133225488))) (node (node (lf 130304812884139) (lf 141299189956628) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928820162629) (lf 882782497342275596) (lf 59928820162629) (lf 59928820162629)) (node (lf 111225898279994892218925104) (lf 90167872618522) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 6346391615862070296604) (lf 111058594103370) (lf 6346391615862070296604) (lf 6346391615862070296604)))) (node (node (node (lf 6346382602072256233604) (lf 9298239969427482083368) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1098981675520925860) (lf 141298250989604) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 51132995510293) (lf 129749620047892) (lf 51132995510293) (lf 51132995510293)) (node (lf 140754603163838) (lf 7453250307880231714852) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 963870386419851410) (lf 9371900852629469298742) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1126004373065261226) (lf 1062957271447273505) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 121510733439179) (lf 115456103563284) (lf 121510733439179) (lf 121510733439179)) (node (lf 3424599) (lf 1126007667169984550) (lf 3424599) (lf 3424599))) (node (node (lf 3691323431) (lf 9298239996915272777818) (lf 3691323431) (lf 3691323431)) (node (lf 5637767237) (lf 909804095509004300) (lf 5637767237) (lf 5637767237)) (node (lf 2105565) (lf 801723204023762966) (lf 2105565) (lf 2105565)) (node (lf 7527109330774125920272) (lf 9224254840246463135794) (lf 7527109330774125920272) (lf 7527109330774125920272))) (node (node (lf 61026184060971) (lf 17247944724) (lf 61026184060971) (lf 61026184060971)) (node (lf 130306155323589) (lf 9002776796880513089548) (lf 130306155323589) (lf 130306155323589)) (node (lf 138555110105300) (lf 945849385739436058) (lf 138555110105300) (lf 138555110105300)) (node (lf 9371720694350722990108) (lf 115456640663634) (lf 9371720694350722990108) (lf 9371720694350722990108))))) (node (node (node (node (lf 13221601413) (lf 9150539909450900865052) (lf 13221601413) (lf 13221601413)) (node (lf 11879686313) (lf 141297311465494) (lf 11879686313) (lf 11879686313)) (node (lf 14966972619) (lf 7748542315054057996300) (lf 14966972619) (lf 14966972619)) (node (lf 113643749955258445145505848) (lf 107759522054170) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1187857) (lf 9372026947921477763116) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 141303082745894) (lf 1515577) (lf 1515577)) (node (lf 65426781003799) (lf 111055640772628) (lf 65426781003799) (lf 65426781003799)) (node (lf 3440913) (lf 8707773020082839044132) (lf 3440913) (lf 3440913))) (node (node (lf 85837127663781805736280076) (lf 8855419042361449857082) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228341815) (lf 1126010965704917025) (lf 4228341815) (lf 4228341815)) (node (lf 8389369885) (lf 909809593067192342) (lf 8389369885) (lf 8389369885)) (node (lf 3449251) (lf 129750291808294) (lf 3449251) (lf 3449251))) (node (node (lf 96218878664843) (lf 88520081588236) (lf 96218878664843) (lf 96218878664843)) (node (lf 14027399365) (lf 675616917838544908) (lf 14027399365) (lf 14027399365)) (node (lf 68177238007884) (lf 9224281846451064619030) (lf 68177238007884) (lf 68177238007884)) (node (lf 8043483061248158040088) (lf 8707773037675025088580) (lf 8043483061248158040088) (lf 8043483061248158040088)))) (node (node (node (lf 109962438246532) (lf 7379535385880762466334) (lf 109962438246532) (lf 109962438246532)) (node (lf 837769598330101906) (lf 141301337702426) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 16174948557) (lf 1125976880844701708) (lf 16174948557) (lf 16174948557)) (node (lf 140204578660539) (lf 1126015363751493658) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 46731190542357) (lf 9372026949020989390894) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416524441) (lf 1062942977795899425) (lf 12416524441) (lf 12416524441)) (node (lf 5973385289) (lf 93466407550996) (lf 5973385289) (lf 5973385289)) (node (lf 3391789) (lf 1125990074984284196) (lf 3391789) (lf 3391789))) (node (node (lf 14966579351) (lf 8855419052257054507084) (lf 14966579351) (lf 14966579351)) (node (lf 17114325151) (lf 17247879272) (lf 17114325151) (lf 17114325151)) (node (lf 8523604055) (lf 738672809643114518) (lf 8523604055) (lf 8523604055)) (node (lf 6198790635077291409424) (lf 882798993372381226) (lf 6198790635077291409424) (lf 6198790635077291409424))) (node (node (lf 59926403964941) (lf 76974471954444) (lf 59926403964941) (lf 59926403964941)) (node (lf 113263389532298) (lf 6272631652368769122316) (lf 113263389532298) (lf 113263389532298)) (node (lf 69276749652046) (lf 9224470997635414523926) (lf 69276749652046) (lf 69276749652046)) (node (lf 9371657641756916432920) (lf 9003074065242245660740) (lf 9371657641756916432920) (lf 9371657641756916432920)))) (node (node (node (lf 41784394776589) (lf 9371765736944066543656) (lf 41784394776589) (lf 41784394776589)) (node (lf 101716973740197) (lf 882795695575695396) (lf 101716973740197) (lf 101716973740197)) (node (lf 117661972979858) (lf 82470754238484) (lf 117661972979858) (lf 117661972979858)) (node (lf 139105067180221) (lf 765702099425345572) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 100615582834835) (lf 9297996782744185028662) (lf 100615582834835) (lf 100615582834835)) (node (lf 67623924883483) (lf 141299190399026) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626206978131) (lf 1098986069003108372) (lf 67626206978131) (lf 67626206978131)) (node (lf 3424585) (lf 1062947375842476070) (lf 3424585) (lf 3424585))) (node (node (lf 2953117733) (lf 9371927890719907987540) (lf 2953117733) (lf 2953117733)) (node (lf 1515697) (lf 141303619698804) (lf 1515697) (lf 1515697)) (node (lf 761937) (lf 7231889371298733047830) (lf 761937) (lf 761937)) (node (lf 6346391609265000529936) (lf 93466408058922) (lf 6346391609265000529936) (lf 6346391609265000529936))) (node (node (lf 130304007577741) (lf 141300800765972) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947140) (lf 1062926485121449996) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1153054011597390000) (lf 107756703236122) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 7526983236581629083676) (lf 9224471026222716846154) (lf 7526983236581629083676) (lf 7526983236581629083676)))) (node (node (node (lf 7527046286980976582788) (lf 8855220876281263800364) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 65424767508503) (lf 93469293232166) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311307530437) (lf 137447140966420) (lf 119311307530437) (lf 119311307530437)) (node (lf 1056895) (lf 9224137738959569895460) (lf 1056895) (lf 1056895))) (node (node (lf 10330573028833030774804) (lf 8855419040162426601526) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8389107771) (lf 1157559257807093828) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356819) (lf 129749620686868) (lf 138003676356819) (lf 138003676356819)) (node (lf 3539291) (lf 111058056986662) (lf 3539291) (lf 3539291))) (node (node (lf 57727112241189) (lf 9372081016405773746266) (lf 57727112241189) (lf 57727112241189)) (node (lf 116561924391109) (lf 76973196083212) (lf 116561924391109) (lf 116561924391109)) (node (lf 2105553) (lf 801723204963287062) (lf 2105553) (lf 2105553)) (node (lf 8043699229632225706000) (lf 909824988646293554) (lf 8043699229632225706000) (lf 8043699229632225706000))) (node (node (lf 11142328850567662002218) (lf 82465922490390) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 130305886822541) (lf 7453286323483111211020) (lf 130305886822541) (lf 130305886822541)) (node (lf 138554908508340) (lf 1098971775351734298) (lf 138554908508340) (lf 138554908508340)) (node (lf 9150368772665060474908) (lf 1126015363751788626) (lf 9150368772665060474908) (lf 9150368772665060474908))))) (node (node (node (node (lf 10268844165) (lf 9372026939125384740892) (lf 10268844165) (lf 10268844165)) (node (lf 16174686377) (lf 8657354778) (lf 16174686377) (lf 16174686377)) (node (lf 5436465225) (lf 9002920912068589207564) (lf 5436465225) (lf 5436465225)) (node (lf 140754200232120) (lf 945866977925742618) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 1225023082331373585) (lf 8043618181331607306286) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 3825639465) (lf 17247944742) (lf 3825639465) (lf 3825639465)) (node (lf 14564384979) (lf 7382286356) (lf 14564384979) (lf 14564384979)) (node (lf 3375385) (lf 9224281854147646013476) (lf 3375385) (lf 3375385))) (node (node (lf 120958896832669) (lf 9372026955618059157562) (lf 120958896832669) (lf 120958896832669)) (node (lf 4228309023) (lf 1157554860700041298) (lf 4228309023) (lf 4228309023)) (node (lf 14832853149) (lf 82470754271254) (lf 14832853149) (lf 14832853149)) (node (lf 3375485) (lf 1126034055449444390) (lf 3375485) (lf 3375485))) (node (node (lf 102266259734699) (lf 1157518572118163468) (lf 102266259734699) (lf 102266259734699)) (node (lf 1777865) (lf 765688905285713932) (lf 1777865) (lf 1777865)) (node (lf 139104396091597) (lf 9002956946363166375958) (lf 139104396091597) (lf 139104396091597)) (node (lf 6346391613663047041048) (lf 9224281871739832057924) (lf 6346391613663047041048) (lf 6346391613663047041048)))) (node (node (node (lf 11476770955) (lf 9371900839435329765406) (lf 11476770955) (lf 11476770955)) (node (lf 102266796662930) (lf 141303619682330) (lf 102266796662930) (lf 102266796662930)) (node (lf 1728595) (lf 1125976880844750860) (lf 1728595) (lf 1728595)) (node (lf 138555311210682) (lf 7919697946) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 46181367611413) (lf 7527091336166825705524) (lf 46181367611413) (lf 46181367611413)) (node (lf 1531963) (lf 1157559256062263338) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 945853783786012692) (lf 14564384981) (lf 14564384981)) (node (lf 3506479) (lf 909820588183601190) (lf 3506479) (lf 3506479))) (node (node (lf 270367) (lf 9298276018015710412876) (lf 270367) (lf 270367)) (node (lf 466993) (lf 141304022384744) (lf 466993) (lf 466993)) (node (lf 14967070935) (lf 765694402843951126) (lf 14967070935) (lf 14967070935)) (node (lf 6862873421732043227152) (lf 8707773023381373927466) (lf 6862873421732043227152) (lf 6862873421732043227152))) (node (node (lf 90673421238059478307602444) (lf 141297310679060) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388921925) (lf 7748371178268217606156) (lf 44535388921925) (lf 44535388921925)) (node (lf 69276682272814) (lf 801730896981164058) (lf 69276682272814) (lf 69276682272814)) (node (lf 7896107267041817853976) (lf 1126007667170394180) (lf 7896107267041817853976) (lf 7896107267041817853976)))) (node (node (node (lf 112710479093899) (lf 8855355982071061905448) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702322573477) (lf 90166933094433) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972369477) (lf 90162369609748) (lf 48933972369477) (lf 48933972369477)) (node (lf 9445872513899808129212) (lf 945846087204519972) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 118209782161559) (lf 9150485880549023481910) (lf 118209782161559) (lf 118209782161559)) (node (lf 138001394393259) (lf 141299190448178) (lf 138001394393259) (lf 138001394393259)) (node (lf 52232909905947) (lf 111057654333460) (lf 52232909905947) (lf 52232909905947)) (node (lf 3391821) (lf 1125997771565187110) (lf 3391821) (lf 3391821))) (node (node (lf 99517145063557) (lf 8855419057754612645974) (lf 99517145063557) (lf 99517145063557)) (node (lf 2105521) (lf 141304022384758) (lf 2105521) (lf 2105521)) (node (lf 663585) (lf 8707628897198181531670) (lf 663585) (lf 663585)) (node (lf 7526983229984559317008) (lf 1125993373519233066) (lf 7526983229984559317008) (lf 7526983229984559317008))) (node (node (lf 130304812884109) (lf 8657895444) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323595) (lf 1125976880844161036) (lf 130306155323595) (lf 130306155323595)) (node (lf 66528305913909) (lf 129749620146202) (lf 66528305913909) (lf 66528305913909)) (node (lf 9150296715071022415900) (lf 1098993765584797778) (lf 9150296715071022415900) (lf 9150296715071022415900)))) (node (node (node (lf 11745353873) (lf 8043618180232095678508) (lf 11745353873) (lf 11745353873)) (node (lf 65424633258007) (lf 107756703236129) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704470319301) (lf 882795691481792532) (lf 134704470319301) (lf 134704470319301)) (node (lf 2105599) (lf 801730900605157412) (lf 2105599) (lf 2105599))) (node (node (lf 972878685320454294) (lf 9372026953419035902006) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8389107757) (lf 945866983227408458) (lf 8389107757) (lf 8389107757)) (node (lf 999920078253867210) (lf 137447141605396) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3473761) (lf 115455700910118) (lf 3473761) (lf 3473761))) (node (node (lf 57728185999397) (lf 9372081032898448162936) (lf 57728185999397) (lf 57728185999397)) (node (lf 116561924366468) (lf 675616911664529420) (lf 116561924366468) (lf 116561924366468)) (node (lf 66528037642281) (lf 882787997316579350) (lf 66528037642281) (lf 66528037642281)) (node (lf 9372026932528314974224) (lf 945853785262669874) (lf 9372026932528314974224) (lf 9372026932528314974224))) (node (node (lf 1450033) (lf 765694402843910166) (lf 1450033) (lf 1450033)) (node (lf 8707800064226900869260) (lf 801717706868277260) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66528440148023) (lf 909824986230177818) (lf 66528440148023) (lf 66528440148023)) (node (lf 7527091322972686172188) (lf 137447141720174) (lf 7527091322972686172188) (lf 7527091322972686172188)))))) (node (node (node (node (node (lf 1204357) (lf 9371783744745506291740) (lf 1204357) (lf 1204357)) (node (lf 3288670225) (lf 909815645481811990) (lf 3288670225) (lf 3288670225)) (node (lf 61028331806795) (lf 7748515293456293724172) (lf 61028331806795) (lf 61028331806795)) (node (lf 69277219209270) (lf 1098976173398310938) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 13892968587) (lf 8855355984270085161004) (lf 13892968587) (lf 13892968587)) (node (lf 105015642841239) (lf 111059332055078) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098999269854716114) (lf 90167335747604) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3449251) (lf 8707745998485074772004) (lf 3449251) (lf 3449251))) (node (node (lf 31887850700827) (lf 9298077849736501100602) (lf 31887850700827) (lf 31887850700827)) (node (lf 16980091067) (lf 1157554860163170378) (lf 16980091067) (lf 16980091067)) (node (lf 6241869909) (lf 1126034055449444372) (lf 6241869909) (lf 6241869909)) (node (lf 3441009) (lf 1126015363751493670) (lf 3441009) (lf 3441009))) (node (node (lf 101166882300068) (lf 76968028749836) (lf 101166882300068) (lf 101166882300068)) (node (lf 14362984648) (lf 7231799293808627335180) (lf 14362984648) (lf 14362984648)) (node (lf 61579698176040) (lf 9224254824853300346902) (lf 61579698176040) (lf 61579698176040)) (node (lf 6346382606463792283672) (lf 9224317890641246437426) (lf 6346382606463792283672) (lf 6346382606463792283672)))) (node (node (node (lf 13490266245) (lf 9371720695450234617886) (lf 13490266245) (lf 13490266245)) (node (lf 3624304691) (lf 97865192325146) (lf 3624304691) (lf 3624304691)) (node (lf 7583965257) (lf 945832894944395276) (lf 7583965257) (lf 7583965257)) (node (lf 69827243499579) (lf 111058593857562) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1712273) (lf 9298077843139431333934) (lf 1712273) (lf 1712273)) (node (lf 12416639157) (lf 882798994110578730) (lf 12416639157) (lf 12416639157)) (node (lf 14430134423) (lf 882798990016725012) (lf 14430134423) (lf 14430134423)) (node (lf 3490077) (lf 945846089620799524) (lf 3490077) (lf 3490077))) (node (node (lf 52231030431767) (lf 9150566955237920948296) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819325087) (lf 115459526410322) (lf 12819325087) (lf 12819325087)) (node (lf 14832738461) (lf 6272631657866327261206) (lf 14832738461) (lf 14832738461)) (node (lf 3506557) (lf 9002812842170206535722) (lf 3506557) (lf 3506557))) (node (node (lf 26941055131685) (lf 1157532865769537548) (lf 26941055131685) (lf 26941055131685)) (node (lf 5235114059) (lf 76972793479180) (lf 5235114059) (lf 5235114059)) (node (lf 131957301805228) (lf 1125982378402840598) (lf 131957301805228) (lf 131957301805228)) (node (lf 7526983234382605828120) (lf 945863681806843972) (lf 7526983234382605828120) (lf 7526983234382605828120)))) (node (node (node (lf 1155085) (lf 9372080983420424912926) (lf 1155085) (lf 1155085)) (node (lf 64324987412517) (lf 90162503909409) (lf 64324987412517) (lf 64324987412517)) (node (lf 6040502355) (lf 765694402843820052) (lf 6040502355) (lf 6040502355)) (node (lf 114852675792889672658419772) (lf 1126029657402867738) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 30238650343447) (lf 9371864822732938641460) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638576115755) (lf 1157532868319674418) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885013) (lf 97864454127636) (lf 16711885013) (lf 16711885013)) (node (lf 3375425) (lf 1098971775351734310) (lf 3375425) (lf 3375425))) (node (node (lf 1319069) (lf 9372026966613175435342) (lf 1319069) (lf 1319069)) (node (lf 1564857) (lf 1157562559026380908) (lf 1564857) (lf 1564857)) (node (lf 17114587351) (lf 82470351716374) (lf 17114587351) (lf 17114587351)) (node (lf 8043465042451602014224) (lf 945849387216158762) (lf 8043465042451602014224) (lf 8043465042451602014224))) (node (node (lf 95119232770189) (lf 93461307203604) (lf 95119232770189) (lf 95119232770189)) (node (lf 59929625469003) (lf 9224110704167666089996) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722695729) (lf 1062939679260966938) (lf 62129722695729) (lf 62129722695729)) (node (lf 9372026936926361485336) (lf 945866980341727306) (lf 9372026936926361485336) (lf 9372026936926361485336)))) (node (node (node (lf 112710479126669) (lf 9150566937645734903848) (lf 112710479126669) (lf 112710479126669)) (node (lf 1098981675520925874) (lf 141298250924068) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 46734814781461) (lf 111055640674324) (lf 46734814781461) (lf 46734814781461)) (node (lf 115457138711704186634616894) (lf 90167872634916) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 963857191877664914) (lf 8043708257722201391158) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 855787295844221098) (lf 107759119400993) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 104576584825608357357961290) (lf 1126010965704917012) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3391829) (lf 107759522054182) (lf 3391829) (lf 3391829))) (node (node (lf 98967590576260) (lf 9372026971011221946454) (lf 98967590576260) (lf 98967590576260)) (node (lf 46184589230149) (lf 765688905285664780) (lf 46184589230149) (lf 46184589230149)) (node (lf 2105567) (lf 7231925400095752077334) (lf 2105567) (lf 2105567)) (node (lf 9371657637358869921808) (lf 882803390882021426) (lf 9371657637358869921808) (lf 9371657637358869921808))) (node (node (lf 8707709974640019669132) (lf 141303619682324) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629963) (lf 765688909446594572) (lf 130306960629963) (lf 130306960629963)) (node (lf 68177573347380) (lf 801734195516096538) (lf 68177573347380) (lf 68177573347380)) (node (lf 9371702679952213475356) (lf 1062964968700084306) (lf 9371702679952213475356) (lf 9371702679952213475356))))) (node (node (node (node (lf 1351813) (lf 8855364982673246896156) (lf 1351813) (lf 1351813)) (node (lf 11879702697) (lf 1157554856673509398) (lf 11879702697) (lf 11879702697)) (node (lf 1504262754990161999) (lf 9002893890470824935436) (lf 1504262754990161999) (lf 1504262754990161999)) (node (lf 66528440295481) (lf 945863679390810138) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 113261375783050) (lf 9298122878036193493036) (lf 113261375783050) (lf 113261375783050)) (node (lf 101167352135830) (lf 115457378631718) (lf 101167352135830) (lf 101167352135830)) (node (lf 1761367) (lf 93461307244564) (lf 1761367) (lf 1761367)) (node (lf 3358983) (lf 9224254832549881741348) (lf 3358983) (lf 3358983))) (node (node (lf 1286173) (lf 8043744288718243676218) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 111058593857569) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 765694402843852822) (lf 8389369941) (lf 8389369941)) (node (lf 3539313) (lf 137447141605414) (lf 3539313) (lf 3539313))) (node (node (lf 3892674603) (lf 738678858970333196) (lf 3892674603) (lf 3892674603)) (node (lf 1477229061658452036) (lf 8707538819708075819020) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 68727060930605) (lf 909809595483504662) (lf 68727060930605) (lf 68727060930605)) (node (lf 7526974227183351070744) (lf 1098976173533069362) (lf 7526974227183351070744) (lf 7526974227183351070744)))) (node (node (node (lf 13490266265) (lf 8855220868584682405918) (lf 13490266265) (lf 13490266265)) (node (lf 100617462112403) (lf 111059332055066) (lf 100617462112403) (lf 100617462112403)) (node (lf 14027448521) (lf 1062926485121990668) (lf 14027448521) (lf 14027448521)) (node (lf 69277487677498) (lf 115456103563290) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 14161436819) (lf 9371927869829187059758) (lf 14161436819) (lf 14161436819)) (node (lf 12416622761) (lf 945849388893880362) (lf 12416622761) (lf 12416622761)) (node (lf 5973401685) (lf 1062942977795899412) (lf 5973401685) (lf 5973401685)) (node (lf 3424553) (lf 1062939679932645412) (lf 3424553) (lf 3424553))) (node (node (lf 10551960982613844549658) (lf 8043708269816829296716) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 17114325175) (lf 1126015366369067090) (lf 17114325175) (lf 17114325175)) (node (lf 8523604059) (lf 7748371183765775745046) (lf 8523604059) (lf 8523604059)) (node (lf 3473791) (lf 8707746001783609655338) (lf 3473791) (lf 3473791))) (node (node (lf 24741897609229) (lf 1157554856002420748) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410282221707) (lf 76973733003276) (lf 120410282221707) (lf 120410282221707)) (node (lf 69826572574767) (lf 9224434968838395494422) (lf 69826572574767) (lf 69826572574767)) (node (lf 8855148807692109463576) (lf 107760059220036) (lf 8855148807692109463576) (lf 8855148807692109463576)))) (node (node (node (lf 42334217805837) (lf 8043600163634562908200) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987297813) (lf 765702099425329185) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410953375891) (lf 945838390622994452) (lf 120410953375891) (lf 120410953375891)) (node (lf 139105067245805) (lf 134148338384922) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5838725143) (lf 9372026952319524274228) (lf 5838725143) (lf 5838725143)) (node (lf 32439015923739) (lf 1157536166854606898) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711884953) (lf 107759119400980) (lf 16711884953) (lf 16711884953)) (node (lf 3522881) (lf 909824986230177830) (lf 3522881) (lf 3522881))) (node (node (lf 29140078370853) (lf 9371909876321398472788) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548473) (lf 17247944814) (lf 1548473) (lf 1548473)) (node (lf 17114587295) (lf 82471291240470) (lf 17114587295) (lf 17114587295)) (node (lf 5829873768000938803216) (lf 945849388155682858) (lf 5829873768000938803216) (lf 5829873768000938803216))) (node (node (lf 130303739125901) (lf 107756703195156) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388872717) (lf 909804095509151756) (lf 44535388872717) (lf 44535388872717)) (node (lf 140753663525072) (lf 1125990074983677978) (lf 140753663525072) (lf 140753663525072)) (node (lf 6420178592157042720796) (lf 1126010965705162826) (lf 6420178592157042720796) (lf 6420178592157042720796)))) (node (node (node (lf 7526974222789667537028) (lf 9372026945722454507560) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1499191) (lf 1125990077601628196) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 7382188052) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153061709118423230) (lf 7748398213060121411620) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1253401) (lf 8043744286519220420662) (lf 1253401) (lf 1253401)) (node (lf 4094124085) (lf 1157554859760517188) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139091) (lf 1098993765584617492) (lf 138003542139091) (lf 138003542139091)) (node (lf 3359067) (lf 945866977925742630) (lf 3359067) (lf 3359067))) (node (node (lf 3691372583) (lf 9372026973210245202010) (lf 3691372583) (lf 3691372583)) (node (lf 117111747322053) (lf 945832893064839180) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810593) (lf 8707664925995200561174) (lf 1810593) (lf 1810593)) (node (lf 8043618164838932889616) (lf 7748542335944778924082) (lf 8043618164838932889616) (lf 8043618164838932889616))) (node (node (lf 34637770743847) (lf 141297310711830) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912724033677) (lf 765688910386118668) (lf 114912724033677) (lf 114912724033677)) (node (lf 138555110105268) (lf 93465468026906) (lf 138555110105268) (lf 138555110105268)) (node (lf 6641611578635998052380) (lf 1126015363751723090) (lf 6641611578635998052380) (lf 6641611578635998052380))))) (node (node (node (node (lf 13221798021) (lf 9298122869240100470812) (lf 13221798021) (lf 13221798021)) (node (lf 11879686289) (lf 1157562553255018518) (lf 11879686289) (lf 11879686289)) (node (lf 1695947) (lf 909804097522712588) (lf 1695947) (lf 1695947)) (node (lf 113643749955257345633878072) (lf 1098986069003108378) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1225005489071464460) (lf 9298276000423524368428) (lf 1225005489071464460) (lf 1225005489071464460)) (node (lf 3825655861) (lf 17247879206) (lf 3825655861) (lf 3825655861)) (node (lf 65427317907479) (lf 115454224154644) (lf 65427317907479) (lf 65427317907479)) (node (lf 3457297) (lf 909817292064899108) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736230924) (lf 9150566947541339553850) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228341807) (lf 1126010966175072330) (lf 4228341807) (lf 4228341807)) (node (lf 14832853205) (lf 945838390623027222) (lf 14832853205) (lf 14832853205)) (node (lf 3473785) (lf 134148204118054) (lf 3473785) (lf 3473785))) (node (node (lf 102815948431499) (lf 76974471299084) (lf 102815948431499) (lf 102815948431499)) (node (lf 14564270277) (lf 9224047653772882788364) (lf 14564270277) (lf 14564270277)) (node (lf 68177238007852) (lf 945838392099880982) (lf 68177238007852) (lf 68177238007852)) (node (lf 9297861658262689251352) (lf 909834884250943556) (lf 9297861658262689251352) (lf 9297861658262689251352)))) (node (node (node (lf 109962438312068) (lf 7527109338470707314718) (lf 109962438312068) (lf 109962438312068)) (node (lf 102266796671155) (lf 17247830042) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027432081) (lf 1062926485256241164) (lf 14027432081) (lf 14027432081)) (node (lf 139654890217690) (lf 129749620686874) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 46732801155093) (lf 9298276001523035996206) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622825) (lf 1157554858015686698) (lf 16711622825) (lf 16711622825)) (node (lf 8120901717) (lf 1125993373518610452) (lf 8120901717) (lf 8120901717)) (node (lf 3440941) (lf 1125990074984349732) (lf 3440941) (lf 3440941))) (node (node (lf 14966841503) (lf 9298140910026889052236) (lf 14966841503) (lf 14966841503)) (node (lf 516153) (lf 134148204068897) (lf 516153) (lf 516153)) (node (lf 6376054815) (lf 9002749780780306956310) (lf 6376054815) (lf 6376054815)) (node (lf 6346364587667236257808) (lf 9224254835848416624682) (lf 6346364587667236257808) (lf 6346364587667236257808))) (node (node (lf 59926403915789) (lf 141296640376844) (lf 59926403915789) (lf 59926403915789)) (node (lf 119860459298954) (lf 6567779557548658819084) (lf 119860459298954) (lf 119860459298954)) (node (lf 69276749652014) (lf 1125982378402955286) (lf 69276749652014) (lf 69276749652014)) (node (lf 7895981166252251250712) (lf 1098986069003452484) (lf 7895981166252251250712) (lf 7895981166252251250712)))) (node (node (node (lf 41784394874893) (lf 8043618178033072422952) (lf 41784394874893) (lf 41784394874893)) (node (lf 134702591025331) (lf 1157536165915082788) (lf 134702591025331) (lf 134702591025331)) (node (lf 119860996235410) (lf 1098960780235292692) (lf 119860996235410) (lf 119860996235410)) (node (lf 139104664527037) (lf 801730896981180452) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 118207768879251) (lf 9371783759039157452854) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124558541550665754) (lf 1157554858552557618) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398278171) (lf 107760058925076) (lf 51133398278171) (lf 51133398278171)) (node (lf 3457353) (lf 97863917256742) (lf 3457353) (lf 3457353))) (node (node (lf 3489988645) (lf 9298239993616737894484) (lf 3489988645) (lf 3489988645)) (node (lf 1515681) (lf 1126034055449444385) (lf 1515681) (lf 1515681)) (node (lf 761889) (lf 7453250300183650320406) (lf 761889) (lf 761889)) (node (lf 6420178585559972954128) (lf 1098971775352291370) (lf 6420178585559972954128) (lf 6420178585559972954128))) (node (node (lf 103915460010125) (lf 115454224113684) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947084) (lf 76973196230668) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007157) (lf 111055640772634) (lf 2007157) (lf 2007157)) (node (lf 7600770212876601507868) (lf 1126010965705277514) (lf 7600770212876601507868) (lf 7600770212876601507868)))) (node (node (node (lf 10671497355) (lf 9297942734051098345516) (lf 10671497355) (lf 10671497355)) (node (lf 65425170161715) (lf 141298653020198) (lf 65425170161715) (lf 65425170161715)) (node (lf 134704738771155) (lf 90162503909396) (lf 134704738771155) (lf 134704738771155)) (node (lf 1056893) (lf 7231925407792333471780) (lf 1056893) (lf 1056893))) (node (node (lf 12416393367) (lf 9150566945342316298294) (lf 12416393367) (lf 12416393367)) (node (lf 4094074925) (lf 107760797532228) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356811) (lf 7382827028) (lf 138003676356811) (lf 138003676356811)) (node (lf 3375457) (lf 1098989367538040870) (lf 3375457) (lf 3375457))) (node (node (lf 57727649128487) (lf 9298276037806919712880) (lf 57727649128487) (lf 57727649128487)) (node (lf 954875284611965060) (lf 1098955282677137420) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1712289) (lf 9224173760060007530518) (lf 1712289) (lf 1712289)) (node (lf 9371864802941729341456) (lf 9002920932959310135346) (lf 9371864802941729341456) (lf 9371864802941729341456))) (node (node (lf 11879702699) (lf 88520752676886) (lf 11879702699) (lf 11879702699)) (node (lf 130306960629901) (lf 7748434228663000907788) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135043461982617780) (lf 93466407551002) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 9371729701549977747484) (lf 129749754937448) (lf 9371729701549977747484) (lf 9371729701549977747484))))) (node (node (node (node (lf 11342585989) (lf 9298275991627431346204) (lf 11342585989) (lf 11342585989)) (node (lf 16174686353) (lf 17247289370) (lf 16174686353) (lf 16174686353)) (node (lf 7583965263) (lf 909804098462236684) (lf 7583965263) (lf 7583965263)) (node (lf 2056315) (lf 111057654333466) (lf 2056315) (lf 2056315))) (node (node (lf 10035389090458612408332) (lf 8855274920576303972398) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 8120639541) (lf 141304022384678) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748119) (lf 134148203528212) (lf 119311441748119) (lf 119311441748119)) (node (lf 3408153) (lf 945846088681275428) (lf 3408153) (lf 3408153))) (node (node (lf 990895282853224588) (lf 9372062984415078187066) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228243487) (lf 141301337931858) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 1098960780235325462) (lf 14832804045) (lf 14832804045)) (node (lf 3391869) (lf 137447141720102) (lf 3391869) (lf 3391869))) (node (node (lf 95669055742090) (lf 1157522970164740108) (lf 95669055742090) (lf 95669055742090)) (node (lf 14027399365) (lf 801717702841548812) (lf 14027399365) (lf 14027399365)) (node (lf 139104396091565) (lf 945838393039405078) (lf 139104396091565) (lf 139104396091565)) (node (lf 6420178589958019465240) (lf 945863680867319876) (lf 6420178589958019465240) (lf 6420178589958019465240)))) (node (node (node (lf 13624254603) (lf 9371909846634584522782) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 7919116314) (lf 1482805) (lf 1482805)) (node (lf 50033618231379) (lf 9224470992137856385036) (lf 50033618231379) (lf 50033618231379)) (node (lf 139654822838458) (lf 137447141605402) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 46182978224149) (lf 8043600170231632674868) (lf 46182978224149) (lf 46182978224149)) (node (lf 33539064487979) (lf 141298653642794) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564384969) (lf 97863514603540) (lf 14564384969) (lf 14564384969)) (node (lf 3391797) (lf 945849385739436070) (lf 3391797) (lf 3391797))) (node (node (lf 270365) (lf 9372062994310682837068) (lf 270365) (lf 270365)) (node (lf 466977) (lf 141303082762348) (lf 466977) (lf 466977)) (node (lf 14967070927) (lf 801723200399786006) (lf 14967070927) (lf 14967070927)) (node (lf 7526956208386795044880) (lf 909820590599782442) (lf 7526956208386795044880) (lf 7526956208386795044880))) (node (node (lf 97318390292645) (lf 17247191060) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162635) (lf 738667311682322444) (lf 59928820162635) (lf 59928820162635)) (node (lf 1974385) (lf 882795691481792538) (lf 1974385) (lf 1974385)) (node (lf 9371864807339775852568) (lf 945866979402203210) (lf 9371864807339775852568) (lf 9371864807339775852568)))) (node (node (node (lf 112711552835723) (lf 9371864816135868874792) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025317) (lf 141298250874916) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972369429) (lf 2550349844) (lf 48933972369429) (lf 48933972369429)) (node (lf 9445872510601273245884) (lf 90166933110820) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 100615985488019) (lf 9371846809433940754486) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015911276715) (lf 1157559256599134258) (lf 105015911276715) (lf 105015911276715)) (node (lf 67626072694859) (lf 1062960569982205972) (lf 67626072694859) (lf 67626072694859)) (node (lf 3457357) (lf 909834881834975270) (lf 3457357) (lf 3457357))) (node (node (lf 99517413499013) (lf 9150566962934502342742) (lf 99517413499013) (lf 99517413499013)) (node (lf 2105505) (lf 675616911396077580) (lf 2105505) (lf 2105505)) (node (lf 106390194915959185433296928) (lf 765694407407386646) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 7600770206279531741200) (lf 7453367409167124955186) (lf 7600770206279531741200) (lf 7600770206279531741200))) (node (node (lf 6936768500368374268044) (lf 17247830036) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082829) (lf 6567806579146423091212) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727329169461) (lf 7382286362) (lf 68727329169461) (lf 68727329169461)) (node (lf 9371657643955939688476) (lf 115456640614482) (lf 9371657643955939688476) (lf 9371657643955939688476)))) (node (node (node (lf 13892837521) (lf 9297996777246626889772) (lf 13892837521) (lf 13892837521)) (node (lf 65425170161703) (lf 107760797122598) (lf 65425170161703) (lf 65425170161703)) (node (lf 134704738771141) (lf 909817289648668692) (lf 134704738771141) (lf 134704738771141)) (node (lf 2105597) (lf 801730901007810596) (lf 2105597) (lf 2105597))) (node (node (lf 32437673631771) (lf 9372062982216054931510) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107741) (lf 1157540566511796298) (lf 8389107741) (lf 8389107741)) (node (lf 1126021967399051474) (lf 1099008059235991572) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3490145) (lf 1062964968028782630) (lf 3490145) (lf 3490145))) (node (node (lf 10920940896786848227366) (lf 141303082745889) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 14430101705) (lf 6051207673089068548108) (lf 14430101705) (lf 14430101705)) (node (lf 62129453998121) (lf 8707745990788493377558) (lf 62129453998121) (lf 62129453998121)) (node (lf 9298275985030361579536) (lf 8707809056576439468082) (lf 9298275985030361579536) (lf 9298275985030361579536))) (node (node (lf 3288719377) (lf 1157518572789252118) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898132620) (lf 9002812825677532119052) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826975031351) (lf 945853783786012698) (lf 69826975031351) (lf 69826975031351)) (lf 8855256896282189807644))))) (node (node (node (node (node (lf 1204363) (lf 8043699236229295472668) (lf 1204363) (lf 1204363)) (node (lf 7583703081) (lf 945844442500841494) (lf 7583703081) (lf 7583703081)) (node (lf 61029271330891) (lf 882782499758440460) (lf 61029271330891) (lf 61029271330891)) (node (lf 2039929) (lf 97864454127642) (lf 2039929) (lf 2039929))) (node (node (lf 13892968607) (lf 9371864818334892130348) (lf 13892968607) (lf 13892968607)) (node (lf 855785096552530070) (lf 141300800765990) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1098997070630109380) (lf 1098968476816801812) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3482023) (lf 882795694300626980) (lf 3482023) (lf 3482023))) (node (node (lf 49480036745243) (lf 9371864826031473524794) (lf 49480036745243) (lf 49480036745243)) (node (lf 12685058221) (lf 141300801060938) (lf 12685058221) (lf 12685058221)) (node (lf 6241869901) (lf 137447141720084) (lf 6241869901) (lf 6241869901)) (node (lf 3457393) (lf 129749620686886) (lf 3457393) (lf 3457393))) (node (node (lf 1400875) (lf 76974471200780) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 7453160222693544607756) (lf 1646665) (lf 1646665)) (node (lf 65977744687144) (lf 7748542320551616135190) (lf 65977744687144) (lf 65977744687144)) (node (lf 6420169582758764707864) (lf 97863917699122) (lf 6420169582758764707864) (lf 6420169582758764707864)))) (node (node (node (lf 11342651537) (lf 7379481342685233922078) (lf 11342651537) (lf 11342651537)) (node (lf 3892740147) (lf 141299189956634) (lf 3892740147) (lf 3892740147)) (node (lf 5436416017) (lf 9002956940865608237068) (lf 5436416017) (lf 5436416017)) (node (lf 69277555056730) (lf 1126010965704917018) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 11879456909) (lf 7896161322331974303790) (lf 11879456909) (lf 11879456909)) (node (lf 12416639145) (lf 1157532867782803498) (lf 12416639145) (lf 12416639145)) (node (lf 14967038103) (lf 909820588183601172) (lf 14967038103) (lf 14967038103)) (node (lf 3359007) (lf 9224317882944665042980) (lf 3359007) (lf 3359007))) (node (node (lf 10551816850933027127318) (lf 9372026963314640552008) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 17114325179) (lf 115457378926674) (lf 17114325179) (lf 17114325179)) (node (lf 16980353181) (lf 6567779563046216957974) (lf 16980353181) (lf 16980353181)) (node (lf 3539325) (lf 7453367404769078444074) (lf 3539325) (lf 3539325))) (node (node (lf 26941055131661) (lf 1157536164304470028) (lf 26941055131661) (lf 26941055131661)) (node (lf 6040420427) (lf 1062926485121351692) (lf 6040420427) (lf 6040420427)) (node (lf 138554371571884) (lf 1062931982814380054) (lf 138554371571884) (lf 138554371571884)) (node (lf 7600770210677578252312) (lf 9224317900536851087428) (lf 7600770210677578252312) (lf 7600770210677578252312)))) (node (node (node (lf 24740957921293) (lf 8855211866882985787432) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987412501) (lf 90170758316068) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410953392339) (lf 801723200399654932) (lf 120410953392339) (lf 120410953392339)) (node (lf 114852675792889672658288700) (lf 134148204118042) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 47830836387863) (lf 8855419039062914973748) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638576115739) (lf 909824986230177825) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564368537) (lf 1125997771565187092) (lf 14564368537) (lf 14564368537)) (node (lf 3408193) (lf 93466407551014) (lf 3408193) (lf 3408193))) (node (node (lf 1319065) (lf 9298276019115222040654) (lf 1319065) (lf 1319065)) (node (lf 1564849) (lf 134148204118049) (lf 1564849) (lf 1564849)) (node (lf 14967038111) (lf 1062931982679588886) (lf 14967038111) (lf 14967038111)) (node (lf 8855121781696298680336) (lf 8707809052178392956970) (lf 8855121781696298680336) (lf 8855121781696298680336))) (node (node (lf 130303739125925) (lf 93469293232148) (lf 130303739125925) (lf 130303739125925)) (node (lf 51132458688525) (lf 765688905285812236) (lf 51132458688525) (lf 51132458688525)) (node (lf 111225898279995991998988336) (lf 90167335747610) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 9372080980121890029592) (lf 9224317903835385970762) (lf 9372080980121890029592) (lf 9372080980121890029592)))) (node (node (node (lf 112711552868493) (lf 9298140890235679752232) (lf 112711552868493) (lf 112711552868493)) (node (lf 1098979476296319140) (lf 1098968476816801825) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 64327135158293) (lf 115454224056340) (lf 64327135158293) (lf 64327135158293)) (node (lf 115457138711704186097745982) (lf 1125990074983694372) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 963870386017198226) (lf 9150512902146787754038) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9224227824150620029098) (lf 107760797417540) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825608357357961242) (lf 115455700910100) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3424597) (lf 1098986069003108390) (lf 3424597) (lf 3424597))) (node (node (lf 30239724216359) (lf 9372081014206750490710) (lf 30239724216359) (lf 30239724216359)) (node (lf 5100863557) (lf 801717702841499660) (lf 5100863557) (lf 5100863557)) (node (lf 1810649) (lf 7453286328980669349910) (lf 1810649) (lf 1810649)) (node (lf 9371720687753653223440) (lf 9002893911361545863218) (lf 9371720687753653223440) (lf 9371720687753653223440))) (node (node (lf 8707709976289488437388) (lf 7919116308) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793849485) (lf 8707628891700623392780) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905641074869) (lf 882798990016725018) (lf 136905641074869) (lf 136905641074869)) (node (lf 7895981168451274506268) (lf 9224435001823744327762) (lf 7895981168451274506268) (lf 7895981168451274506268))))) (node (node (node (node (lf 1613957) (lf 9371873816738053865500) (lf 1613957) (lf 1613957)) (node (lf 11879702673) (lf 141297311399958) (lf 11879702673) (lf 11879702673)) (node (lf 14027448523) (lf 882782500697964556) (lf 14027448523) (lf 14027448523)) (node (lf 113643749955258445950943320) (lf 107759119400986) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 113261375897744) (lf 9298140892434703007788) (lf 113261375897744) (lf 113261375897744)) (node (lf 104465954168982) (lf 141301337702438) (lf 104465954168982) (lf 104465954168982)) (node (lf 65426915254355) (lf 97859890626580) (lf 65426915254355) (lf 65426915254355)) (node (lf 3383707) (lf 7748542328248197529636) (lf 3383707) (lf 3383707))) (node (node (lf 15944730714125) (lf 9298122885732774887482) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091053) (lf 111059332415562) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 801723200399687702) (lf 6241820701) (lf 6241820701)) (node (lf 3408249) (lf 129749754937382) (lf 3408249) (lf 3408249))) (node (node (lf 3892690987) (lf 1157515273583230988) (lf 3892690987) (lf 3892690987)) (node (lf 1477237858288402505) (lf 675616917301673996) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 62129722466349) (lf 9002920917566147346454) (lf 62129722466349) (lf 62129722466349)) (node (lf 7600761203478323494936) (lf 7748542345840383574084) (lf 7600761203478323494936) (lf 7600761203478323494936)))) (node (node (node (lf 92369178460292) (lf 9371729702649489375262) (lf 92369178460292) (lf 92369178460292)) (node (lf 102816485367955) (lf 141300800765978) (lf 102816485367955) (lf 102816485367955)) (node (lf 16174948559) (lf 76973196771340) (lf 16174948559) (lf 16174948559)) (node (lf 140204713140443) (lf 1098993765584617498) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 115460667523219) (lf 9150666020136072118318) (lf 115460667523219) (lf 115460667523219)) (node (lf 12416622745) (lf 1157540564364312618) (lf 12416622745) (lf 12416622745)) (node (lf 5973401673) (lf 93465870680084) (lf 5973401673) (lf 5973401673)) (node (lf 3457321) (lf 1098968476817408036) (lf 3457321) (lf 3457321))) (node (node (lf 10551960982613844549654) (lf 8855365009061525962828) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 12819226783) (lf 1157562557281550418) (lf 12819226783) (lf 12819226783)) (node (lf 6376087583) (lf 738672809240461334) (lf 6376087583) (lf 6376087583)) (node (lf 5756068777307456864272) (lf 882798992835510314) (lf 5756068777307456864272) (lf 5756068777307456864272))) (node (node (lf 59926403964965) (lf 141296640311308) (lf 59926403964965) (lf 59926403964965)) (node (lf 119860593524939) (lf 1125976880844062732) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129856700463) (lf 82471291830294) (lf 62129856700463) (lf 62129856700463)) (node (lf 9150296712871999160344) (lf 1126007667170279492) (lf 9150296712871999160344) (lf 9150296712871999160344)))) (node (node (node (lf 24191134990349) (lf 8855256902879259574312) (lf 24191134990349) (lf 24191134990349)) (node (lf 93091568025198314593337380) (lf 1157518573728776228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119861130461395) (lf 82470351585300) (lf 119861130461395) (lf 119861130461395)) (node (lf 139105067245789) (lf 1126034055449444378) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5838921751) (lf 9372080995515052818484) (lf 5838921751) (lf 5838921751)) (node (lf 67623924949035) (lf 945853789087875122) (lf 67623924949035) (lf 67623924949035)) (node (lf 1794139) (lf 1062957271447273492) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 945853783786012710) (lf 3547567) (lf 3547567))) (node (node (lf 28590255439909) (lf 8855419056655101018196) (lf 28590255439909) (lf 28590255439909)) (node (lf 1548465) (lf 137447141654561) (lf 1548465) (lf 1548465)) (node (lf 778329) (lf 1125982378402299926) (lf 778329) (lf 778329)) (node (lf 7822122127965194256400) (lf 9224317886243199926314) (lf 7822122127965194256400) (lf 7822122127965194256400))) (node (node (lf 97318390243469) (lf 141300398063636) (lf 97318390243469) (lf 97318390243469)) (node (lf 59929625468997) (lf 945832893064986636) (lf 59929625468997) (lf 59929625468997)) (node (lf 140753663525040) (lf 93461307244570) (lf 140753663525040) (lf 140753663525040)) (node (lf 6641539521041959993372) (lf 1062960570653573194) (lf 6641539521041959993372) (lf 6641539521041959993372)))) (node (node (node (lf 7527046280383705464964) (lf 9372062974519473537064) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65424767508531) (lf 1157562554194542628) (lf 65424767508531) (lf 65424767508531)) (node (lf 102762974726248130400632852) (lf 134148203429908) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140754602934462) (lf 765702103988781092) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 84628054252200188107210772) (lf 8855401025763917086774) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094124077) (lf 141300398407748) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139083) (lf 115456640434196) (lf 138003542139083) (lf 138003542139083)) (node (lf 3391835) (lf 111057654333478) (lf 3391835) (lf 3391835))) (node (node (lf 29689901285415) (lf 9298276025712291807322) (lf 29689901285415) (lf 29689901285415)) (node (lf 117111478853765) (lf 76972793430028) (lf 117111478853765) (lf 117111478853765)) (node (lf 1777873) (lf 801723204426416150) (lf 1777873) (lf 1777873)) (node (lf 9297996761853464100880) (lf 909824988243640370) (lf 9297996761853464100880) (lf 9297996761853464100880))) (node (node (lf 61026049810471) (lf 738672804677034006) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629957) (lf 9224137725765430362124) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135043461982617780) (lf 1062942977795899418) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 7895990175650529263644) (lf 1098993765719113810) (lf 7895990175650529263644) (lf 7895990175650529263644))))) (node (node (node (node (lf 319511) (lf 9371909845535072895004) (lf 319511) (lf 319511)) (node (lf 16174686381) (lf 141298250317850) (lf 16174686381) (lf 16174686381)) (node (lf 1827023) (lf 8707773006888699510796) (lf 1827023) (lf 1827023)) (node (lf 140754200461528) (lf 107760058925082) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 1225023081257508876) (lf 9372080991117006307372) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 3825655833) (lf 141303619682342) (lf 3825655833) (lf 3825655833)) (node (lf 12617996333166656897046) (lf 6979633172) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3490065) (lf 9002920925262728740900) (lf 3490065) (lf 3490065))) (node (node (lf 103364831715468) (lf 9298140900131284402234) (lf 103364831715468) (lf 103364831715468)) (node (lf 8523341883) (lf 1157562556744679498) (lf 8523341883) (lf 8523341883)) (node (lf 14832853197) (lf 82470351618070) (lf 14832853197) (lf 14832853197)) (node (lf 3506553) (lf 7919747110) (lf 3506553) (lf 3506553))) (node (node (lf 102816082649227) (lf 141296639721484) (lf 102816082649227) (lf 102816082649227)) (node (lf 1646789) (lf 738667307118837772) (lf 1646789) (lf 1646789)) (node (lf 61579966644268) (lf 8707809041183276679190) (lf 61579966644268) (lf 61579966644268)) (node (lf 9371648634557661675544) (lf 9002920942854914785348) (lf 9371648634557661675544) (lf 9371648634557661675544)))) (node (node (node (lf 109962438312080) (lf 7822257243650597011486) (lf 109962438312080) (lf 109962438312080)) (node (lf 100067639189650) (lf 141303082745882) (lf 100067639189650) (lf 100067639189650)) (node (lf 16174948553) (lf 1098955282677874700) (lf 16174948553) (lf 16174948553)) (node (lf 139654890217658) (lf 7382827034) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 46732801187861) (lf 9372062977818008420398) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622809) (lf 141298653577258) (lf 16711622809) (lf 16711622809)) (node (lf 8120901705) (lf 882803388063301652) (lf 8120901705) (lf 8120901705)) (node (lf 3457325) (lf 801734195516096550) (lf 3457325) (lf 3457325))) (node (node (lf 999903581619609750) (lf 9371927886321861476428) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 516129) (lf 141303619682408) (lf 516129) (lf 516129)) (node (lf 6375989279) (lf 738672810179985430) (lf 6375989279) (lf 6375989279)) (node (lf 6420151563962208682000) (lf 7748542331546732412970) (lf 6420151563962208682000) (lf 6420151563962208682000))) (node (node (lf 90671650296583557193433100) (lf 1157562552583929868) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 119860593516682) (lf 7231862344203410636812) (lf 119860593516682) (lf 119860593516682)) (node (lf 61580100878382) (lf 90162503909402) (lf 61580100878382) (lf 61580100878382)) (node (lf 9371765728147973521432) (lf 1098986069137719364) (lf 9371765728147973521432) (lf 9371765728147973521432)))) (node (node (node (lf 95117487743115) (lf 9371783751342576058408) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915996995749) (lf 945846087204503585) (lf 103915996995749) (lf 103915996995749)) (node (lf 119861130453138) (lf 82471291109396) (lf 119861130453138) (lf 119861130453138)) (node (lf 9445872513900345131196) (lf 882795691481808932) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 100615985504407) (lf 8043681236124437119030) (lf 100615985504407) (lf 100615985504407)) (node (lf 103916399648939) (lf 97863917256737) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398212635) (lf 1126007667169984532) (lf 51133398212635) (lf 51133398212635)) (node (lf 3490121) (lf 1098976173398310950) (lf 3490121) (lf 3490121))) (node (node (lf 3490021413) (lf 9372026969911710318676) (lf 3490021413) (lf 3490021413)) (node (lf 2105529) (lf 1157562559563251828) (lf 2105529) (lf 2105529)) (node (lf 729169) (lf 7748398205363540017174) (lf 729169) (lf 729169)) (node (lf 6862900443329807499280) (lf 1098971775486558250) (lf 6862900443329807499280) (lf 6862900443329807499280))) (node (node (lf 130304812884133) (lf 141301337702420) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114897932) (lf 1098955282677284876) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727597867093) (lf 115454224154650) (lf 68727597867093) (lf 68727597867093)) (node (lf 7822131141761518780444) (lf 1062964968028962898) (lf 7822131141761518780444) (lf 7822131141761518780444)))) (node (node (node (lf 11745239179) (lf 9371765739143089799212) (lf 11745239179) (lf 11745239179)) (node (lf 30239992635415) (lf 97867339808806) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330785989) (lf 765702099425329172) (lf 121510330785989) (lf 121510330785989)) (node (lf 1056889) (lf 7453286336677250744356) (lf 1056889) (lf 1056889))) (node (node (lf 14563877015) (lf 9298140897932261146678) (lf 14563877015) (lf 14563877015)) (node (lf 8389107765) (lf 141300398473284) (lf 8389107765) (lf 8389107765)) (node (lf 138003407855819) (lf 134148204068884) (lf 138003407855819) (lf 138003407855819)) (node (lf 3408225) (lf 111058593857574) (lf 3408225) (lf 3408225))) (node (node (lf 57728185999399) (lf 9372063014101892137072) (lf 57728185999399) (lf 57728185999399)) (node (lf 112163609419908) (lf 76973732954124) (lf 112163609419908) (lf 112163609419908)) (node (lf 9445732885817342951584) (lf 7453367393773962166294) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 9298122862643030704144) (lf 909824989183164466) (lf 9298122862643030704144) (lf 9298122862643030704144))) (node (node (lf 12819226795) (lf 82472029437974) (lf 12819226795) (lf 12819226795)) (node (lf 8707854109071898132676) (lf 801717706465624076) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69827109511255) (lf 1125993373518610458) (lf 69827109511255) (lf 69827109511255)) (node (lf 8855247889082935050268) (lf 137447141654632) (lf 8855247889082935050268) (lf 8855247889082935050268))))) (node (node (node (node (lf 13490069637) (lf 9372062967922403770396) (lf 13490069637) (lf 13490069637)) (node (lf 1466419) (lf 93461307203610) (lf 1466419) (lf 1466419)) (node (lf 5436465169) (lf 9224281840953506480140) (lf 5436465169) (lf 5436465169)) (node (lf 69827377979483) (lf 1062960569982205978) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1187981) (lf 9297996778346138517550) (lf 1187981) (lf 1187981)) (node (lf 3825541145) (lf 801734195516096545) (lf 3825541145) (lf 3825541145)) (node (lf 14564384919) (lf 7919157268) (lf 14564384919) (lf 14564384919)) (node (lf 3424537) (lf 8707809048879858073636) (lf 3424537) (lf 3424537))) (node (node (lf 990895282853224588) (lf 9372080998813587701818) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8523341871) (lf 1098993765584617505) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 82471291142166) (lf 16980353237) (lf 16980353237)) (node (lf 3416479) (lf 7231925411090868355114) (lf 3416479) (lf 3416479))) (node (node (lf 102266125508746) (lf 882782497342234636) (lf 102266125508746) (lf 102266125508746)) (node (lf 14564270277) (lf 882782497342177292) (lf 14564270277) (lf 14564270277)) (node (lf 139104127393965) (lf 9224317875248083648534) (lf 139104127393965) (lf 139104127393965)) (node (lf 6641539518842936737816) (lf 8707809066472044118084) (lf 6641539518842936737816) (lf 6641539518842936737816)))) (node (node (node (lf 1400971) (lf 9371927861033094037534) (lf 1400971) (lf 1400971)) (node (lf 33538661834789) (lf 8658010138) (lf 33538661834789) (lf 33538661834789)) (node (lf 49483795300435) (lf 82465117093908) (lf 49483795300435) (lf 49483795300435)) (node (lf 2072701) (lf 129749754937370) (lf 2072701) (lf 2072701))) (node (node (lf 46182978256917) (lf 8855256909476329340980) (lf 46182978256917) (lf 46182978256917)) (node (lf 33539064487963) (lf 1157562554597195818) (lf 33539064487963) (lf 33539064487963)) (node (lf 16711885015) (lf 1062947375842476052) (lf 16711885015) (lf 16711885015)) (node (lf 3522871) (lf 93465468026918) (lf 3522871) (lf 3522871))) (node (node (lf 270361) (lf 9372081008709192351820) (lf 270361) (lf 270361)) (node (lf 401441) (lf 1157559260491448428) (lf 401441) (lf 401441)) (node (lf 17114587355) (lf 882787994900414486) (lf 17114587355) (lf 17114587355)) (node (lf 7600743184681767469072) (lf 9002920928561263624234) (lf 7600743184681767469072) (lf 7600743184681767469072))) (node (node (lf 97318390292621) (lf 141298250317844) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132458688581) (lf 738667312084975628) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129856946281) (lf 909817289648668698) (lf 62129856946281) (lf 62129856946281)) (node (lf 7896161310237346398232) (lf 8707809069770579001418) (lf 7896161310237346398232) (lf 7896161310237346398232)))) (node (node (node (lf 86321394720901) (lf 7896161319033439420456) (lf 86321394720901) (lf 86321394720901)) (node (lf 134702859460773) (lf 1062939679260966945) (lf 134702859460773) (lf 134702859460773)) (node (lf 51132995625029) (lf 93461307146260) (lf 51132995625029) (lf 51132995625029)) (node (lf 2089087) (lf 1062939679260983332) (lf 2089087) (lf 2089087))) (node (node (lf 118208171532435) (lf 8855355989767643299894) (lf 118208171532435) (lf 118208171532435)) (node (lf 138001528610995) (lf 141299190513714) (lf 138001528610995) (lf 138001528610995)) (node (lf 50033349713947) (lf 111058056986644) (lf 50033349713947) (lf 50033349713947)) (node (lf 3359055) (lf 945863679390810150) (lf 3359055) (lf 3359055))) (node (node (lf 810742502202318980) (lf 9298140915524447191126) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 9445588753034933305504) (lf 76967558938636) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827037) (lf 9002776802378071228438) (lf 1827037) (lf 1827037)) (node (lf 7822131135164449013776) (lf 7748515314347014651954) (lf 7822131135164449013776) (lf 7822131135164449013776))) (node (node (lf 8707709976289488486564) (lf 141303082745876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793849541) (lf 7231889365801174908940) (lf 121509793849541) (lf 121509793849541)) (node (lf 68177774944340) (lf 134148203528218) (lf 68177774944340) (lf 68177774944340)) (node (lf 7527028272577902870556) (lf 1126015363751673938) (lf 7527028272577902870556) (lf 7527028272577902870556)))) (node (node (node (lf 13892968593) (lf 9371783753541599313964) (lf 13892968593) (lf 13892968593)) (node (lf 65424633159703) (lf 141300398063654) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206597) (lf 945846087204503572) (lf 134705007206597) (lf 134705007206597)) (node (lf 2105593) (lf 7453367401470543560740) (lf 2105593) (lf 2105593))) (node (node (lf 50029859676187) (lf 9372080996614564446262) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107381) (lf 111057654333473) (lf 12685107381) (lf 12685107381)) (node (lf 1126021967399051466) (lf 129750291808276) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3514795) (lf 115456103563302) (lf 3514795) (lf 3514795))) (node (node (lf 10920940896786848227364) (lf 141296639574028) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1695945) (lf 675616912469835788) (lf 1695945) (lf 1695945)) (node (lf 66527500509225) (lf 882787997719232534) (lf 66527500509225) (lf 66527500509225)) (node (lf 9372080975723843518480) (lf 945853785665323058) (lf 9372080975723843518480) (lf 9372080975723843518480))) (node (node (lf 7583703087) (lf 1157522970835828758) (lf 7583703087) (lf 7583703087)) (node (lf 8707854107422429315212) (lf 801717707405148172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69277286588502) (lf 97863514603546) (lf 69277286588502) (lf 69277286588502)) (lf 9371765730346996776988))))) (node (node (node (node (node (lf 9799024772) (lf 8855355975473992138780) (lf 9799024772) (lf 9799024772)) (node (lf 7583703057) (lf 141297311350806) (lf 7583703057) (lf 7583703057)) (node (lf 1504253957957607498) (lf 8707745985290935238668) (lf 1504253957957607498) (lf 1504253957957607498)) (node (lf 66528440393833) (lf 1125997771565187098) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 95668115996810) (lf 7896161321232462676012) (lf 95668115996810) (lf 95668115996810)) (node (lf 104465954169010) (lf 115454224154657) (lf 104465954169010) (lf 104465954169010)) (node (lf 1098999269653364932) (lf 90167872618516) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3514795) (lf 9002893903664964468772) (lf 3514795) (lf 3514795))) (node (node (lf 49481915793435) (lf 8043708259921224646714) (lf 49481915793435) (lf 49481915793435)) (node (lf 12685058205) (lf 1098989367538040865) (lf 12685058205) (lf 12685058205)) (node (lf 8389369947) (lf 738672804676976662) (lf 8389369947) (lf 8389369947)) (node (lf 3482023) (lf 134148204068902) (lf 3482023) (lf 3482023))) (node (node (lf 32438747504683) (lf 141296639623180) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729796874309) (lf 7748308127873434304524) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 909809595080851478) (lf 1941613) (lf 1941613)) (node (lf 6641530511643681980440) (lf 1062947375977168946) (lf 6641530511643681980440) (lf 6641530511643681980440)))) (node (node (node (lf 13490135185) (lf 7527055295275178770462) (lf 13490135185) (lf 13490135185)) (node (lf 3892756531) (lf 141300398063642) (lf 3892756531) (lf 3892756531)) (node (lf 7583965201) (lf 945832895481266188) (lf 7583965201) (lf 7583965201)) (node (lf 69277555056698) (lf 115455700910106) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 12013723795) (lf 8855401021365870575662) (lf 12013723795) (lf 12013723795)) (node (lf 12416639129) (lf 1157536166317735978) (lf 12416639129) (lf 12416639129)) (node (lf 999917878962176150) (lf 945849385739436052) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3408159) (lf 90167336304676) (lf 3408159) (lf 3408159))) (node (node (lf 10551960966121102983190) (lf 9372062992111659581512) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 12819292335) (lf 141301337997394) (lf 12819292335) (lf 12819292335)) (node (lf 6376087639) (lf 7231862349700968775702) (lf 6376087639) (lf 6376087639)) (node (lf 3359103) (lf 7748515309948968140842) (lf 3359103) (lf 3359103))) (node (node (lf 59926672416811) (lf 141296640262156) (lf 59926672416811) (lf 59926672416811)) (node (lf 6040436811) (lf 76973196132364) (lf 6040436811) (lf 6040436811)) (node (lf 1135039063399170220) (lf 9003074039953478221846) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 7822131139562495524888) (lf 107759522349124) (lf 7822131139562495524888) (lf 7822131139562495524888)))) (node (node (node (lf 42333143965709) (lf 9371729708147047514152) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638464533) (lf 90168610832420) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211795902611) (lf 882787994900283412) (lf 118211795902611) (lf 118211795902611)) (node (lf 114852675792889672121417788) (lf 7919747098) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 47832447000599) (lf 9150566944242804670516) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638576050203) (lf 909824992068845618) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885001) (lf 909834881834975252) (lf 16711885001) (lf 16711885001)) (node (lf 3440961) (lf 1125993373518610470) (lf 3440961) (lf 3440961))) (node (node (lf 1319057) (lf 9372081009808703979598) (lf 1319057) (lf 1319057)) (node (lf 1564833) (lf 134149076582510) (lf 1564833) (lf 1564833)) (node (lf 17114587343) (lf 82470754369558) (lf 17114587343) (lf 17114587343)) (node (lf 9150269686876188377104) (lf 945849387618811946) (lf 9150269686876188377104) (lf 9150269686876188377104))) (node (node (lf 103915460059277) (lf 141298653020180) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928551710733) (lf 801717702841647116) (lf 59928551710733) (lf 59928551710733)) (node (lf 111225898279995991730552880) (lf 1098968476816801818) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 6198817663272125448220) (lf 111058057232458) (lf 6198817663272125448220) (lf 6198817663272125448220)))) (node (node (node (lf 112711552966797) (lf 9371927866530652176424) (lf 112711552966797) (lf 112711552966797)) (node (lf 1098981675319574692) (lf 1157559255659610148) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 48933972254741) (lf 6979534868) (lf 48933972254741) (lf 48933972254741)) (node (lf 140754603163870) (lf 7231889378995314442276) (lf 140754603163870) (lf 140754603163870))) (node (node (lf 963870386419859607) (lf 9371873831031705026614) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1126004373065261234) (lf 141300398358596) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 104576584825608357357895706) (lf 1062964968028782612) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3359063) (lf 107760058925094) (lf 3359063) (lf 3359063))) (node (node (lf 3154452519) (lf 9150666044325327929434) (lf 3154452519) (lf 3154452519)) (node (lf 5637734469) (lf 882782497342128140) (lf 5637734469) (lf 5637734469)) (node (lf 1810641) (lf 7748434234160559046678) (lf 1810641) (lf 1810641)) (node (lf 9371765723749927010320) (lf 882803391418892338) (lf 9371765723749927010320) (lf 9371765723749927010320))) (node (node (lf 1433647) (lf 8658010132) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 765688909849247756) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104664330421) (lf 909820588183601178) (lf 139104664330421) (lf 139104664330421)) (node (lf 8855211860285916020764) (lf 1098993765584846930) (lf 8855211860285916020764) (lf 8855211860285916020764))))) (node (node (node (node (lf 11074117765) (lf 7896161312436369653788) (lf 11074117765) (lf 11074117765)) (node (lf 16174686383) (lf 88520753332246) (lf 16174686383) (lf 16174686383)) (node (lf 1712335) (lf 9224254819355742208012) (lf 1712335) (lf 1712335)) (node (lf 113643749955258445950812216) (lf 1062957271447273498) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 113261375897738) (lf 9371927868729675431980) (lf 113261375897738) (lf 113261375897738)) (node (lf 104465887019158) (lf 17247830054) (lf 104465887019158) (lf 104465887019158)) (node (lf 65427317907539) (lf 107756703236116) (lf 65427317907539) (lf 65427317907539)) (node (lf 3408145) (lf 909817291662245924) (lf 3408145) (lf 3408145))) (node (node (lf 85837127663781805736280084) (lf 9371909862027747311674) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091037) (lf 141300801126474) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 882787994900316182) (lf 8389369933) (lf 8389369933)) (node (lf 3424633) (lf 1099008059235991590) (lf 3424633) (lf 3424633))) (node (node (lf 102816082665643) (lf 76968364351500) (lf 102816082665643) (lf 102816082665643)) (node (lf 12101532535098593321028) (lf 9002686724887965515788) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 68726792233005) (lf 909809596020375574) (lf 68726792233005) (lf 68726792233005)) (node (lf 7895909108658213191704) (lf 909834883848290372) (lf 7895909108658213191704) (lf 7895909108658213191704)))) (node (node (node (lf 109961364504708) (lf 9371765731446508404766) (lf 109961364504708) (lf 109961364504708)) (node (lf 102816619585683) (lf 115454224113690) (lf 102816619585683) (lf 102816619585683)) (node (lf 14027432137) (lf 76973733642252) (lf 14027432137) (lf 14027432137)) (node (lf 139105067032763) (lf 115456640434202) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 29139004497941) (lf 9298239972726016966702) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622837) (lf 141298653528106) (lf 16711622837) (lf 16711622837)) (node (lf 8120901719) (lf 1098971775351734292) (lf 8120901719) (lf 8120901719)) (node (lf 3522857) (lf 90167873224740) (lf 3522857) (lf 3522857))) (node (node (lf 12819095703) (lf 9298086866831360507980) (lf 12819095703) (lf 12819095703)) (node (lf 17114325167) (lf 141303082745960) (lf 17114325167) (lf 17114325167)) (node (lf 6376054863) (lf 8707601875600417259542) (lf 6376054863) (lf 6376054863)) (node (lf 5829855753602429288464) (lf 9002893906963499352106) (lf 5829855753602429288464) (lf 5829855753602429288464))) (node (node (lf 59927477723179) (lf 1157559254048997388) (lf 59927477723179) (lf 59927477723179)) (node (lf 981897982156300426) (lf 738667307253137420) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438094895) (lf 1098960780370280470) (lf 69826438094895) (lf 69826438094895)) (node (lf 9297870665461944008728) (lf 1062957271581818948) (lf 9297870665461944008728) (lf 9297870665461944008728)))) (node (node (node (lf 41783321034765) (lf 9150404808059149271080) (lf 41783321034765) (lf 41783321034765)) (node (lf 93091568025198314593222676) (lf 882795691481792545) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 981902380739747986) (lf 1062931982679457812) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 139105067180253) (lf 137447141720090) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 87421443301523) (lf 8043618185729653817398) (lf 87421443301523) (lf 87421443301523)) (node (lf 67623924949019) (lf 1157540564901183538) (lf 67623924949019) (lf 67623924949019)) (node (lf 51133398278219) (lf 107759522054164) (lf 51133398278219) (lf 51133398278219)) (node (lf 3375433) (lf 97863514603558) (lf 3375433) (lf 3375433))) (node (node (lf 28590255439909) (lf 9150566961834990714964) (lf 28590255439909) (lf 28590255439909)) (node (lf 2105533) (lf 141304022384750) (lf 2105533) (lf 2105533)) (node (lf 778273) (lf 6567806584643981230102) (lf 778273) (lf 778273)) (node (lf 9371648630159615164432) (lf 93465871188010) (lf 9371648630159615164432) (lf 9371648630159615164432))) (node (node (lf 130304007577765) (lf 111055640731668) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551661581) (lf 76972793577484) (lf 59928551661581) (lf 59928551661581)) (node (lf 140753663295664) (lf 97859890626586) (lf 140753663295664) (lf 140753663295664)) (node (lf 7379409283991684235292) (lf 111058594152522) (lf 7379409283991684235292) (lf 7379409283991684235292)))) (node (node (node (lf 7527046286980775231620) (lf 9372080988917983051816) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65424767508519) (lf 93461307244577) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400518164) (lf 7919058964) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2105473) (lf 765702104525652004) (lf 2105473) (lf 2105473))) (node (node (lf 10330573028833030774806) (lf 9371909859828724056118) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4094124061) (lf 1098986069003108385) (lf 4094124061) (lf 4094124061)) (node (lf 122610245066955) (lf 1126015363751493652) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473755) (lf 1062960569982205990) (lf 3473755) (lf 3473755))) (node (node (lf 1384489) (lf 9372063002007264231514) (lf 1384489) (lf 1384489)) (node (lf 117111747289221) (lf 1062926485121302540) (lf 117111747289221) (lf 117111747289221)) (node (lf 2105561) (lf 9002812831175090257942) (lf 2105561) (lf 2105561)) (node (lf 9371783738148436525072) (lf 8707773027779420438578) (lf 9371783738148436525072) (lf 9371783738148436525072))) (node (node (lf 61027123585067) (lf 1157515274254319638) (lf 61027123585067) (lf 61027123585067)) (node (lf 121509793800333) (lf 7231925394598193938444) (lf 121509793800333) (lf 121509793800333)) (node (lf 136355885252788) (lf 93465870680090) (lf 136355885252788) (lf 136355885252788)) (node (lf 8855220867485170778140) (lf 9224471030620763357266) (lf 8855220867485170778140) (lf 8855220867485170778140))))) (node (node (node (node (lf 17582833686) (lf 9371927859933582409756) (lf 17582833686) (lf 17582833686)) (node (lf 11879653521) (lf 2550407194) (lf 11879653521) (lf 11879653521)) (node (lf 5436465229) (lf 909804097925365772) (lf 5436465229) (lf 5436465229)) (node (lf 1153058410180837560) (lf 1126007667169984538) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10035389090458612408332) (lf 8855256906177794457646) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 8120639543) (lf 10805493798) (lf 8120639543) (lf 8120639543)) (node (lf 12618104422856315822102) (lf 129749620146196) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 3522833) (lf 909817292601770020) (lf 3522833) (lf 3522833))) (node (node (lf 120957017759884) (lf 9371927876426256826426) (lf 120957017759884) (lf 120957017759884)) (node (lf 4228309039) (lf 141301337882706) (lf 4228309039) (lf 4228309039)) (node (lf 16980353243) (lf 1062931982679490582) (lf 16980353243) (lf 16980353243)) (node (lf 3539321) (lf 134148338384934) (lf 3539321) (lf 3539321))) (node (node (lf 837765199746654346) (lf 765688905285771276) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1712329) (lf 76968364294156) (lf 1712329) (lf 1712329)) (node (lf 68177036410924) (lf 945838392502534166) (lf 68177036410924) (lf 68177036410924)) (node (lf 6198817661073102192664) (lf 909834884787814468) (lf 6198817661073102192664) (lf 6198817661073102192664)))) (node (node (node (lf 1155211) (lf 9371783745845017919518) (lf 1155211) (lf 1155211)) (node (lf 102266662445202) (lf 17247879194) (lf 102266662445202) (lf 102266662445202)) (node (lf 16174948497) (lf 76973733691404) (lf 16174948497) (lf 16174948497)) (node (lf 1144052860663316666) (lf 134148204068890) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 28589181566997) (lf 9372080992216517935150) (lf 28589181566997) (lf 28589181566997)) (node (lf 9150418326558640242840) (lf 1098971775351734305) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901657) (lf 909824986230177812) (lf 8120901657) (lf 8120901657)) (node (lf 3457327) (lf 882798990016725030) (lf 3457327) (lf 3457327))) (node (node (lf 1318945) (lf 9372026965513663807564) (lf 1318945) (lf 1318945)) (node (lf 499745) (lf 17247944808) (lf 499745) (lf 499745)) (node (lf 8523603999) (lf 9224110709665224228886) (lf 8523603999) (lf 8523603999)) (node (lf 6641512492847125954576) (lf 909820590197129258) (lf 6641512492847125954576) (lf 6641512492847125954576))) (node (node (lf 90673421238059478307651620) (lf 88520752545812) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 7453223273088327909388) (lf 1679437) (lf 1679437)) (node (lf 567515133149560878) (lf 765702099425329178) (lf 567515133149560878) (lf 567515133149560878)) (node (lf 9371783742546483036184) (lf 9224471022924181962820) (lf 9371783742546483036184) (lf 9371783742546483036184)))) (node (node (node (lf 95118293049483) (lf 9371846801737359360040) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702859460787) (lf 945846090358997028) (lf 134702859460787) (lf 134702859460787)) (node (lf 1744981) (lf 1125982378402168852) (lf 1744981) (lf 1744981)) (node (lf 9445872513900345000124) (lf 909817289648685092) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118208171548823) (lf 8855337975369133785142) (lf 118208171548823) (lf 118208171548823)) (node (lf 138001394393267) (lf 97865192816690) (lf 138001394393267) (lf 138001394393267)) (node (lf 52232909905995) (lf 945866977925742612) (lf 52232909905995) (lf 52232909905995)) (node (lf 3539273) (lf 97864454127654) (lf 3539273) (lf 3539273))) (node (node (lf 99517413531813) (lf 9372081013107238862932) (lf 99517413531813) (lf 99517413531813)) (node (lf 1450145) (lf 137447141720097) (lf 1450145) (lf 1450145)) (node (lf 729121) (lf 765694407004733462) (lf 729121) (lf 729121)) (node (lf 7379409277394614468624) (lf 9224471008630530801706) (lf 7379409277394614468624) (lf 7379409277394614468624))) (node (node (lf 130303739076749) (lf 6979592212) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 76973733101580) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727597867061) (lf 6979633178) (lf 68727597867061) (lf 68727597867061)) (node (lf 8855148809891132719132) (lf 115456103743570) (lf 8855148809891132719132) (lf 8855148809891132719132)))) (node (node (node (lf 13892722827) (lf 7527109346167288709164) (lf 13892722827) (lf 13892722827)) (node (lf 65424633258023) (lf 141299189956646) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206611) (lf 801730896981164052) (lf 134705007206611) (lf 134705007206611)) (node (lf 1056881) (lf 7748434241857140441124) (lf 1056881) (lf 1056881))) (node (node (lf 14564139161) (lf 9150666024534118629430) (lf 14564139161) (lf 14564139161)) (node (lf 4094009373) (lf 945866977925742625) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029675210) (lf 7919697940) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440993) (lf 1126010965704917030) (lf 3440993) (lf 3440993))) (node (node (lf 57727649128485) (lf 9372081028500401651824) (lf 57727649128485) (lf 57727649128485)) (node (lf 116561655931012) (lf 1125976880844013580) (lf 116561655931012) (lf 116561655931012)) (node (lf 66528037642313) (lf 7748515298953851863062) (lf 66528037642313) (lf 66528037642313)) (node (lf 9371927853336512643088) (lf 9224281861844227407922) (lf 9371927853336512643088) (lf 9371927853336512643088))) (node (node (lf 104465417232554) (lf 141297310810134) (lf 104465417232554) (lf 104465417232554)) (node (lf 8117504253868195217548) (lf 8707664920497642422284) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69827109511223) (lf 882803388063301658) (lf 69827109511223) (lf 69827109511223)) (node (lf 9371756723147742019612) (lf 1099008059370274924) (lf 9371756723147742019612) (lf 9371756723147742019612))))) (node (node (node (node (lf 11342651525) (lf 9372080982320913285148) (lf 11342651525) (lf 11342651525)) (node (lf 32439284441139) (lf 141298653020186) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448841) (lf 945832894541742092) (lf 5436448841) (lf 5436448841)) (node (lf 69827377979451) (lf 111058056986650) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14026940557) (lf 9371783754641110941742) (lf 14026940557) (lf 14026940557)) (node (lf 8120639529) (lf 1157522972178006058) (lf 8120639529) (lf 8120639529)) (node (lf 14967038163) (lf 137447141064724) (lf 14967038163) (lf 14967038163)) (node (lf 3490073) (lf 945846089083928612) (lf 3490073) (lf 3490073))) (node (node (lf 1302559) (lf 9371864833728054919240) (lf 1302559) (lf 1302559)) (node (lf 12819325111) (lf 1098993766457311314) (lf 12819325111) (lf 12819325111)) (node (lf 14832803997) (lf 1125982378402201622) (lf 14832803997) (lf 14832803997)) (node (lf 3441021) (lf 7453286339975785627690) (lf 3441021) (lf 3441021))) (node (node (lf 102266259726474) (lf 882794047046451212) (lf 102266259726474) (lf 102266259726474)) (node (lf 1663051) (lf 909804095509053452) (lf 1663051) (lf 1663051)) (node (lf 138554573168844) (lf 82470754910230) (lf 138554573168844) (lf 138554573168844)) (node (lf 6862900447727854010392) (lf 945863681269973060) (lf 6862900447727854010392) (lf 6862900447727854010392)))) (node (node (node (lf 1663115) (lf 9372026940224896368670) (lf 1663115) (lf 1663115)) (node (lf 64325524299827) (lf 17247944730) (lf 64325524299827) (lf 64325524299827)) (node (lf 5772050515) (lf 738672804676943892) (lf 5772050515) (lf 5772050515)) (node (lf 68727732084845) (lf 1099008059235991578) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1237015) (lf 9297978767246163886132) (lf 1237015) (lf 1237015)) (node (lf 33539064422427) (lf 882803388063301665) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564384921) (lf 97863917256724) (lf 14564384921) (lf 14564384921)) (node (lf 3359035) (lf 1062942977795899430) (lf 3359035) (lf 3359035))) (node (node (lf 270353) (lf 9371927887421373104206) (lf 270353) (lf 270353)) (node (lf 96718788214909369626001440) (lf 141303082827884) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070879) (lf 909809593067290646) (lf 14967070879) (lf 14967070879)) (node (lf 7822104113566684741648) (lf 909820591136653354) (lf 7822104113566684741648) (lf 7822104113566684741648))) (node (node (lf 130304007577771) (lf 10804838420) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551710789) (lf 9002749775282748817420) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856946257) (lf 945846087204503578) (lf 62129856946257) (lf 62129856946257)) (node (lf 9298122867041077215256) (lf 945866979804856394) (lf 9298122867041077215256) (lf 9298122867041077215256)))) (node (node (node (lf 112709673787525) (lf 9298122875837170237480) (lf 112709673787525) (lf 112709673787525)) (node (lf 846777897163571364) (lf 1157554857613033508) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 51132995624981) (lf 97859890528276) (lf 51132995624981) (lf 51132995624981)) (node (lf 69827243729007) (lf 90167335764004) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 118209782210711) (lf 9371864823832450269238) (lf 118209782210711) (lf 118209782210711)) (node (lf 138001528610987) (lf 1157562555134066738) (lf 138001528610987) (lf 138001528610987)) (node (lf 67626072694811) (lf 1098989367538040852) (lf 67626072694811) (lf 67626072694811)) (node (lf 3457359) (lf 107759119400998) (lf 3457359) (lf 3457359))) (node (node (lf 94569275629700) (lf 9371927891819419615318) (lf 94569275629700) (lf 94569275629700)) (node (lf 1613893) (lf 738667307118788620) (lf 1613893) (lf 1613893)) (node (lf 1827033) (lf 765694407944257558) (lf 1827033) (lf 1827033)) (node (lf 7895918111459421437968) (lf 882803390479368242) (lf 7895918111459421437968) (lf 7895918111459421437968))) (node (node (lf 8707655931444491223180) (lf 17247879188) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871749) (lf 7453250294686092181516) (lf 130305886871749) (lf 130305886871749)) (node (lf 68177774944308) (lf 7919157274) (lf 68177774944308) (lf 68177774944308)) (node (lf 7822176177757792567324) (lf 1062964968163213394) (lf 7822176177757792567324) (lf 7822176177757792567324)))) (node (node (node (lf 11745353867) (lf 7600977387255553949740) (lf 11745353867) (lf 11745353867)) (node (lf 93696104730989123407757334) (lf 111055640772641) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406084) (lf 90166933094420) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2105585) (lf 7748515306650433257508) (lf 2105585) (lf 2105585))) (node (node (lf 50031738724379) (lf 8043699252721969889338) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 111059332300874) (lf 12685107373) (lf 12685107373)) (node (lf 1126020867820241098) (lf 7919747092) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3539297) (lf 1098993765584617510) (lf 3539297) (lf 3539297))) (node (node (lf 11879653541) (lf 675616912134291468) (lf 11879653541) (lf 11879653541)) (node (lf 1761481) (lf 6272568601973985820684) (lf 1761481) (lf 1761481)) (node (lf 65978214719560) (lf 9002893895968383074326) (lf 65978214719560) (lf 65978214719560)) (node (lf 5829873772398985314328) (lf 9002956961756329164850) (lf 5829873772398985314328) (lf 5829873772398985314328))) (node (node (lf 3288702993) (lf 882787994900373526) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898083468) (lf 9224173754562449391628) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69277286588470) (lf 1062947375842476058) (lf 69277286588470) (lf 69277286588470)) (lf 7527109337371195686940))))))
set_option maxRecDepth 524288 in
private def p35007 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd3c23f90a182ae09a2590c11d0ff911fe33c867d11f619ec47e88c10bae2c842b7856908fe2bc4474846313c5427e33c867f11f219f447d857910a219ec84ec5a1213719f433d835906aa17ac0ab8182a13327a430389daa12f03fc3108a40a12b2d5455c82cd15b5424e33d867f06b20d3c0ed85a0a1232acc4d581ab14bd423e33f867b0b4128e633c834f0ad20d6c08e87fd135e278c0868a38a11b15a41ad834f0239422e54a9089869e0d240ca82e6a10f09044f150858cf619e431a508384960552840c67f0cf6167a833c6790a8e15d2830d06702251c9e2ad906108dd198e33885030c46156c33187270de541fe183907d8286046283dc14306020c7c1ae5079846e0a1283bc45109f141d62608482a0d714ec838906a933f267c4d1835ca0e70dac28d83f68ba319fc2e850718a2614541bc506f8d8a0cfa836c5bd0b6941ae21583930ae941a634486fea0cf156c350871d0de941960a1852320c7019c08d50618dea1c7437146fb8d0e1bec2ad47278e521c9a82fc3a909f1417675284dd1d31416e38e86baa0b3131c30c5057859e3c7282ac7af0bae1eb2829c98d13160d72536c211060a055c0ed4a6b94d629b41ae426182ae0c141305051860a08441ae504f937e27041ae504d8a7e13e2538ca7114e60d724e3c31f05c527164e289c706b91afe39486bea0970b840cf5049867e1c1438386c8a08f19cc33b8592928f1c7438046e78e521b9a4a0c67f0cf619e44a385ab128141162b4856306b60d2427d80a90269410e2b48563015613ea820c5710ad2001c006800907fd40fe1ac834f002600440f2503d88020e9a81dc11f021140e625180e8a06f05bc0b88a692067002c0af4acb801a0dd2556c00d000d23de33f867d0af615f447b41958cf619e40ca863294a72b2c26e8a24927305c42f6c67d0cf6054c220823b08ae17b2110c3b706d106560ca867b0cf218d415c822105c224e4556497380220f841bc49398cf619e431a822105c2133433e8973099a294c49c8b4894a70ae45298fff1571294e15c84cd088211947ff89c6939311842204221844206542668a53159e2b6c4e4902588ca110280bc41307052c2633f867b202d294e0ca8221099a2b3c33d867d12e717a43bdc457088108860ca84cd0cf619e431a82b90ef625cc590822104ee2c9a110c67b0cfa17ac11d822092e719f433d844108ae17a45294945847608923bdc4cd0ef60ae45848939888211944ef48b38bae08923bdc2b90ef62c22449c01306f11dee10e834f06920b8c15c85690ac613e4266867f0cfa19ec33c8225203a409c819897312f216ac2d488b3128a063c03e83a90b42224c3bd8939009216344d5902514bd40ce2ec8440a04f176c2205017838a1682584c9bd164d239633f867d0cf223ec47b85a911c923862d488e0958707b40c4497d8596089a422c3df0b3d0eae1d580068feb05c40a941958cf619e431a84f5108a0b84266867f032a2b2c3fa8ad3117321642cf47f5959613343fa8039074a0edc1df8ac300220de422480068feb2b2c4cd87eb878e0e920cac4f50cf619e431a884505c2065415c9033117213d433d86790c6a21141708195099a405c3f58587057225f4813835506920a1c2c385690ae20fec1a7835b02361fd451c8b09135e278c81ac3c7117f04343fc47f5848a1fd44e848bd8166278a45cc4f50cf619e431a884505c2065426690170fd6161c2b48571057225f481383fb069e0d541a4826320660a1c33f867b117222f42c488bea06709dc4f48ffd16a140c601e8006a05b004c0b04195908a0ae44be867d0cf617a42f58449032a002c816502f821a02f2816c15f0326001a0cac15702b20654815c03d033506560ca8006a05309d450850278cfa19ec2b8856906aa0d3c812800f03860fd40b18263204711e42f4497da04225f4529cb51137b09dc113497d9ffa40744de47f5874a0f1c4be47eb857219fc33d87eb160616840e28a532042407458447eb857219fc33d86790ad20d6c1aa834f074a0edc2cf8a352046409408d89ab07822bac009837908f22cf44ee8263021a09140b187f50fee063c2d587eaa04b15a41ad834f0072003c0e1811900dd408e52f9021203a2cf2810c67d0cf60d541a7901f84be17aa80ec2430449405e42282b9099a19fc33d8a37160a2b644ef9017167616840e589ad2037043408350178cfa19ec7fe8b490bd211e48098aec9ffb091411248458572133433f867b108a2ad47fe859f1676405c0d0818aa03300dc0455017831615a41ad834f036206b44d68a63001e046401b806e9ffb2c1442cc3b7074921161a7834905c60ae4266867f0cf621142cf83b7099a0ae47ff83a5154d211605588451ffe2a9c5598859074a2a941e38013200e2662457c67d0cf609642f548459ffe3ff442248718cfe19ec457887090b30d7c5538ab320262a92422cfff06aa0d640c1834f03ba19fc33d85710ad22acc5268aaf0b7a21a4422858f036621644cc83f5202b00448035013877e0e92808c037013a022a457c67f0cf616342c788ae90e705bc0b6487190e61624438500f814e001a806c1b3078e402e0868052a0130024803c037000d401651b8b0509ba2c6a801c1b1078e2202800c4a308a92ab658d8fff155927ee50681ed13f53ffe0f6818c9ffb2abc0b88a4c9ff7108c102857b0b8d) (ReplayFast.packedGroup 6 0x236c21184b50aee20bc474805b10ea08042c585c90e061a0c3688067071d016e33c867f11f219f447d849311b615dc0a7867b11fa016c84941238072001a033c35f0911016e33c867d11f6016c3da82a1027a124c46d84b50cfe23e421185c500ce01943fe8767040e098434886930d061a1434e86c90df2048c07745c58cf219f447d867b11fa17142eb88c100b61ed4150867f11f2124c46d8577096a108c0a785710ad20d641a783ff03ca0d7c0a48157071e214436b820502fa1abe34486ae8b8b19e433e88fb00b61ed415088e90cfe23e424988db0aee12d4211814f0cf623f433785710ad22cf430985890e26237c34286d3071e17141af83fe80b719e433f88f90cf623f4474814f14b62cf42c488df212a20bc2b7856906b60d54244848301f240fc054800700b628e252dd09511d220bc249814f0cf219f447d867b11fa15bc2b4835906aa0d3c2eb88c10912296c131903f0156422c11c837500b6064c0f050958cf219fc47c867d11f6124c46d8577029e19ec47e88750b162cba2e2c0430cf219fc47c867d11f6124c46d8577096a108c33782a10c261c3c34185c5027a1a443fe80610ece081c04d45c5808619e433f88f90cfa23ec24988db0aee12d433d88fd0cde15542e285890ece019446f508b8ade0d6c1aa900f01f123a633c867f11f219ec47e814f0cfa23ec24988db0aee2cbc2c488df0b1621d42e984b50ade0d6c1aa834f11d2010c032805b0ece17142f5829f054221443da815701f2097c053904091d319e433f88f90cfa23ec24988db0aee276c2b4835b069e269c08e87fd11a70434519482f8cf219f447d84930cf623f447485d5105e0ddc00888ef147120be33d867911fa19f447d88e90baa19fc47c849311b615dc0a785710ad20d541a7908b11be0ffc02188ef167a162c43a80650ece20bc14f829b11a62142845c58906c22baa477c67d0cf617a2473c03b000d171633c867f11f2109c103813f0cfa23ec33785c4905f19ec33c88fd0cfe23e42138207027e19f447d866f0baa12cc2e2c6130e1e1a0c3488096892719e433f88f90cfa23ec845857910a2053c33d88fd0cde427484f802b00521ed43b3813d096e109c41788df0a1e162484a804301361a3c34886930d2a1a0434186850d0e1b6434e86f90e120f4c077855b0b8a1014473837b11de124c59f50958cf219fc47c867b11fa16240a789ab008e42343fe482f8cf219fc47c867d11f6422c2bc885100521d9c01587b5213e42740a785710ad220bc85183fe905f19e433f88f9084e19f447d84b7027a15a41ad834f0086026c34886930d061a1434e86c90df203bc09181190ff9048e05f867b0cf223f4337856306b60d2428882fb0ab60cfc0918135105d422e0a786790cfa23ec33f88f90cf623f42b8856f0ad242842c5858910ea237c85390a5212a0fd41ff803b0086019403387670ffa04fc103851105f6098434786810d420444089908b090212bc47784472081429e33c867d213e23ea852c6790cfa23ec47484b30cf623f42ea866f0c261c4c34286ad0e1e1a0c348867f11f242842c488df0b1621d40a78359069e427413081e502922cd40be85f302ae2142130c04300ca1d9c09f8260a143053c597509f853e0a84428802b0f694276102820710a200a43b35095829e19e433f88f90cf623f41b5909391be1624597508b829e19e433e88fb0cfe23e433d88fd0cde15c42b7856906b60d3c24481190ba61ff43098555021a1c3c2c585890d0621d446f869107fe01943b39087840e0986213809a829f19e433e88fb0cfe19ec2b785690b3e053c13084b3096a23a446d836b0901418e2708afa9643081c21385c895b70bd43244261829e19fc33d859f0b4219e42b4835b069e296c13090630ff9098613085870cf219f447d867f11f219ec47e866f0a220bec32485550e360ce414f82a10d0221443da87010b9200ac21188da94b719e433e88fb0cf623f42b785690ba6175424188e88aab0bec28886130c921546386847f8e3a1c6a0a7c67f0cf6167c2d082610b0e19e433e88fb11f223f4337856906b60d3c0a78851053e081452d847f0c261c3438786810d061c6c38185c90aa2109c324876705f60194590447f88fe052433f867b0b3e168433c867d11f615bc2b484af096612d425b88ef11d2236c3da844706d6122401080072042016c11c8193212511fe52d86790cfe23e40a78851040a19f447d829f04c2161c337847f0c2615542e487030d061aac0be4a5b8cfe19ec2d081a104c219e433e88fb11fa0d541a785d30bae23041318269015608e458482b903162aba23fc6790cfe23e4102867d11f60a7c13087130d0a1ab40be414f8cfe19ec2d081a104c219f40b7847f0bd608ec0ab814e88ff19e433f867b0b420d541a7847f11a74284460414f829e296a23fc6790cfa23ec33d826111fa175c59a42618cf219f447d867f11f219ec2bc8851213a11fc33c867d11f619ec47e867f11f215e442883550b42098446085d715b6421c5848a952116065484a88d2a10f19e433e88fb0cf623f446085d7210e299a23fc47f0cf219fc47c867d11f615dc46d857910a202ac11c82350cfe19ec2d0859f0046001c0c9805b14d911fe33f867b213e168423f90a38cf219f447d867f11f215dc1ca88da88ff19e433f88f90cfa23ec2bc885106aa)) (q (ReplayFast.packedGroup 6 0xd3c34b427f8ac60d6c1a480a70269024e33f86790cfa25d40048093006e001c053827f107e036c06e805b12c617e451f8a9915ba06548448b590ecf0b3c48c427f8cf219fc049827f0f8602fc33e8975054212dc09e87670d021a6c07747678cf619e433f8977069e024c0048037000e15a41ad811910320bec288827f0f861d9c2e980a9027a010c33785630d421c6c088864501fa186c46fc4fb12d51d9e33d86790cfe25dc33e89750ade15a41ad8355069e029c05482630906046446589550ece175c4f14093801219e433f827f0f86158c1ad8355069e0d240498037000e23a447c80c711be098a063c67f0cfa19ec33c856f0ac60d541a488af050a17a402d80c712c6111c25348f98cfe19f433d8679119617ac33d86790cfe25dc33e89750bae15a41ad834f11f523a633c867f04fe1f0c04980370012001c33d89770cfa25d42b4835b069e23a446585d711f223ee4f180af0232206247cc27f012619e433f87c3006e002400387b511d319fc33c856306b60d541a7834904be237e115805b026a030c41f48db86aa0d3c1344697891209a44aa86971195024e46d86790cfa19fc4ba827f0f860a8425b813d00860d641aa8009013a03bc3bc802d0d3a1a0c0c186910386024c0ff889091b727dc33f8679116627ec45848b386b20d240fb47178156098a35ec13d01e2026c34e87110d2109fe4619009019f02fc33f86790cf625dc33e89750cde033c41d80d301a2029c41f881912c6016c25785f9052e0c6451f8add01f622cc48c860f21121c5c13f86890d79230e1ad83550ade03e2460c5710ad200fc1fb48bd807e001a442c67f0cf60edc2cf411385f6044a411c5d715b5202633f8679101215dc41148098cfe19e440489248d2721d437946858d0a1a4a43ac7290d49216e07885c50225215e16782268ee709e402d46b18cfe19ec33c86b10ee625da428c04103c120b65698b3f06aa0d2441648238afa21aa404c57910ad1dce2c688948d6319fc33c86b08e0b2b748148a988d6316242c788908d2f175c45e420186aa0d3c12f41dd8d121a5a0dcc1b921020d641a7820103ca00240dc9081040207741a7835903ca15a41ad81190c8702740354295813a00ba100d0810cf219f449d867b127a19fc49b88850b162cbc2bb8579123e216c01480230ee601c4404908d0cfe19e449b8773084e420433d893d110a162c4bd82f9040206e4337804300da1c1404d803900761a3c14a86810e36190a0dcc823001e06e40af86b1115e208c0e1867d0cf224ec33f89370372216c2bc867b069e0d2442882e30c6921465688aaf0cf20d3c1a48b3905ca0b3448246b19046070c0d0867d0cf224ec33f89370372216c2bc90810cf624f43588aaf165e18fc59c867b0cf220be31a87bb8572062a358c67d0cf224ec33f89370372216c2bc8b348373208c02181490cf219f449d867b127a19fc49b866f0f76247c2118577037222140ab88c30bae1ed459a41b98402162c17c81b90b92251c35847bb9046010c0a486790cf624f433f893700521dcc09f8207084e026c34786810d621eec4618157110a162c17c81b88f7719e401587bb00521dcc33e893b0cf624f42eb882e908302ac003483b86b615a41a78118905f19e42b4835b069e20bc0578119101120e6144805a905f19f433c893b053619ec49e82f50cfe24dc2138207027e208c0218149049e1aec340868f012d208e0a4867d0cf224ec33d893d0cfe24dc2b4835b069e208c2bb8579123e216c0148773107204fc417815711860bd408e8809053600ac3dd84b7015e03c4127905b0d3520be33c867d127619fc49b88230aee247c2bc885b00521dcc840867b127a15a41ad834f110a162c4d58045105d20e633c867d127619fc49b88230aee247c2bc885b00521dcc840867b127a15a41ad834f0bae230c0ab8159110a01c4417c11d101120b6548828704ee016a411c34f21020d6433c867f126e19ec49e8b2f0b1622140f0867d1276208c59a85d70c7e2ce433d86790c6a0ae4170822515a1208e33c867b127a19f44578ad10bd617a411d845710462c5c23c836915cd208e33d8679044a110415c86210c6a2ce23b1c4af0c251c1633e8679127619ec49e8355069e174c2eb826911851716350871d0d35124e3428704852b186c33c867b127a15a42b1834f06920ba427e89050c4224d202ac359069e01540ad800903c901561ac834f000e07740ab803100aa00f40f041dd86b20d3c0f2803903b901c608581a10b16011403889aa84c3016c06185c5052a19fc33e867b0cf219bc2b4835b069e124c2e98261108620fc42085770aaa184c3ed870f023a1a0c38185c90402081c41180610ec51ff633f867b0b422cfc13e8a908fef184c1c787130da71c1c36947b58cfa19ec2f54493817e016c06185c5018e124c130867f0cfa19ec33c8843107e210441c85770baa2cd2130c0bf04c11d9e05980b10fed1b5e38186830da20e322e2c67f0cf2108c2128419107e1de403d8942892715bc2b484890b8a124a364c009000d17162b785690912120c33f867904c220ec41f844703fa081c416876300ea2ab2249c35f04c219fc33e86790cde20fc4208577071e172436887110e0509862b1835b069204d20a7c35906aa060c033c00b000d016e33f867d0cf619e4337856f0ad223f447c88fb0926) (ReplayFast.packedGroup 6 0x33c2c388230c92232c2e98268819f064409280930cfe19e42b8856906b20d541a7834903ca0fec44881fb0406414c0d689990082410433d86790cfe25dc04a86810d42024c4c0812506aa0d3c06780a70f86097c47d88ca840707ec33c867f01260d3c1ac812503ca22442b4857103220fec0d881b3149a27bc0209041033a029c8448a4883f719e433f8125012a1a0438d867b12ee0bec288867d12ea19bc41186491196174c46d4191824a024c33f867906b20d3c0dc908103ca22443588127809626aa092c67b0cfe049c2cf867f0cf219ec4bb867d12ea0bec04a86810e36144433781270b0e19242ea89550ba604942b7856906d61222093c1250016025434086e30cf619e433f89770a22024c33e89750ae215a41ac834f024e0ffc1fd835f06d625542ea84b308de02c43e181fb00564104428815e824f049400580950d0215bc2b481b9024e064410181ff090202a44dc810d13d5080e0c880950d02049409381b90016024c2b7856906b20d541a783491302267c4d583bf0d6212044d281e10152064e0208006832302543408125024e06e400580930cfe19e433d89770cfa25d42b7856906b20d541a781910ba6175c465848304c602ac0ff89ab0c7e1ac400389b503c2064c31a41ff812619fc33c8359069e012c448903103c1064609280950d02049c0dc871b0d4219ec33c867f12ee0bec28880930cfa25d433785690ac60d641a786450c92186c35881e103fe0f1c0c8803d11f2274423c84fb076507fe30d867b0cf219fc4bb82fb0a2204ec049834f069204444d788af05ce1d9c4cd41918cf619e433f897703720bec04a86810e361444337864908ae002c08683c7007a001c51683b10766100426684490b62110458d41278372002c38d867b0cf219fc4bb82fb0a22024c33e89750cde0d641a789550baa12cc32486b103c206441bc812683231b8c35085110276044c1e7846e824f024c33f867906b20d541a7834901621f0c0fd8027000e1de40208047134a0efc4cf412580160254340871b0dc619ec33c867f12ee0bec28880930cfa25d433785710ad2249425a812512aa1754324858706ee0ffc0dc83610d622bc423785f302ae0642092c00b02920254340871b0d7619ec33c867f12ee0bec288867d12ea19bc0928191024e232c2eb829b015e191412687c303f6001c10e861b0cf619e433f89770ad2158c1a7834905ce246431082cf059a25ac50f804109f907ee1ad83550ade033c07c4191812619fc33c867d12ea202446989a6824f002c04a86810e3619ec33c867f12ee0bec28880930cde15c42b4834f0692055c0c885d3115e1914324861b0b0e1ac40dc812707fe11e40fd82e7033907ee30d867b0cf219fc4bb85690ac60d3c1a482e51232188446f41918ade15a41aa834f0912098c24183750156053c093c67b0cfe024c2b88569007e16841fd41258cf219fc33e8975213219e433f867b12ee0254340867d12ea0bec35d8149024a232c09381571012276a093c67b0cf219fc4bb82fb012a1a0438d85110cde19242c3813b0d42044c00580930ae215a41ac8355069e0d2444886b1036206e41fd803f000e27044dc89c5014e42240ce40ed8cfe19e4048804501da2242092c5d70536093a076c00b02ae00c204ac6790cfe04ec33e89750d3602543e184b7054203ba04ac56f06b60d5407c870d012619e433e867f12ea19bc0768963095e02543bc8947004a21ac14f89a713b618440868126812b19e433e867f12ea03b44b186a702760254199829700b6035441f85330259025633c867f012a232c07689630d8a04ec33d86790cfe25dc17d866f0e1a19f44ba84af024a0cfc37a8355069e06440fd800b120a09a42e9861283f70d5404886790cfa19fc4ba84af0cde0d3c01881fb000e422c48f82630ba6183a0fdc6790cfa19fc4ba84af0cf625dc288813b012619bc0fd883f0a66156c21081b9072a23020fdc67f0cf2035402d831700fe22c20c8c6790cfe1a3c09d802b124a109404c4125812619fc33c8355069e080c0ff81fb10d62244458815714da064412f801f211503b633c867f0d8a19ec4bb82fb027619f44ba866f01ae034c06c883f00b60a5c18c833f0cf219fc04a88cb0d4e04ec049867d12ea03b43bc894713b6269c086812481db024c33f8679040607fc0fd886b112222c400f8a6d0322001a04ac6a70d3619e433f813b0cfa25d407687c3012a153425789631186035c06c883f00b60c6409640958cf219fc33e89750d3603b43e1829b0cf625dc2eb870d0d1e04ec337856f06b60d543078613126a02d407c8955120a247c003893b128e1de44bd8095013525ee049867f0cf2108421281b9124a0dac46040958cfe19e4101886b005624942128094928f0094013880892770d6c1aa86790cfe19f44ba869b01da1f0c2b7893501f20a6c33d89770bae19bc386860f0d4e04ec086812712c6035c06c883f00b60c6409241278d4e19e433f813b0cfa25d42fc805b01aa20fc2998126923f19e433e867f123e25d249ac6790cfa19fc4ba867b12ee175c11d87b513c5247e06980d112c617e402d49058042007c40440ed853604ec25b80af01d923ee09e8511015e044a47cd09913c5216e09e885a91d319f433d90228d8f0cfc07786c70d3b1c4434e46978cf619e433f89770cfa25d42b7856906aa))) (q (q (ReplayFast.packedGroup 6 0xd3c1ac81db0cf619e44c38a1f148228540d58895111e188443e40c38cf204ac48b8569069e0d6c08d819101da15bc2b1835506920b945208121145a136c518829b01f204d44f587b7106e030c41c42e58cf219ec48e82fb0a22245c2e980930cde158c1ad834901fa20dc09a829b05ca2cb432284dd09b21c6458a868d08261b74484841b080d0b9627084df02422bea14dc0a9200104ae18c812b059e0b4454f41918cf619e440f88171006188418c812b957a0b2c56f40ed8ba619e42b4835b06b20d3c1a4811b007e00f414d81e103b622bc1718421096604ac07680cf00fe064440b88030fb6040418c4191869e0d641a481db115e0b8c21084b30cf2107448b883705ca03f44748a33032207fa076c34f06920b8c2b4835b0236024c33c80ed0a6624242d689ad0a5a28da299c569069e0d6c08d834905c603b433c8093063203fc49f85ad135a14b608689de81db19e4049867b103e203440b88030b5a03b2095c34f007a0d24171803f084212cc33d86790102020c067812b103e1f6c40b88030c42040452044b38cf619e431b44218cf619e42b485630c6a13f2095c34f06920b8c2c3867b0cf204ac31b841c825704ec33d86790cde247448b88370a220bec324852d063603f4392812b0d121aa220ec67901f60c6650f8a41059a2892172c679122e20dc07e8a2d1462136c520429b807e00f42b4834f06b6046c33c8571211e0fec0dc80470d620a2403b80750fe6024c33c8b3b0b5a2032023c67f0cf606e42d386b1008d0a2651a89ab021a2772130c579053e41242e4424f903a15e43f1424d872a00c20ffc0930cfa19e448d857910a903ee07f80fb107906462b8856907ee02bc0ab87b4815f0d641a780ae819f19e406787f281e30b440c540ed8c422d3a067c67b0cf222dc4559097113d012607f8a40808f19e41ac834f13560784023874f00961d92023c04700921fa204aca8f166e09dc56840938cfe19e42b4835b069e024c04a811d1031031e1ca802e818b169c35889aa815f42040f24095818a025405f86790cfe024c33e89750ae215a41aa8349019e255414d87c3096e02bc0dc907307f624942c3828d04c102be057813b0cf619e433f89770a220bec067895503220934088829b0f86025405f809306b20d3c0258891110a07840f2803d0016031c00340af827619ec33c867f12ee144417d80cf12aa0644126811105361f0c33e8975096e0a8407880af119615bc2b48355069e120c2448263001a02ac07681ff037103b633d86790cfe25dc28882fb019e25540c8829b0f8619f44ba84b7054203c42b78569090602bc4658355069e098c0558489001a09a409d824d0222031404a80930ae20dac1fd892501da161c1308779045224640038033007a01d40ab8a1f1162061c448424d8cf219fc067895505361f0c33d89770a220bec0c8867d12ea12dc15080f1015e232c0628095012619bc2b8856f0ad2158c1aa834f0d461a1c391824d0ba61224131824f03720dac1fd89250b0e098432382290c36246431084fd12d5093e33d86790cfe25dc28882fb019e25540c8829b0f8619f44ba84b7054203c42b78569049a174c24180af11960d541a78263015612240068093076e093c14481ffa10207fa144c3b7210226aa127c6790cfe033c4aa8191018a024c0fd424d8d461a1c39186790cfe19ec4bb851105f619bc3248093018a19fc33c80cf12aa06442b485710b0e0fec0dc81fb945a0f1c4c34191812a02fc33f86790ade158c1ad8355069204d441f80fd049e25aa067c0c5012a02fc33d86790cfe25dc17d85110cfa25d4337856f0ad2158c1ad83550692175425980cf026a20fc07e896b09fa13e430d84390c8a1c7c34186e508da02c412640cf8cf219f433f89750cf625dc04a80bf05f614442b7835b06aa0934259813b054202c4067412188260ed2087c297062e0cfa062c095017e19fc33d86790ac60d6c1a48135107e03144b580fd05361f0c061805b021e02bc46581210c662902090c67b0cf219fc4bb834f0692186c310891904520b9a087c6790cfa19fc4ba82a1096e19ec4bb82fb0a2203c609d80cf821e1a84340869b01e1031604a80bf0cf219fc2b7835b06aa093433c867f019e03144aa80b11375033e33c867f0692158c04a80bf06b604d441f834f024203ec48c80cf0512255414d87c3016207ec30d82e900820644003429b812a02fc46142898cf219fc04a80bf06b615bc1aa824f818a093607c87c2818b19e433f83490ac6025405f835b026a20fc2b780c512c6080e22284a6819f19e433f83490ac6025405f835b026a20fc07d8919069e033c17384f5015907ee33d86790cfe25dc17d8511027619f44ba866f0baa12cc322871b0e3e1c8c34086830d0e1a6c37a86e50d46156c2378113079606e41d48943083a10643bc89250052009c43587c3053e03c20c8c6790cfe0d242b18095017e0d6c09a883f01f6246433d867d0ade0d54005819101f21f0c00680c30d2e016c2f982290511064633c867f0692158c05f835b026a20fc33e867b0ade15a41aa834f01f21f0c0628963088a13ec24182e1203d033e05f867f0cf215bc1ad8355045e016c07c80ce824b0d3c1ac81db0cfe19ec0dc85a70d624242067c0c30f85025633d86790cfe25dc17d85110cfa25d43378355069e0254340871b024a) (ReplayFast.packedGroup 6 0x21fc2c5892e896700dc55285710ad20d641aa834f0692266401f8aa707ee0f040dc8ab514e22aec32f8195157912be33f867b0b3e2acc0dc835906922ad42de85af03ee2282210c65f157510761fb800d06ed101e29e866c871f0a0c11c832301c10ce60048116866710bc28a8574863319dc2e342e58bce147432b411d82860472164c0ab08a90a7e17d8646852f21d438c40c581b20a9c06241918aba15841fd412b8272105c094c55b0d2604b207ec6730a16176c32440c5897e03e204dc0a102fe00c200fc34f06aa15a42b7835b0cf219ec00f812b013600f409487c50912031407e8957023a207c05a88cd04d2098c005908a825303f4095801f0cf619e41ad856f0ad20d3c24480c5023a04a204dc09b018b19ec33c8009006e20ec40f8191000d026e095801f0cf619e41ac834f018a002c0ed809b112a299c4d781ab157103162b48571025603141fb803f0cf619e4003908d103e0646095801f0cf619e42b7856906aa0d3c2448957032202d405888cd0f8a422c13141918cf619e400f856f025615a424489570cfa25e41aa834f13c627342ec8461119a1c5c4ea40c58cf619e41ac834f127a42040f08895018a012c846881e808f15c42b48359069e07841fd8046825719ec33c867d12f2024c1ad8569069e0e5449485770256405408d8191103d04ae006812b072a007c2b785690156120c1bb412b872a024c33d86790cfa25e4494857702564224547412b94662b4433d8679123a0b3c59c8195151d04a64ab80b1103d03f600f867b0cf219f447c89788137007c33d86790cfa25e42b7856906aa0d3c1348489119a17644ab4055967a297c12589dc80471c2437e8694803f0d6c2b4834f023204a433c867b0592233440f867d12f2024c2b78569003e0a8425b80550aee15e4494886f004600a4076877d0086081c21386bd0162255c240900706aa0d3c00280ab00d2055c12f40558cf619e433e8979003e12dc1508129103e04ec2e9866f06b6158c1a489db0256184c058871512ae1bf434f80ef017e03b40048037000e112409a8a3312e203f4421401f825219ec33c881f0276174c33e8979012619bc1ad856f06aa1f1407c801f004e00ac076877d10de010c10384270af20a7c04d812b0d2a128c37e89650e2a1d8a00fc35b06aa15bc33c867b0f8a03e409482c9119a207c2e9867d12f2024c33785710ad224a42118577096a04ac054801f10de081414f86130e1e1c4c38887070e061ab42e4817d0b0e015444a86b1036624f44d383f50076410200fc6790cf61f1400f8007006e0642095c67b0cf215bc2b484810256255a094c6790cf6207c09d85d30cfa25e4049866f06b615bc1aa835f11d20e5449484230aee12d44ed8b1705ca0e3c1998339052e0a7c15086cf0daa1b4447e886f0f8a1ca437e8711004a03e435287150d221df405f80d901aa183404d896510860434247812885cb108c2bb84b50fed0b2633e867b04c308ec2f5412b93b62b9c2318b1682271444089812b0c91031633f867b018a06e20b2c00d072a0dd2095c7230dfa1a8a087c395006503b607685d30cfa19ec33c856906b60d641aa834f0692046c061812b04c20ba417388af0bd617a40c18229045a115c02d8007059202bc0c781e5076e0dbc2c3810f05ca2a3c0c881650fe5043e049867d0cf619e4337886d0fc621bc423813b0a220bec0fe810f0c9211fc36242e5812619f433c85790af6207445a8319021a05944e042c98ae215a4847824f0d6206e4144c36f07fd093e2b4834f06b6046c049867d0cf20a241278b2e84c3024c0ca8261040319fc33d85a1040109860ca8a8f0126065433e812b0ad20d3c1ad811b0cf20d641aa834921362654827810d049d08065498a8f0b7a2a42095c12b032a286a095c0c3069e0d2417388af025606e405790810d6228d2095c349069e030c17380ed0cfa19ec1db85eb0bd208b422b800706de0da451340fb81f6205c40181010fb503ee07d883701fa245a061c0c3210a04ac2b4834f06b6046c07680930cfa19ec33c8571033a17ac2f4909b0242080445781c507f620b40dc858903f6207c4b880ff123908062b48571015e0fdc839836f0402422c019412b818615a42b184fd01da13ec0ce812507520edc0d0834f06b6046c2e980930cfa19ec33c866f0ae20d641aa85eb0bd223a411d8457088a11241ff8383000e161c0e28183070a008409582e5103a207c40687e30f2a0bc420d82050af204f45198b3905920982172c31903220b9450a8a1b02e2053218cc36313450b960868363139906464d38a33021a276a095c67d0cf619e4337891d1236200c48781ff10aa12bc14f8554824b104c1d840c38ad203b433e867b0ac6030c092908509f604ac0c885e90892019a092c0c30cf619e431a834f06b222bc0ed856906b6046c33f867b0cf2158c27d82e50372169c09286b105121fa2172c5710ad2423c47483fe83230d3c1ac81db012619ec33c891d10fa162c8479090818715a41a7835b023603b433c856f0ac60d641a484b3018622bc0ed819105ca245c401887d01fa049441b813504fe23bc14d800706de1202172c34f06b222bc0ed856906b6046c07686790ae20b9440b888f01f6049413f8121000e23bc1b783f685cb0d3c1ac81db0cf619e41aa834901fe207c3f48621157a26d40d58a6a8323)) (q (ReplayFast.packedGroup 6 0x40da02ac67f0cf6168433e85eb00aa1a9445d46a98d521ab65208b2d09ba2c52354c67f0cf6168435385bd0126197c30e903710d11a9e51a84df16311a9633f867b0b421ff450546a38ade15a4241867d1696401459889df16362d242328607129d1a8631f86288d3f063c2d0469b8cf619e421080cf121e187448646978cbe137c248895e8d2b09f424888ea851315c42b482888d27197c315469189c20e9a210c67b0cf21084485468f8572089a346c67f0cfa24844b3857d10c11a2654d8b390b4e2b7c13a8a128d0f408424446838356062a337c67f0cfa25842fb88ec809319e433d80490c66133431a82b9008e15a42b18359069207dc337819514361a0c27c84132076023a341c6790cf6065431984cd09ea02ac542903d0d03011c003835b0ac60d24047808b026a128c306466f86920d3c17145c78b8e27dc382827914ed155633e8679012620242aa857b124d12d625a8b3680930d641a481f700921846023835b0ad2158c1a48413076a022c04784fb026a4114251860f800e183600e83828b4f19fc33e85a711ee235c2bc88d88bab002c53445c78e0a09dc13e89fc8b4f19fc33e884d109e15dc42445558cfa19e4404886c8a9b197c2dc44b59662281c568865f0ee512ce2488442895f2d4459388e915e910864ae861f12bd080615c818c837317ec315412795222cfc13b8ad2820319ec02d88cf0c3a2342067c6230c42007a038c00f02bd01262b4856306b20d3c1a482e909fa033c0248abd156a07dc1008aba809315a42b184fd069e0d24174867b00922c5451682d11166049c03840498cfe19ec0dc81010ad2158c27e834f06920ba433f835903ee01c4024865f167e2cdc51f85bd05a212ba100c65f00e1040633f867b02022d0c0dcc5a103420622080cb4f069e0d24174867f06b2040459c81f70b7a226a080cb4f148215a42b184fd0cfe19f41ad835906922ce40fb8b590b7a22a404988ad020217d42fb882b114e225c06f813482370b440c640cf819e2af45538a1f09c22ad42d383a6819f079c1a7834905d219fc33d811b019e167c2d083b720ca171a08dcb0503da2a12067c5690ac613f41a7834905d219fc0dc80cf023610840f68201143612be2708910884319fc33d8b3b0aaa21e4488858b122907ee008837483730684067818b0237153416881ed1435033e5a781ed153501c633c801f1156188444f40498cf62d3c2a68126808f00f4210867f0cf619e41ad85690ac60d3c1a48049008e00dc01f8081023626945168a85032a0ba427e8b15019e03ec16885a1160606c403840cf807e00f40d08049008e28b421080f1162901c6306861d10f5011e200803d0842000433f867b0ae215a41cf803700ee0204041837d00e216841fd804706ea065453e8995152208041e081b1110501c601e867f0cf60d641a781e10b3e0edc1d14047873e15a41a7835b0236011c2b883fb0cfe19ec2b1834905d213f40dc80cf095e07ec3b487ff120201c448141fb873e07ec27085d4895f19fc33d860e819f06e42b8839f0ad20fec33d8187019e228c30f866e83730e7c2b4856309fa19ec0dc81fb0baa138430641b9873e15a42b184fd0ae20fec340866e819f0e7c0fd82d10ba9012601e84210cfe19ec33c8049006e00fc4d281b90b422c0c0d880ce837300f4210867b0cf20684067c82f007e2c142b4834f06b600dc08d803d08420d641a482e903ee28b458a82d10ad2158c27e80cf0cbe2c3a093c8990c3a2272067c6790126033c2d68908809319ec33c84b5006e01240ca86350c660ae426683a50ad20d3c1ad811b007a0d641a481f70cfe19ec2d081b9007a10840c584af024e0e9c43885a91356012c3f741278cfe16bc2d589411016163c09344af8cfe19ec2d086b1152106e64d683c7167501262b4834f06b600dc08d867f0cf616842b8839f07f600f421080010ac60d2417484fd0d0606e43438555095e01242d7807500fe1842257c67f0cf616842b8839f0ad20fec0dc84af09651a1e0dc867f126223fc49585a90a991a0e1cf85690ac613f41a7835b023619fc33c85d503f60b4427089071222200448b88790b52012c4d64611873e15a41a7835b0236011c2b883fb0cf6158c1a482e909fa184433786810d06187431189028d0719fc33d8931100a24cc03887708d0321dc31188808cdf0e7c2b4856309fa15c41fd89b514822d0c80181b110ee04044104611873e15a42b184fd069e0d6c08d857107f619fc33d85d5031207ec16884e10c1f2444400891500e21daa0fdc1fb1469183643c861f111917564da83c7168512d601b81a1007a108433d8679105e00f40d08421096a15a41a7803d06920ba41ad811b0cfe19ec1ac81e10b3e0edc2e3c39f0ad2158c27e83a507461554024c0490b4f16bc2d68092809319fc06785a911361fbc31180488aab28dc2708b4e8a9b28dc1688b4e896b079c0c444b3936a19fc33d85710ad216841fd8b43078e12d2257c61d125d10865398569069e0d6c01b811b143e19fc33d84af1566167c25983df154e2ad42b18359069206540fb8abd05d213f427084210cf2024c06780fb0b5a020449f453389c20e92257c0370966000401f84ae8a5b0df41ba44af956a0d641a7858703c226642b88569154e0fec1e38375095e0df425ac1b90cfe19ec25a892c895f12bc55744b58b52) (q (ReplayFast.packedGroup 6 0x39ec0d680ec83ff1b0c19f410182023aa413b81ff02da06240a5822283ff07fc7f9424f867e1b3436541ff82e226f40c38150837300546974195802a34aa0acc6030cba18ea0a7c037013a01b2080c9bd059604046e2414d802a34c2093c01102da05bc04e824c823302740444101835a03ee0c480ed82ce0542067c171018706b40a840b3844e06e422140af8916110a04ac4cd074d024e0e5819c80b700f4047405587c20ec2024c6070c01011e0d6818a803f012433d8679003e18d4170819514ee0ae433e867b044a08ec2f58a95048a270200fc0470ad2158c02a801f029e001c02d809308a2115404a8383082613f204ac56f0ad20db4005868681270d241aa828706fe128c2e386890b4e12d202dc0470ad2158c02d841309f60ed202dc047029e15a42b184f70cfa0d3c1a482e700b62d6459b8add147e040420e82cf122615e4429405b869e0d2417385690ac613dc1aa828700b62a6c59c8a41165a2c5456f84dd04ee030a02dc34906aa0a1c08080fb012a02cc049401f80aa0124023867f0cfa19ec2b785690ac60d641aa834f0692007c09384fd01da02bc54d8b390826184400383b100b60a34251845106de0024144800b0b42033c53540ed803e15a42b1804900aa13f409380470cfe19f433d856f06aa0d2459b8a990826184400383b100b60a34251845106de002414485a10baa033e24481a102e209840a640af815e007c2b485630092015427e81270cbe011c2b7856906aa0d242098611000e0ec402d828d094611441b7800901da1222057c055003e049c02385690ac60d541a4800709fa104c30883b1076e02bc14684a308a20e0c1b7838506ca2bb2057c04900b719fc33d8239031e16840239040803f015402383550692007c22a837f0946001c1468239046a046402d8a9b16722d640578a1280b711541bf84a3019e0d541a4828d008e0e041da804900b62cdc51f8b0f14221a042d384e1031e1a342de87fc80b7197c02d8555151e09f4503411986b20d540ac8182819f0d541a4828d008e2a4c5a58b31141a053c057c27d0b4d007e023812100920154023867d06b20d541a78349003e2a6c59c8b5914822cb458a814f09ba001c04980b3018602bc114819d02b629ac0b888630bda0462057c67d0cf617ac5aa8607118e409c4b6401f80aa011c33e867b0202007c59b8a99164e2c3c0a78093019e2d4405782b90c3e1074432857912d9033e4578420815f19fc33d86a111722cfa00fc0cf0cbe015402480470202053c00f8093162d007e32f80470ae215a40a78007012607fc00f8229033a056c004800d07ee02ba00fc679003e19f433d85eb1192409c59a41ff8cbe08e415c862a820304048318a308203137c26d8a2c819f2d3c5498b051636136c58d8b310d4622bc49c8a62818719fc33e88f311e215e442540938cfa19e4049896f0af2219a059c67f0cfa17ec2fb895b12ce218c1bf857b1245015602480470cfa19ec1ad856f06aa0d240018055050e02cc82280c308260ec404483b7024e02a422584490b8e03e41c185e900b60e14014810f0202239447c80cf0bea238433740cf95ea033c5a841278ad2158c27d41198c0e2d52080c9df15da2d24067c46b06c5030e2b4856309f902ce023812106920d54143834f016602a417385c7019e030c54d40cf8202033c07d40c3802a284a059c0b30cf20d3c1a482e701862a6c53b8a1b15322a34167865f09be245a061c34f06920b9c0598355050e19fc33e80c316722d645208b2d162a2b7c26e827700b623cc47885a90aee238c1be88d48187011c0ce834906aa0a1c001867f0cfa19ec1ad85710ade15a41a780c3083a03ec04a85bd024e04642cf8b090396097c1fb85eb09060ddc1bf869b03fe2b744f48a3f13660b3c086880083ff19f433c865f0bf225ba07dc67b00b6040430f88f48187033c08080c304ee28fc2708b0e8187294c56740b386920d54143834f169e2a4c5a58ad904ee0b9c51b82cf020101560249043014e02ac059804702420152059c5630ade129c33c8a9b14362a4c54c89f70d2e2a3202ac34f06b615a408c80ab014e09fc821867900aa02cc0618b39166e03ec51940c3a086029c05580b306aa0d2414682330ac615bc25381ff01862d6450986951659030e1aa8349014e0a341198047033a0d3c1ad8569023209fc33c841d0b7a093c46d80c3146a2cfc07dc65f01f5030e0558047033a072c061865f164e108649c8a68849f2c240e18157167e197c127441d8cfe19ec04989690c3e24420ffd043014e02ac0598047033a19f433d856f0ad210742e985e9213612041af86ad019e07fc32f84af09be28fa20ec0ab11b62c2435240b38ac615bc2538b4f169640145068b1b0922108202ac0ab0ac615bc05384a7208619f433d8679045a17ac351805516722cdc5198a070d2e2c5a02ad043015619ec33e822d0bd61a8c2b7856909060d6c053835501f209fc001804700aa063c047837d06ee107435280b30b7a1a9c5a140b38cfe19f44b3894d0f82231405988f88d4f19e45758b3f167a2774235865f12a11a96356856f0ad2120c33f867b0d4e16f4049865f0c3a27a45938b5108ca254a20ec67f0cf615c42b4859f0396107202ac67b0cfa17ac35185630ade129c1aa8349051a19fc1ac816303061aa402a85bd012623c443089590bf6) (ReplayFast.packedGroup 6 0x27403683b710071aec74d4095819e200c0d681890e1e0efc1e381ed03ce062c15c8bc91dbe06b42de85930c7a404420080950c71200e40180ce84f709ec6eb4803835a062437c870e9003114c22b86a88fff14742b747fda0122ed23fbc45308a212643b347f38ece15d424f84548fdf150c2b447e98c7218d419584068fc70c242b747c5815608da147c26b0bfd0a2e147834305151ed605480ab1b76349c3da8e728f87341c69287c184ee25f23dbc98b02de0034019803106ea0ddc26280a30a3606442ba47b584fa25f23bcc2b913791dae1d284cd08a61c0622b836887df02a405583ef1b691a5613c822687df3484729814d84f225f2067c0cf01da1c041f783bf0e0e100474f8365070a0e0c251814c87df033c3b58e8514c2298c3538bbd00221a541ca81fb06ee0e0c1f783eb08e2127c2ba469588020df434a4773802a349a3b8c01516f51dae0768e9e8e03033c72f45db88f20de2067c61b035a033c1df83a50b2e16541b2836902aa054428182f50bb61c023b4c48b08a91d963b284528ecf13ac278857484f70b2c76740cf84f61be477180cf1f4d1d9600183788ec716f42c1474f88ca10fa38ac2790d790e2e26e844081db1d8c076871507161d3c0f686bb074a13746e047638e2a03b41c5874f0e120efc5278a51091a123c3888e808e9f3a141df83a509ba37121c5c38b0e2b03b43a78e55077e1c523a7c0ed035a0c4c0c4870f035a06241df8a7907760f0c0c581e903de411c38e874f191e10fc0aa845b048e0bac144474f877e29e438e848d0b7f1c4476f43138b0e0402076c313071616fc07646bb8b7a16cc1d2818d0b22197426682b90d751ca622b871b801a0e541bb45bf8b7e07b4345818d05721c241d284cd0e2e16f46e047178b2216cc31e865d0c6d1c260f681890b1a1c242da470d8bf616ca2dfc1ed0312069c0d881af091e123438686770b7a16fc2c68bbb14b20e9409384cf04dd1c3624585b508020e541c140ed81da0e2c3458dc48d2b0e8c1db83c706ea00445de40ed8716161c2488d3101da029c353901517790e2e1c5868b035a06240f680cf1c690e2e0d6818b057206240f68587092203b406786951b3d0c4e3868e5f0e2e0d7c72d8e5f0e3a291c52185bd0cc21c6c1898711034e06bc1d183a50806133c1c5471d89ae10141d3471b8c1215fc258843e8e2f291c521835f091a123c72d87150e2316f41898661034e06bc3884715874a13746da471187861c42330c1ef0cc216ca189c5bd031606242c98595062607a428782f10e230eec1c5c2890caa182c369838b0afd1c3e1d185ad0b291c3613d86f9876e059213dc1ad0df109be13d826f05111c261d084428e0f0efc1d147018ae2191423f87008e0b13746e846ff8cba18d237ec2b904d608e237cc349099a0e9237bc1ad02a90d260c5859705720d2237ac0130de71374376c3a508821bae1db845706f11b9600981a10dca1ba60b7815e8dcb0edc2c68375070a160a351c013076e0de41ba8457070a1a8a371c6070bc11b8631e85968dbf0b5c11b46dd80261a9236dc3bf0db313741d246d5848a088a368c70d08fe1912367c23b0bdd1b361df86cb88c60da2362c18b02aa1b0e15c868c8d83090411146bf8c9a18e235ec243044504060808f0c8d4b0b2c35a41018202376c26e83a508820edc1e383bf08ae2f4c3528ee28b870bfc0f0431b8b86069c2ca412b863604aa35dc63d0c6d1ade30482888d6b08940c586b184761ab60d081628d4f06c41e386a703160e9431e82b9099a18e2355c60708ca1782354c3bf06d11a9e0d883c70b2d1a9600783788d47181c2ee85890afd04060808e5e8d43004c0b14689876e0dd2080cf0d0d12186c0d681010312062c82386a10d16375c50b8155062e0a4c17582d30d7e07fc0bb81508d430ae413584911da6351c34dc0a7047104060d6868903160ae408081ad03160ae42488d470d2a3b4a34bc4dd074d1a5605381550d1b08ec11b468b89ba110a344cf0d067e06b40c5821f02a9198e09d9060862b0c5433141138276044a1c7c0a7071d043e006810e849b0034126429f8ce60a7a343c67510451a0615590508cff0a9414246138cea184a088c13b022119963388664812f04fc04b45c98cee1722077c13d01dd191633986448c9319cc32446418ce61902323c6730c8d19f637e86e08cf71c1c36f46798e0e1b6a337c7070d6d19b638386b48cd71c4437446698e221b92333c71d0dd9196e38e86d88cb31c7436040178e52005a32bc7290dd5156e37f855a8cab1be42ad46198dee156a30bc6f50ab51856379855a802f1a2c00b4099827e0262096c13902590ce60a18338880f19e420342e58cf60b92308c67d20b117b6009837681fb0bd407e409b8016026a2eac13f210d173e33b8b208b9b10bc83941178286045a08ac143022904d60a081348b9719fc2e745c78cfe17322d3c67f0b9515c633b8ffa81f3051407c456f8cf6196a2b4c6790cd9158e33e86188aab19f430b44f78cfa185225ac6790cd512be33c8668884319e4333441d8cf619621b6c67b0cad0d8e33d8654812700e404940c5828a03121adc51920fd0d6602083b486ab0e142bf434f8e221aaa1a4c63d0c710cfe11382cb1bb50a2619f855b20d21b2a080c60308861974266863a81db04047c380ed1cf609fe0d6818881db))))) (q (q (q (ReplayFast.packedGroup 6 0x16f42ca45bf8cba16c21e1c6070b0106be08081af078602542fb83bf0e0e10042df86bb031206347138ef903620b2c0058c1f1ef200dc00380a7002a364a2fbc0951f363b740f686bb03120edc1e381a11806002c0a745bf877e079c0f6870f036240445e6458d814e08da1e1c101035e02541e185bf001607b40c682b90312068404a815f02c605bc0b6826b0b1a0e9435d84dd1bfa18b411c458d83da06242c6870d0e1116fe2fb871d09ba1a2c1d2848d077e29e453d85be8bef37443668c5a87870f0c0f688230312207c11d81a102de002c0ae43c38c120f0c00581a102be058c352816f0476375c11182250b7a16040c385f70b6518263838705074d141e3668c4087871c740c490470e1e0efc1d08a791dbe110c246871085e316bc30142bf806e2f3215dc1ed103d09c601b8b96835f040404a801304e20aec17881a1034e06c40d7816302be05bc15f83c30b7a1b942c086bb0cc216441d183a50cea182c30481870a0e10142018289027204ec0818a2e8787201400a8ef8857f1bd415f862d07861d8a316cdfd014e096468a85b598ce16d471b43c3870a1fca178c2bb04e2040404a80130c36411c0c5818903da07bc0f4870f076e0f0c1bc837508ae0e1415f8ef90b7a1d8c351857f0b2605bc30582f10c8a0584392823b049e04ec05e89d2857f004c1db8375070a0de422b86f5087e110424883a1057e17066fe80a71a290aee1388101012a004c00382bb034206c40b1815f02de00dc2e086f5183e2fcc2de858104b2181c61245c197362e8c12c85bd0b02181c5d442bb812a004c00382710202062438783c7006e0aec37a8c1f17e61a8c404825918490aee5cd8ba310121a8c12c8ba884e3040404a8013043a0aec0d0827102c608ec112822304ee09ea15dc0950202186c00981890e1e0edc1ba838506f2115c1e181e903da062c16182bb208e1a942e08e27145e16f4351857f0b26182c32285f588fe41ba2e0c21d087e11041d082bf04f50d26248843e857f16f42bf85f50b6109c600981a10dca058c35d823b030e0892131c3bf0ed5040604a800b012a040442486a70b0e098c0c5818d0342058c11d8271057e0e8c1d284cd069202ac36f88010c5a11543ff82dd0fdd0d2620081e720222fe218dc0a91ad90afe1df87690dca163c40085df1f6509c604a86b504c7025408088490b0e0ae4131862d15aa2b5c70082bf058e1da418d83a3074a133429484d5106e18ec31c83491f12197431e81a10b22058c2e0882d08a61134054848b1ada180c2fe82710d6d1da61df883c8c5b02ac40087c504720c4c13587e90cba18b43b48602907b0edc7b186a306f211e47c44263857202540808849043a0b2c41e83a5099a18e41a481a102c6057c11d82ab04c620b422980a9044609e468c483d877e20f470848499092003c3538c2c90931a9c6168e350d4a3e140559006908f00546b648439ada20fe00a8ed2907b0edc351837908f2391241dc1a102c608ec1db858f06f2115c2f148378c0e18ec31c865d0c7a17f42ee848b08ae1132374c1a10dd11ffe31987ff08a520be356818a900302ac40047fd84220782131c30904c509be182820906b904061378101012a06240c681a103620ae4611800f1dfa057c0b7816d002a09ac13b8d970d363df23f1c63d0bbd0c4e31d86350a2e1f8a137c101105e0c4c04a818903621ff40c481af0362069c0d0815f02c600540b7816d04ee20dc41d83bf0e0e0da41b283a508c2116422e841909ae2d145a3826e907730246be8f63107300dc807483784b23d8c3668cbe905f025400983130dea00540c4818d03420ae40af816f103e05b41358e010d3634623fec00f0ff920b62f38638905711842f1482384ee088a2efc6070bbd207e13b816c903b0f1c1df8bee9033118464d480d878e0efc5e446df84aa1b7a405c4c501f1200612c88009013004c40048058026307c6c98805014e4052402ce270d4a3de23fecc090d9a2dc23fbc51b07f504060f381010ffa3e7c3fb87068ffb04040f386f907461fde20086a72022308a080c1e7012a161c08087fd100a0e941d186a709ba1fda402c3c7077e3024708800f006e001c34587c10922200e7b180a71af91ff604a86f90ff920060b1823703421eea3fec6f507461a9c3fbc40120222e9a3f9c5ed08ae1f0e1d187b7887e10043dac48b07051c5e12c82348b6b12443a7425b84b605822d4c00f200d0fbe23586a8824f06c402840ed8b1a16d2067c4790ec9027e0558238812b03b404a80cf013e049c1d183a5099a0fbc0c686bb05721c5c2d48e5b0f86115424584a30c0609ac13e8277047234921f7c3a5099a07b41f788011ca9049e04f80ed012a0efc72a87b5077e0f1c3fe409f819e025404f818d03120ae40d887b70d76396c5dd812704d609f413b8d2d0d3639e23dbc0cf013e06240d880ed012a16342da85b3080a19c440187b70f8702a405580150f851ede04a9015177602542c380ed202a26344c4898b06be033c1cf8711095218243f9858107221eda3f9c7f708ea1fca401c0ed012a0fbc401409f819e03b404a81e703da292452283ef10060e8c1d2870f080213340d88453175e11d42389019013e1fca401c3c7202a2eba076c09501da396406781ed012a03b44028e7f077e200a402c09501da033c0f6818903622ee401b81a10022) (ReplayFast.packedGroup 6 0xc0c1b649bb85964072244c55d0abe12224dcc5670ada12224dac2a701f126ce22884550a2612220e3c039038d07660ec81d104cd26be0d082b9100926b615c80929357054c1b3857d0bc1269e1658224930326041b449a5815608d24d1c2d11ffd267e15c87c493370b8404949998a26146c1d949958486208a4c6c2e10f89262e004900e8a8313d443b85410769261e1c28366890f005468f4485890e159424249818496420c2c7882a92fb0da42f1858f02a925ee15c81e7033d25e611083b2838f071c16c43e587ca0d724bbc89b0769253e2208369099a253a4b3c0bd2106243608581a100dd0ff600583fc9077004c41d4681854a1a0225bc13d096d14ae01e890c862b14ac18a49618a36259a49ec03b12790a4e175829291770c8445d489187222242434c04110d1233646683b082270bec0894953885225820fec1fd12a523a615288e892130f7c484429580120a52479c03f11e521ae153886a840714e410149758362062214fc511053d19fe193867e8bcb0ca42f24971861641922aac4c30aa923d601f88f492df02ac2284861856a218225ac325096921962908864905f096443882350572000c417496d838a002c0b142b1856203e24b4c0410765259e240856d07fd2596186851d0839258e1ef816492c310ac1ba495f88f211444aec00306ed256e1a283510509256616a89188d030c9c10581f7051a0a1c133803d014e0b5411b868103391406053823489ff14042ae84fe92af08644914955801e075c0af49538b5a0c62363c3d706ea10ac1d844b7896e0a84363465b8a2219221e9c6170cb60f4a4a8c1ab02a91df632f86028edf0b340c5476d80760f9c1d946238c46188430e876e8c471db4311877c929f0edc1d9494d88ae251e11d85f0928706840ce494189b60e9249fc40107451b463688612927b0f8400880550766213c1ba493b85460a3249cc0b506d124d626683b4926708240f24931926232142318e86926311842328c78925f0b5411b800503391f3e09d813f02721d2c01387ce809b04ec09f804c925b146408e45e581be151409a4555855e17942aa492b88f611f41ae492987be0eca493c30d0412076a492c64b0c71248e21685ca85cb168c17285a4924303fc112491f88c21b8a48ec2590be1246e0059030923307d40f98266922f17a415785f0922b08dc151823892270904488c155044a243e0d082b90339223618f8163111a0582486c19f0c7607d42b4490b87260dda2a0c42904de11542a084529213219c29d83b2920f192c482c6390c6a0cbc203490383ee021a480c1b302a123fe0a38143001e01aa47ec25902c123ee01a802f0016060a47cc463088123de0a38141011123d60a3814111e7104c04448f184820892477c63f0b2d23b60d0815491d7003c0eb816287fb060413381c107fa0672222c5130a7211120f1c4df0885077e0ef834d03c523a6151816083f7081c213831883ab137c22041d387c207ea0e7c1d5039e099a0e6c1cd03a6099a472c03f0249238e45785cb086e00c2470c0390386067246fc3630ade157428b85690c75236e28b841c91a310742f848518386066c0ce8851117518c629088d0896b14f431884b491b30cbc192880091af131c26185ec91ab0c9c18f880091a70cbc44f48c38026010445a816302be067417e88c291a3219420e83030339233e02088a3119b004c1bc83b30c12130429d851308560d7244dc5391135232e1e08364919307142d248bb801e070c03888b11176058a463c4db074d231626d8440918306740cd815f02c622d417e88c091770bf445d48c3900a066c460c3211177082c13348b98a46047245bc00b116b06040af48b3801606040b048b18386003c03882ab02c522be21a85ca915b0c2443d48a98a360d72453c03d0339228e02083b087fb0bf40b143f987fa159c1fc48a1860201a244fc5470ad1227627a8454913712ec199489987ee168a44bc1c905b30b640ce4895860241f2448c3dd07260d72446c2a5110522160cf819b1107084417f826691031384315487f88d60d9a43ec31f033d0b9600983090b320b941bc487b8b4a21e62d084310b95169e21a85a68a8312e42a0835c90ef13d41d94875864614fc09a487184b208ca437c037013a00240a7806b061641f2436c4bd0ac5080e25c820285270c44149906e90d7035407c4869833e066c17f821303c9219e1ef83b090cb0c342ce841c90c7095c1194861899603e242ac0090239214e1f881fa90a300e40cd8321033909be28a851b08a5007e00f826e8ecf007c3b34333803e0cca427c01f20d51a0600f86808aeb007c83d435d803e15d2133c01f06b90996133834b04c9213600480f50529212e2e585a7041e06fe0df819a909306842fb46e98b061ba42ca4713899a0482222c44509f1124e2498712907b00e4036414f8012053a41bc46106cd20b62bd81509013104c01f808e900b01040ce48018082067a02ac03b00a901c60e180708fff09e430045fd8cbe17f23f7c2cd03191da612581528e3b09ac11d82348e23007404446a788261a9a386c1a102a11c261c283648e0b118421f46f5839600e40cd45d588fe185a2e7c5cf00461752372c2cd044d1ade303865f0bfd0f5632d83d48d4f00ec1f383b08d4706ac0a846618552158a316c51f06020472305c51309f9182600983748bef)) (q (ReplayFast.packedGroup 6 0x2394576c1a1169d2a5e16789bc94eb005473249f3815602a44f98a9714ea27764ee8a9e94eb02ac2de80a9000629d428883bf0d5216442ca845708d60e9431e81a1166e13342f488b510da113253ac0ab0b7a161c002835f002a3b2c1df859506ca29d41c28eb51f1206c45e34a979f0e34924f9c0a915da27cc8478a0f152e424a507cd1d04ea377a4f9c5bd0152000c3528a0f152e27cc6a99065077e1aa41f782770b22115c57d8223212b18f44a349f38152161c001800506be41cc4398d3f13e60efc42883f914d641045be4873937a09dc15c8223033e08ec0f3887302c12a5e2de800304f21b54111823b02c605840d0816f0bee164c00a8581077e18f48438ef2941f000c35280a9000a0d7c54b8d8f1abe0efc5074a9780061a9454b9063802a3b1254bc587000a0d7c83980151dea2a5c1df885107f229ac8208bd695db2bb467d8b2095db02a484a8aed212e418c3e08d20a12f1a5416580151ca12bb62de80a9000a425c5768d21077e26f44878594a12f1a5415c819d034200542fb83bf1cad425669a80151cc5424e13b8d08a1230b2c1678e70a11f16f400186d5044608ec0b18161034205bc2fb85930b020efc31e86050bd63882846c2cf0d25422e0d08196a1130edc472487790ee0edc27a83b507021c0422650878c0a17aa842c00510a241cc54d8a6b07f24102840c30b02293e260548f8894eb29d4428907314d60fe48208bc6a0f721b42f44a0f8b0e41cc6d68a0f0b7a214453583f920822e42839c5c70376083c0cd47f9879e1fe2837cc5f014e30f2835cc3f014e31da7fecdb9014e341a59acb3501562ad22e2c31b0156365a288cd650156361225bc675096d0bbe1db8968854334640548e2a822309142358ffd017a02ec23383690bc2178c177851105420f3c07785c5022141a67a180a91aad419675d80a91a71418e69180a91cd54186165822702d6063282dc2cf016541661e781b31059414e36a8f48a0a30c0408a504f802a3752824c24b208f11ac81749ab88d6092c4d5504588d6329a821c35d0ece11dc2265041821a201a81fc015192540ee20a840f06b9119e1c4846706cd40de1df8b3aa053118412189aaa0470f041b45021802a325a80fc0151ddd406600a8dcca00b005475a5003836217da800c40106b13fee21c81ae8dff18f437f4ff3870a3e261fa8a1a9f0f005472949dd802a373a1edc9dd09e613b41ed4f85802a316a786c015191928ae00a8eca8dc306843704a2989ce199c5148a2b0c2d39ee1658ffe9cf3005477849dd876a27741d94e458c0e12443ff4cfb802a36d25acc005129d2d5600a8e5696a3005475c4b4f876e17da5a5c4570b7a1d8c2c0815306c2181411d85910c7a17ca5a4c3cf0bed2d1e1e781b30bed2d1600a8eec9687005472d4b3b835a20b2526cb3b0156293259fcd7b014e3d8259eccb5014e311a1fac5650ada0fd44374ab3956602a40558d249677358c0548f5c964f35ac0548aa6955f2abc0558b268b4f171c2d38b39843608640184b379ade02a47bf4b359ad202a47bc4b319aca02a47b54b2f9bee029c6874b2d9aea029c7ad4a9f953e02a40558d0c964f2abc0548c44964336fc0548d06963739fc0548d2696330b7c0cf4b17876e053a58acc430152329a587cc4701523322584cc410152324a582cce501523132581c17114912bee6ae80a91e912bd670580a91a1d2bc6002819f00b60ae481d4aed9d1a02a46944aeb88c60d9a573ce270152345256fce190152344256ec13b027a02da56dc14f1749228645089e895b330fc0548c7c95af339c0548c4e95ab3d140548d5895a738a40548d1695a331940548c3c959f19a42364abd88c20e2a55dc01519212ae623086a8956b3de40538d92956739dc0538d2a955f312c0538cb8954f3dec0538d94927324e40294aa59e42029c6aa4a9f9a26029c6fd4a9b953602a40558b8095372fcc0538b869533152409a4a95973602ac5d04a93879e06cc0294a9182e21a8a547c1b120152a362918116950b118c2308a3694fb06ac1e7882c94ef2d940538b5a94e706cc8414a719976029c6264a6d879e0da2535c11514d30c04185819c94b7118c52d4a6788c6118467d4a6388c611845b9470b84822dca357c57102f61abc3854a6188ca40ba52fcebf03662f1252dc461195d0a5626084c50529296612289a694a7001450a83b4949b029c6bb4a498482054a523c6050b09291607f80bc8b7f10042df4a41835a03c251fcf331c2e0b2c7b44a3984821bda2dcc65d0b7128de62980a7198128d6165818a946708ec0a94a3181d60244017497d88c2090c4be4a2f82e21da218dc31b1ef920b64168364945b091405d49678442259a50dc09d0006286a513c1a1143d28962358fe0943f0b840ce4a1b852a0ac61588030942b00145084a1388d60da2508c09d141614fc0444a0b800a282a416c82d0b29259e00180050496259a506c1a1029d282e04e90110112281e196813493fb072c0a749fb899a40924fbc4dd204927be07c84c9006127ae25c848093d301a4036852320f9278e29d860a87b700ec1ed835d081a0ec24efc3b5076214e428a84fa93bb10441ed41438286051c03449db84ca09a417082a3013d2756055826493a30c9c00f435b86b601ba4e6c2cb019a089a4e2c2cb008d0f9618f826687b70f6c1f249c18c5e) (q (ReplayFast.packedGroup 6 0xd246a341b587920c5408890b7002a044418a83c90db600145a18713079204445428457036a000c0028313014e1b8462189b7079e214453b43138792044418a86db168606d421c858706be2b3465041b5822242c418a83c9216e1b6c2c3800303da3ffc561811b002a0ae40d0909d1686058c11d81b5062628dc32e882b0b1616ca0dac00302c609640da8cbaa16f327485a8491017e10e436d83490886115c23084cd000600140568c9119360ecc1db86e0a16b32340538c40a1630f2464c80150e5731440538cbe8cdf1cac33781f0a10b001420988e5076a2d3e1db87b5899a19ae3da836487930c540888003000a0f24335846314da1b340ea86a5088213341b483b707662d3c13b89bd10e61b5415c8f4117be3cf435f886e969f2a045e588511d712d2684483688cd7044433583150db6000c35283c9000a2d24439882319522d3c6524b4982220c5436d80030d4a10e46488c8b161a161c5144b0d843a02b2585c1a1169119ae1e483150cd63262514c35f144d19ae00180050d4a21cc65643c9843a0c540888439000a28a423186cd015a02fc575843f088212b429384cd09a6125c1b4866b076e0f241d98b0d16161862514c315000633fc3528111062a1b6c0028ce114521c4e3898440945304442308111062a1b6c6708439210a32bc0da8f50929f00144a78e9692f334740538e04879b118c00286cd08820d24266897920f50c568588111062a118c0028aeb0d9a10fc2208385095a122c29384cd06d20e0c1db83c9079a10041d98e231c3616f42d8865f145142ce70080a71a3142c6088831508c61b34374509b899a104c1ac46e9800a11042668369076e0ecc70f431598b2044418a8c6f216642c483786e909220edc84d8442a16742c463183bf0dd341bc248843f08ae118437450b180060014857c87318b51ba600a8003191a1b8464d4315822231ac18a8003000a317462d8c6703da16f4836840111ca0ed41db84cd0dd21ed622183850f690c560888439062a2d5c248844318c631740d784db18e11b3e30286ce96af005464e4315822231ac001906f18ba316c6318c6703da1c1c56183bf074a16f435d818d0802100c0d084db0b661ba40b18385071208ec1c1882309162d5c18a843ea15b137c84642ef899a0bba855c63d0be142a64a285f0a14f16f437450a19a3e029c703509d98ae029c662509b899a25a24bbc8f5082625dc472507b9bf2029c6884b43996e029c62446e184b22474370816295f311841a4411182222be474d8ef916863f6c0018005002a2ad43e0887320d125962f789650bd519362f785eb0c9a1202785c01515a12d161668de095f3112c0888af91bae2d0e00a8ae695f302ac05481110006001457c8b45077e0e8c1b283a508020e1426684e116860e0c24f8f0b1ad200547674f0b8d4a3c2c6a188731aad3c2e00a86951e163af415c852a968b2d146c34b439b4200547844af9815204445a18d2c90ef005477e4111822221dc83d90a715f240fe81f8aae95f3000c00286a5192633b44398ca690ef044484d8af9214e02ac0548003000a21dc5848c4518aa1a944398c4290ef02ac78680a9000a005464e827910ae21dc84e509b822241ec054800321360efc85090a79f0a2b42850c3a3074a100426684e1213a42842de86e90b220e1431e8383093e18e4852c63321470c942b450a198a2427e00a8c98a13b327c00a8c56a1372aec624507b82222be656c8a15802a31ca088ca15022127ce13b8f4a836b16f4001841311ca0edc1b283690bee16441c28457034218f41c188b520f504460da89f302222be4590425d84ba058a088c11100063bac77e83bf0d5216f42fb845708d616440d0909b1dfd044684c8003002a2b7c15083bf0d5216f408885f708ae164471681a1213718f40af85e902de18142c05099802a2a7a84bcf6b07de3dfa0dac1b5142b27cc2c38005082623d447283b5076e14541b28385070614e450a849d01ba0d7421988f2942b14e428a835f094e15b450a83fea10b161c002835f082623d44728a2706b221441db851506ca0ffc1c290738ac215b4820c4a707052b360568a27800a104c47a88e506b2214428a83ff085e10cc1c180dd11e528162f885e911630abc43641b593e606d445883bf06be0e942708acd014e41045028a27002a3c0478181af1d75289e6cd8d9d035e3552502c0a7000a0d7c50280151dfa3c0c51385f6940b161c50285c50b7a4212820cd2b15f3005472c4acd8b0e02b473b8acd1efa3e047c180bf0b7a06bc8428f2091633dac77580a70c8b00546c24469800600140e188b102c608b412a8919032d06d64f98003000a06d474f8efd1fd241844398f46836b087405680bf0b7a119c57c83bf07de1aa42fb83650b221c1c1d28469070e19cc17c840509c2191438c87210e46005c33686fb20c204fc09d833d009e06d257cc5bd00063a343528f3515f2161c002835f20e6214460883f914d60f3c82049f3889627ca73cc0151d8127ce4f980ab015239e441f85c49cf327cc0548e79054200546ed5093802a362a73cc003000a39e46d68d311a8e1a944398d5a9cf3423c13c86d5044608ec73c83bf0d520e8c1b2801508ae10041c28e5f1e2622cc1c1886d0bdd423e00a8f1493e727cc225c005082623941da83b708963e1e1b2838507052d3e11d816315f7) (ReplayFast.packedGroup 6 0x185247fc005192e112c47f8990913303b4001856b11322cec26e86a50db21a2c1d383b70782122c2008383148a2d8a59dc00318de317462d8c6b1657208c3588ac295bf000c00290af18dd22660018c630d4a32922b5c00318d21a94655414386be000c002844b038a15ac2b9814311312ad612089ae95032cac2258f4c948f2a042258e56948b000c00281d712aa00a403649dd86060b9a4c0c3c10749230611d8a470bdd21de37384968d7f1a947a6444b800600140e288c0879b137477b43c987822e2a18dc4c309010c567c080a71b3509ee6a080a71d9904466c780a71ee903b6076844b04f503b613d80ab087227741e6831501da0c6c1e4801516622cd435489ab02222cda1e4c0ab0b0e0d7c76583bf201a0d945e383851f110c6e13d80ab0872277441f831a84f70f2400a83c9017e03b418a827b159e3be482c841314a62f321e4c0ed062a09ec1e48acf13ba2ad44d58877014e3b3435f8b3690ef35046cc86bf82e22d2c5a443c984f6277418a86bf014e0f2443b8315002a40fc78a46bf959e3df21e4cacf0b8909ee07686bf014e09ec1e480150b0e0d7c77c8eeb20b20efc5e68ff306c90f2600a83c88d7f03b452289dd062a1afc7668f6b1ef2425c08886a88d7f03b44ee83cd062a1b6c2318ecb1eda0da40b89059076e05445068bf084f703b4522827b13ba0f3418a80ad16761afc2888d930d5226ac0888d988d7f03b41e683150db6118c0ea8981088236346c383691b22133482c83b705c21afc4378b84948b2b7c00a89dd079a20ac36d8f7d014e365a13dc9dd079a03b413d80a7148a31fc7868015206d40fe2318348a06f0f2475d4f0d81da0f344ee827b014e291463f8ac707923be481b8eea87930f3418a86db079131fe59d8ac71aa61b6c6aa4b3b936e1b6c6a04a4581da0f344ee827b014e291400a8adf879a3bf436d8ef0948b356c6cf9037105509ee05680bf148a09ec78f86db1e4109ee0d6818b158609ec81b89b6948b20ac36d8f7c93e700546aa49dd862a03b4120882d13ba02a421c80ed079a0c544e28241044629244f9817104ea41a24f9cd3904f23b124eec0ed062a090441689dc85df118c22082ef06d1277618a83cd01da09044e2897d843a02b405f8223044a25f44f9906492fb118c5228440905b001448843cd879a20b421c80ab13b920b61e68adf209e2a7a1e6c3cd062a03b4120897d015226bc416497d81da0c5412083cd15be26bc1208b3b0dee088a416cc7f1472342a1e6c3cd087202ac4ee83cd015210e418a80ed048225f44168a0f044520b66848d1d1a2220b4573497d862a03b463f897c941f09e45074c7f848228e411182751b9925f61e680a90872342c4be8d10935f05544d7822496770a846ea8ac71bd12b7e1e68315159f118c5ac43cd862a03b41e68e191c563754354846b1c5a044471346f784ea09e478043cd8dee0c542318acf0d520f347114acf862a118c0768369076e0f3c1df82410006001405e81550446042c0d0827500de2f2a37bc31501da1bdc56f86a905423754573846b022238b24bec3bf01da2cec57346f7862a25f437b80ed062a2b3600289128def0c5437b897d8d9a41ea3dacde3014e342a37bc31508c603b412086a90dee379a18ac3150f6a02ac21c8f0d155d1ed618a903f12fa1ed4566897d01da00546458acf19291ed64728413076e1ed41ac4acf91ca0edc59d497d959a25f436d8aba959b25f436d831501da42d45a1872b16b22a140888a70958f06b45614a8b950a2d62543c4df142b0b4434949bf9942029c621497d98b60c54258c01520dd0c564be801501da25f418a8f85138a12c484f8005193a325434a844b057232440ce83bf109112c600a8c8a862b03b418a897d1f0a27144df8877096200540028eeb1e023be434a88e505720edc424819c89630efc1d186a9074a0d942028403002a13542588a8715163c0430c8715159d26fe00a8eba92fb0c540768ad1138a2c242df8b05129f2c544a1c171121f00144a1482d800a0efc4de890f105916fe67680a918a915fe0b8870c862b03b418a857f138a1b6c2df9085000a329466c8171128726f4367c2b9128605422dfc0ed0afe1b6c4be83150872087464c8c91192a42b482c8b5919362d2c64f8003000a05bc05689bf16c20f6c1cc80f5006515fe076897d18b631b46358c6702221aa45ac8c628a57088c3ff84570d9d0c56076897d1a0231bc64e86db19c203b467b8cff16b204460b88b4a81db15fc088831508c61b6c076852b129e2d6421f8e750922029c694452b8afe044418a84630db603b40ea894f142a16fc2318aeb16b210fc22089bd070a39a474c848b099a0ae41c184150a55285636d90610b7f2d6472b457f81da15fc50a906a8aff03b418a8111190e00146418c7f0b7a1b6c63d8c73137a208c15c82cf047632242bf8441099a0ed42df863a8aff115c2308c850bde17c4302863d0afe0d842c841b59986029c62a40ed862a04440da86db01da280e00a83c988c62d64189c3491de903b61898111036a118c18a86db14da0f240028acd087e2d64245836906ce0e141c1840101da2b1c0538d53140621445c24ac79e3e2fc4563885081db07b40768ac2959b2d644dbcd3f014e3b2a189c111036a118c18a86db07920c4c00a8b5910573dc4370c0a71b150c4e7698f15014e)))) (q (q (ReplayFast.packedGroup 6 0x23fc231838b0f6a42cc6e781ed0882133426d818d06d2428415c83a10b7218ea47fc873054223d64df872b20de13744e490b5146e07b41d28ac3076e068408d85a50c964272439c2a101da1bdc2318873014e345c567838b1b1121ce37b84631bfe2d64416c38b1edd1bde65e80a7189d0a8647f80150541133e0cd81f310f50a8637b84cf048220b415044cf91fe0a8437b84cf01da23d413b88730bf62c8411386d505720b3c75089991d4921ce07684cf054223d447f8003000a21cc74e48ff85421bdc56680ed099e23fc150c90f002a243c37b84cf05423d2c13b897d0d8239aa4bec90f099e0a846f480ed15aa25f437b431b8c960c6a4becf4b04ee414c4be89bd04760b3c540864b0be2255e2f588b312ad28a622b902e8543243c37b84cf14522c0c1504a29948e3f6a150c00320c228a45908b2b0541291e3e08ae69453000c75186a51c5d243e2678ebb0dee243c12089a71ba9277623586e2921f133c4878e59099e3aec4a7c0030d49243e2678dd490eb0f9c2d246f790ea005448784cf10ea253c0768f850dee3bec113822305720b3c1218f0313323bfa4a7c0ed099e21d4487801511fd243e43a84cf1f0a005475d814d1e0123fe5448efb0896396247acea31646112c7f14875899e2b442df887515b22c245829061129d21d626780ed15ae2b4400186a5162a17ee5868142899f23d443a8acd10ea17ec267890f04ee23fc36a85fb11ea21d423181d5099e25344f380ed1d2a3a4474c87791331253626e88f891ff17ec2678875121e09dc47f89438daa371a47fc4cf01da370c2fd8875121e118c47f8b591b7923fe22089bd099a136c47f490f88c637241c589e71d2d23d643a85fb099e23d41208823149205c471c90611ea123d607688f5121e118c830838b13ce39a2487c27708c6370c6db86d5088226f43728dc7099a23fe15c89251b9523d66e490611cdd21d62fd887511ea23fc076894304ee00144de8223121e0ae4167824302e2067c67a8cf1120e33e24a1c94318cd23fe2fd887511ea03b467e8cf702e20874002882d02a2090c0d08d01033a066c19081f310f6192c4ee48f5929a23fc47a4a27866215a247fc27701da23fc4de822320c205c4167823b048632ac0a88cb3195e0684325887b0be217ac1a88956929b23d48308cb091eb31bc62e8c6b18ce07b40b8881e90eb17ec267887501da31646438c81190642b4644894d18f6289c245841311ca23d41ac838309e60e641994a27a136110a4a6cc59190e42b464484dd137a27241d382b9190a10044838af090eb31d462c87ff8f82321a2fdc7ff0bf62b3443a45478c9629142a3863290eb1ffc23185fb099e03b46da8e631cba397c72d90ad1cca0e2c52388751cc2251612286e290eb0d7c002864b13320ae44a2831a8fff1ffc4a6469f800a104c472835907b221d4425869f011d26660028907033d25362fd84cf18e6327462d8c99192a42b45138c9b129a327a18dc5f10bd6266418d4217842e060a513c4611413090c371494d81da325c62d864b129a324420988e506b20f641f184f3188223d41ae849d0706131c26085e8929b1374220894d105917ee10e85fb017e02b2295c34904f2124429545fb899e28242fd8a270482269c4be4a2788c6110456784dd1cad17ee6ed8ddf1b6a375c2fd8acf1ba517ee120846306d21104575843f04460e842fd8a490af616c2504c4cf01da28246398c99193a325c62d8c8b059642b45ac901d08ae326c112823b0be2192c64f4a09800600146488c9918b6322c26e82cb074a0e9c2208981076e0ef42028459020e042451a818d021604ac0d0806f132515ae1db81a10b45133e5048015099e279c267856b161a03b464b4a09899e279c267856b161a03b41af8cfd18d228a48568a2701da0d7c0028a091b56214420988e506b2145427983ff0ada10bc8204a2981da28a46d24b0d91ea112a2b5c4cf13ce15aa522c64b214a24924f3c463169126461da84cd11f115ae26780ed0ad626440028413076a133452289e695bf127451e4a459322000c4e486a5088232c46568caf08ae208c856823b13ca32ca4f3cc6f18d2317413b86e50446272422089e718e128f61cc838293cf08ec636845713cb192c2f849918006322c3528c5a92af130c2b148998c960e14266848b0c6624941c18325113d133e26780bf16191ffe64e8c95092209e41a48e4504461ffc22b823b0c0a17bc64d46e989ba12ca2b9c3c117a1133e0768003000a1ba426781431f9a21cc77744cf8dd2226423180ed12ae050c1c584cf1c65050e002844b028615cc42544cf88c6000c002844115d610fc43984d7099e12b41c389e492af118c1c5846301da2bac21f838509160da41c183b707822642374c89908c603b40018aeb087e11041c284ad091613341b48383083e255c37486a512fa137c79c8f3f1d7209147a089bd1e7a0ae449246e98006388c6f386e91656374a4abc4010a0a0edc29380030d2e136c1e0899113ca208c11d824502c205bc4ab881f147623ac2cf89e7175928ee6f681ed1c79279e3258ba893cb125c3738a3d147618524c8cdd9172e075c4aa89570b4523fe64a8c6719ee1f04654489981da000c002889911fe33844398c9091ff2b7c001800509ba1b6434583a708820edc1de83c1077214bc22c88ff10e6125c37389e713ca) (ReplayFast.packedGroup 6 0x2ade109802c9563115c2f68a4a932f265c537c9f9143b005453749979b4a287454e89c30482292c00580a9000e385c1228ab71166058c0b0813d027604fc09c899700ae1d2c012877e80af0c2c02b8114932f02a409b832901be073c0e6845115162ac44cb845714da2a82722c13d027241543ce4e3d860e047250eca1d1c2f08ec6d2cadd1385287609d81390f8a0ae40818a1c9b2711dc2294cfb827a04ec09f81390efe00643a54793827a04ec3c887930c3a1e521f2c2a307c927461518a1f13a2412a67ac64b124a18d429e851309f124864908440990b3214678ccf109ba137c7cc4cf19f4a13847c64c859c2e382c26d8e0898ff31fc6e58dbf09b636f263fd05d09c2137c7464b599dde3b6c1e78bca879b0f347818dd509c23baa1e6c3cd09be136c6e943cd879a37825abc0ab08a52d56020819a89f713ec27f493b813e24ec3e24b4b9b92197c6e24b3b90323b747728465191d206659d881919252cee23584631dfd2c8e14082ad01c12c36053813489f713ec28a88a283cb084c03081e4961300148254af98382067254cc0871532022a21bc4370b952bc6292811c95b3223411b4ad58be217a426382af0ac52b3e2d1859f061a2aee28e836c951711e42284a898a2612e429c835c9137226c1bb462589b61892542c2a3055217aa44dc3791136114a4e6c2cf1d8d26fe29d835c91530ddc1ba84b9115125de1f083748a57118482243fd82fe0ff2095c5350255106e01f8976822719cc08941fd883607f2063c00d018d033606689bf0a5527163748f1a8a5700547768ef51c8a14ac779487388c63242408c64b0c65033600a80cd007e050c41680671cc5033640880cd105b104c01f8872819b3c24762902905963c5c4e689c51e360334788481188260d6426689e7102103363258227019a20b421f49cd939a078a428c03910a12a060058160935f090c4d74a779b9e029c6844a719a52029c73a4a47898a00ca51bc1c512fb192c2d0482d88ae42a23efc23b205d1db60d0872b8c96169237bc13b027a02e2367c2750dc916b62d685828d3f11fc3244611844a425431445b78572406a0dac56109f5050e21c81b513ce050a258c64b0b3d06d615085b702861f7c25886110d3e00540da469fa16a327c49a8c9c836b00140da906b213a1cac53884df02e21b3c3494611854216dc0a180ed0c220b8437b89991516005464e8af919351846150814301da1db430880150542050c076876d0c223b5c248869f0e0a3b5234fc0bf0b6e2664325869e8c232d6422b8a850c9617c42f482af0c2221b480b47df81da2c3437bd0210ded1db63b686f682870a840a185b70fbe118c416897d014e28dc231844109be36441a48fd2946f0a840a185b70fbe118c1c5882c9407197c312497d871607547bb482d854216dc0a187df08c620b4053897d1c460d24688497d92fa110400a84db1bc125f646290a0905b118c05680bf2142231483d47df81da1f7c501882d16863384671893589be12ca416c7df09ba20b400a81b5213a1cac34983a505720f040498a76905b42d4408c4b319391f7e6388c6f18b641bc63585fb892219720a1c5b7054203b41af8005126a17ec2318143105a029c50f82e120960684104897d03962664535848508c625345158a37002a361c5c281111b1a05c408686070fbe20441598182946f420c7794a2b96aa34a24bec38b12f920b60a18463105a28ac4a68e751ee63db45178eca94570014325894d1cea3db476581711455050e2318143105a029c4a6897da03e36222fdc9350b6e0a840768a030bf60b844cc897d146e11841c58aba92fb2d0c542838a8bf716dc07682a1126a280c2fd800512fa02fc8358b43216a29c41c58171150a192c515ca8102a125f607682a1126a280c523897d0c9628ac55e86e91f1525f607682a1140625f41db86d914552a060d084ce948f03b415089351406359426e838b074a2a141db864b12f9280e37b8a0319f924d62db82a101da001454080a7143e0b840d0893508c62a242fd8999148e33ec84181511bba05c471b4a899a2e0d24720493585c231bc8378c69133224d2540c5b7054203b400284b11bfe17ec6fe8dcf1b7205c43b481511c06068432584ce896312c462d4a479ffa420c68d4a3799be1ba46804a038dd2336a4bec5a50b3e0854457892320e6172a487c3b70b4916de2db897d140625f400280151922243c64e497d92fa26fe26e868b11f212445ab497d9f0a118c21f80150922377a49acaf918d9243e2098873926a12ca3b6c0151da10d6e3b683e703ae0d6c475482b8a86108232ec27d0ef916e626d88f88b6f21cc2dc882b014e16dc62189e71aa516de05382a112fa243c2db8b5908c62a1485a81ed15863ffc08d81a1057223d484e45b7968626dc23188f903da2b0c7ff843f06ce0da40ea84cd03420ae42458385076e364431d85a3070619742dd84010b6d25f683d8acf20dd243e3958acf1b1520ae2dc88730542243c4be8463159e11044158f1f1eda26dc08884cd09be2b0c7ff8f7703420ae447a86391ee618f430385dc92fb2b3c83d490f937e1cac8378b43216a07b456181a11ffe046c15c909d151623d632587b5924a18d443d8407868a101a2dcc873054216e405388f5129a118c3da90b31a122b0c0d08369076e0f040a78b7891ff096447545b98542)) (q (ReplayFast.packedGroup 6 0x164496811d04ce1e8c1d787a90a3e149415483a10be63914583404d805204f409f8139006e013402b872f00ea1e6c0c390510f3d015e02681a1006e00040148139054e015c0508075004a009c2ba8a8d0106045408b83070a3e05741b98085014a0d844188187104902964ce81ab149d021641a81871051020e41381871065018e0d681b11311015e01b813f0272015c546875880af04e409f804d005200dc08a83010eaa061c3a980830eb600fc06281170ebe147c28c875d13961d8421d83a115ed013601b813f027201348408750809b015c03b8037027a04e43cc8027151a04e409e8799007e00dc0008821009a018c06c838280c725fc50083c106ea27fa026c015009a263a02ec2a720fa15944e980f880b3018c45c4029805200f409d813d027e0164052872d010a017419480290ab20cf419a854f013a06dc06d807b026a1e3403c853f0a961e143c883590f2a16bc0c881f10f161ae41d0867d081106de02e85e500b20294014813b027a04fc396807b0c1a40c2052c05d005202940db811500f20c040cf41b7813a029601480a5001229aa052c059027a04fc014805d065202940be87430e66021409b802d000e0a9406d81350ac2152c2a4808b123207cc18082d9061e17443a486230b161d120bec3290a7e146409a83391cdd029602e832900b204dc8408009005a0a9455b408580ba0ca402c8029026e0294049819f033a08240e4826705520a8c0be8079125a04f409f87430e8e1cdc4b8811d0e7625a428f85250be61cfc04285d90e7a0e84583417d827a04ec09f80790e5902960148059027a04ec09f80a5039629ac396805d065200a405281c9031e016419e83350a9e04f409d87850bca01ec3c6860d000e036c117813505ce152c30d87950b5e19bc33240a5805201740cd81f300f2161c02c80290aa60cf419d8337027a04ec09b813f0e5a1ccc180857507ca0aa415287370e8e1cc40a581b70d6619b41a7872102fa1a1c2bc87490e8a14942cc8855107a047202ec059005204f409f81390e5e124c02e87d1014a04f402c813b02721dfc18081370aea0f9415482a50f5a1e5c0f2857d0af21e8445787aa83cb04f409c87ad0f3a161c2ab8553067607943d78e450d0e154430941e5827a04ec09c8af10efd029609e8059027204fc04e872e80bb04f402c813b02721dfc249830100ba149483e405d827a016409d81390efe124c18087af00ba029445c87a2814b01642498139027a04ec3bf8301027e1cbc09b80a50f32084c0f2857507ca22ca052c3b700b2124c09c813d0f5e017409d877f027e1cbc01481a10b1e066c03e88a30b362c0202ec13d027604e43bf8301027e1cbc09b805d014a018c030857507ca1e8c3cc82a50f3a05742c78797029629722cdc9a907822ba4006862d06f1162e2c58b408927275c249813f00b204e409e872f026e00a409d877f10fa067c10685570aa60cec19b8093033a1f3415482a3054a1eb43cb84af0c3627843d78e450da215f42bc87a10f5600744714493827e016409c813d0e5e04dc014813b0efe21f43cf85590aae0cf419d87b113ae161c049819d0f9a0c2c15482a50f5a1e5c4fc861f0a4a166c1b687ab0ba615e42e484930c25187e09c813d05520a8c3d78e450c3e17ac5a949f9827a04ec09c877f06162784496863693c304f409d81390efe0c2c57849d7827a04e402c8137005204ec3bf813f0e5e21f40ce87cd061607944cbc2a3116521f6193887c90d700f40cf47d989ba04123eac005046d1f46109820d03351f360cf819d041a0c2c1334059805201643e4c32910d603542af813480b30a9c02c84c501f203448188cfb0a3e0ce202cc0c5027e04e402c802100321d7c3ab813f02721d7467d800d00061f2428c845300e11f260008a6910a901c609f81390a4614643ac876106c210ec5704059827604e402c87d500e200f4153800701a203e42b2811680e304e402c813f0eba04ec3ea82a7007202940308575033901664cb8039000e03144cb803900b200ac4ad896f054e04ec09f813901a203e42b28071004a19fc3a5889520fa0c2c0cb407181f21594430895b027604e44f7807113aa1f243e887cd0fb11f462b28039112a01840ce47cd827604e43e787cd0fa217641b08aee8f9304ec09c8ec700ca1f643e387cd0f9217640a58a6480570a9c1bb8027005627bc4e9c0d1000d265e02c813b027e04e44cb895b13961d2c3e780250f8e40c406888610fb215f45718b3308d6275a4e5c0c5054e045c2b2851901f20344227499786ee0de41c28a8d0f9d256e4ad8ae113a611ac58e495b92b6272c2328aee92b7118423189e080b3016401e800701a221842f783090bd1016609b8059206108ae0dd817f02bd0166153800501a221842f7822b12b60a141f28327033d00a64cb8aa9143a27e470b84571e1200a406a89c308c62a84006837706f20e143e78523000e016408b4029932e2aa450e89f91c2e115c784813d027604dc4e18463154200341bb8379073a00a406f8a4b0f1e10ec3c8853f0665292e2919009022d00a609e813b027e04e43bf872f0a46018c4b880291c7a057c3cc87970f3a052c5254f09827a04ec09f81390006050c06d80d115421dfc39783790a463b1e031811695b3096456c4e6f81b6001a55bc30b04ce084455b4e178dee270a6d2c21302bd) (q (ReplayFast.packedGroup 6 0xcca14bc36b10dd04b6096829705f519961a7836b09e60eca030c07f098a26d4030465b879e06c42cb463781da401a316c2e10c4708dc3098238828b115c0a240df8006001406f45858c0e161230fc1ab0311184e1518801100a235400f460f84521fa20a0c1c5028206740cd8163116a082c2cd43c9877e0f22306c2a504cd17ce16e863b065608e22ecc241048a371a292cb990a4a2eb2103c4750ec907ee2cf89270b45008e0fd8023040d0316062871685ff0acc13341e185fe099c16f81e085f70bec32d45d1843222ba2e4c00306e916ce28e8b951b6e06c46e1458d850e163414644278a6a04a2103c427040d16ae24f80a9053614fc071459b85fa0c8413340df90ce24a415680de8b3311c4142458b87c20c1a2bcc1f7011d15d600a8d5e8ae324c473f8ea108d631f22acc24b16c914ae2958f2708ca328a2abca5b1e5d154e66f82411ee515466668a6719cd153e0d58bd08a8b00546ac45418a4a2ffc1658bac8a4b0b441668b9a8a47388471684db1c99147628e81b3035637b228ecba5035a2e62273c59f042a076a271cf3907823caa249ce8307823a42103c207013111a629f85450591113e2de85b2889711444f18454887711e41fe4409806e2eb21fec3fd08a103160628ad887fb031444d43e5818a22a202bc0c500ad0f6e06289d087ab03141f24079818a01e21e8c0c508950ebe062885086fb03142344373818a410a1b1c0c520750d7606283da86af03142a041d9818a07621a9c0c50d010d3e062892a868f031449e433d818a25620e6c0c503990cee06283fc839f03140e74337818a246219ac0c511190cce06288848653031445d4319818a230a187c0c5119d0c2e0628890860f0314466401f818a007a173c0c50ecd0b660628332855b031442742a7818a419a142c0c506b9099e0628266845f0f5c1178001076108be1c883d706e907f6062803f07062a241da41f1818a0f7c1bc837100020e4c1c8890912520d7428b859f0b4a079610a88ae836f0c9c046417d818a02a4006839509460e0c2968377053609bc2148471137d05ee1ef886700020dd20aec89d09ea00141da414787aa185a09bc4cd13010316062803d026d05161c285ec828307140af413786a6051c1ab814511ee0df447d41358486054a08ec2e1047103f6170809e81f309dc36a40df87be0dd206dc16f0ed103561e381b111dd0316062814702820d5c1a381f7011a00040a2837d005d03461ca8852818b051c0a08357068e240a052c51b0905021e46b8562810b09642f74083802605fc6d2803480ff016407c4079802640b4441816280eb14f416440718ac621b4261845080c70d8c46d8d930839018615689a480b312fc262845080af12e428e835c809b0c9c1908343068208e412f402d961a039409a40298c2e199c2734019805a0a9c0268018804b01cc0034019803200a40c2813b027e04e43a580a1004a0c9c0fb40258276006409c802d027e1d2c01287c7014602843e7802900ae04ec09c87cb0ab2155c19e833b0af601840bd81ed00b101862bd834f0e0607f42b887d30b561f6c195889e80b31b5c18c40578b961f5a026c32901aa0a32016c13b027a006409f872d02721dfc03d8073005a036c06f860e805b006409d813d02721dfc09f872d00f601e43c28073005200b43c181870f12013411780070bca1832026c13b027a006409c877f06520a1409d813d003204fc39681390efe01e43c28029005a1e0c0c38789030a0d2c4e3813b027a00641518787005a1e0c1528781029604fc39681390efe01e43c28029030e1e24039822f00ea001a016c13b027a04fc00c872d013a00a40c2802d06960182016c019027604f409c877f027e1cb403d878d00f21e140508329026e099c18682ff060a00b483c8b0d0a7e152c3ca87930c6e16bc5a6402d827604f400c81390efe0ca41424019805a0064026832901b6015a026c04d005a0c1c08a404d805a0454041806300b200b400c8329005204f409f8301061e41e406f808500e201fc0be8007001a002c19c851f089e0132042c01900f601cc307404d827a04fc3a187330e721d0439f8749009a10ec4ad8621124a2ca2041c02d0696045203ac00b148600544f640718e6a1ccc0c3873880c704dc014818500320ca40168059061601841858267042a2adc005885503be25c4292859e80c30d444cb81da80bb10c41fb405980320ca406a802d00af04d42ae8116809b018c52e81ab135100b600c87c900120064194809d006e00b4152800701b60a32015c43307ed006609f8139009a00ac02b8019001202743a8830b00b90066026802b00ae0a9c09f8139022a045c18585650ea203e400c89d280af00ac09e813f02721cbc3cc8061210100ae0d0802b060e41f408a8523029d00ae0d0804d027a04fc09c8057001202740a7872f010e001c29182a701a2202c430907d13de1d74187867f0be602ac015895a80af045c28f856500ae0a9c026813f027203144e580f901a201643ae875f000e003401080710ead016600c800680af0134014813d027e04e4397879d014241443cf81870f360c9c03e8057022e147c29187a70f4604e409e830f0f5e163c07e87190e42195c33c8117076e04e409e830f0f5e1e942ac85530a9e14641d787a9074218844e784e308c60f4202bc139027a1e9409f872f026e) (ReplayFast.packedGroup 6 0x167449944958a5e12b424a473f854a0aac4d2473d8be2169422b822080d72164035473b8c0e17fa39cc3c7151d1cde11c8639046e0c2415182668e6b0a0411a47338006013c51880b88b1f18f4843449ba106126c2c786d88e5b00546ca4725802a2d0a390c01521651c7e00a8d868d0b00542e04681802a35aa33ec67d1f0613847b5467d89ba137c7bb464182e2349a2fac1a10de917562328f948ba3005459645a1802a2cba2c4c1b10de915666bf80a71ec9150678e80a71aa102f649080bc8667000c00288a084eb09d4199453d876e1b62298c1fd0e3514960a18ad28a1f13a4142450b88ae00b429544cf8bd617c42618660899714cc7a644c78a8214945ed82cf17d904ee09d850d0c290826104820d13d112d601b819f038e0cda254ccf500590be62e982f8816312a4058442b807610aa0fec41303f912a605f8a0e85cb0b94350439d801a0e72236c0a7164508ae005822a886f0b5457c4429860619f2212c5171381101e2a58a268033006455443f7807a133a1f3c85307e2075c4aa85d10b450eae0058192866709e4773433183ea067a191c4bd05090c760d58ac2862300546ad430584ee09e46a342f98d0e11942358f5c85ef06c4561421b843610da171c01517210ad639686810ab22eca153c34d03ed0a4e1888292853b082c0fb425f8a1e19dc2c482138baa191a058cd0904ee347204bc8770c2900b601680b113ca192c2f482af012d07e62a190a283b720442a18a4483b318e429e863482bb10a419982a7102104f630787e9063e0a1a058c64b0b3e279401683050bd20abc2b18ad50abe02c409e815d03b607640fc8a27011907e61098267007e0cc404741db93ca192c2f482af0162158c2af90a30c96167c01689e5123a17a445882af016204f42b1855f0aca0c1431c81f907ce200420381da83f325bc27c415d8c962b544f285e911620abc2b1859f02ba18e41d481d912de0a720ecc9e5005a0c1432585e9055e07e414f81d704bd0576058864b0bd2279415785630abe428a058c64b0bd2279415785630ada159456a88b10b3e00b431a881103b202c41d4813f12be0fda058c64b0bd200b456a82b50162084410980348163279432585e9055e00b42cf88b10ac618d44088ad503b20ad4182826707aa0b7c19182dd01ce076c0fc815b053e0574058429f8aca15b41fb429d8c7218d429e84f90aca158a114c2150b95086628a84f90ac20fda0ecc30503ae076416e825e827b0cbc00f4097842a172c2b68562808b145429c8284805b279432585e9055e158c395804513ca192c31a82fd0b4210c40168005045a0b8a016c64b0bd2131c26580450c6a16844f2802d05ba095c10c821b006900b6325872b008a20444f2863505fa00b404b8001027907e62f6825e827b1cac32585a108620b8a04bc55f0a2a10e41d584f8808b192c2f484b50e56192c2d084310a622912016c64b0f6a279417e864b0bd21684022848b0e5610c415787330a2a025c4b78229045a0b74133820f043604f4016808d027f145429d905e827b132c43080e90a7e0a1204bc72b13ca192c2f485a105fa0abc04b825e816302b41d540978862172c10c815f00020b8a022c64b0bd22794157856313ca192c2f487330c9617a425e84c7099612a439585150b4210c42c385d30c3612d431a88950b9607e410c820f043604fc285809711161efc42f877510260a7402282f70162216a04bc6730c821c7c39087250cd21a1423680970f1e1f943f087ed027a0be414e824f063a205204bc0b10f721ecc3a08045084a025a09fc949027e252c443885d114a1ef4407867305f20a7418e85f5053d1cce15785630abe2912285c50d0a16204a171c5cb068a212c17144b5896a23d2298c55f0a611cc629d84ed081a0a121cec39d0bda1314017472f81fa0f6c4c6425784a6095c133402d8a7e00b2396c21d0d0209141218b5e8deb0f1c2fb45918b7a16421adc03b001e0d6a194c09306521bd238cc2df04cd1abe2bd86ae8d8f1b1c1a783788e1700dc04e8a988e070b843ea904a83cb192c1ba872b03ca167a36bc089140e022a368c005000210ea359c6b318a635fc2318d988d671acc625846b1aed1ae66998d25048a30fa359c46508c2311a324c50b0c9119c6000802e827f04fc09d874c8a63158c1a885ca856b132c15a8562851319c418e85310511155e00a8d2c8a5714ac2ab8f488d0f32e4660846119691a065df870b17f519fe5ef8c15035a2eda33ec62f11b519e616c84f3032119be12586e28ccb103c1c8838287af0f5c142442b80aa25dc4b9842b0cc9155626185550cc208d2336c47908a508be206822e86af00fc1ab4549893e14b623a82848937119412585e287d702a424d80f501c9038609d81390fb1009601d858a803329bc3368aa10032029c4e18a9d072a2b7437b8241156100661f5866d1542006400680e1004a031a1f5c52d01ae12943368aa1027604fc09c800d072a059438d83e50a360fac21981170e9514b63368aa1003200341ca80f501d20e0c2a4852d12a61c6c28d82848cdb270c23186f68cb314e427e42eb81560312169c11f091603a2090c03f02410a4e175821f0526196416944c9899213142b6856506ee0fda333c267039e22b40b1435d80760d721eac2fd07a9125630a86e709290cce29d842905090bee1058351068a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf045094835a0122de2419c2a11bf520c60b6815103ce06848154829807a0f6a3b5c3c10ed5209e00a8d0a90430efc41048258476267a1edc2e107b608da410c369074a204e22b84cd16ad203e6f580951c651fb66ff80951bc51fa68048b9a8fcb37f44ca8e368fc3061c0b647d78fae36da3edc0151a291f666f889951bc51f5e04a8dc28fab03b413147d39046052c40f47d1802a345a3e6c45700591eae1b384571182054a313c237046a133c15c863d0c4d1e560e083368e9b003401980f50eb91ac63588dd31c461d346fc871b02ca146c1ca8c6301f2388423d87ab0d621e543e5c71b08ae10fa3d3c56d07f51d363d386b10e9a00343ca8439014e1efe80780c5010300341ca871b0eba127426283830102038a3a6cdbd1c36388c3ca8c630f7e1d3471047bf8d620e543ca87bd8e36115c23e87b588f610fc3d5c48b0f5d1e8e3aa819e85ab0cf416d82d48d63374c70486b10f56388c6fc87a30f9a38823d1c7950286388c13b891b1bce387c37287a3158638944de81a1057223d23d5cdbd1ba61ac46fc87bd1c351ac66e987ab0f6a38247108e230f2a050c0058e1b08c2246c6f38e1f15861ac437147b58f56388471187951c1236f470d84610f691eae3ca8e0902861eac6de87b9801603123d5c7b91c12374c3d58e1a8f731e54704846318c51eae0b88795028600546889009173e1fd411d8235046e0a0c14086a314da379c70e833d05a9194e17084a88853096438b87c5099e0c7c214862f0ca625b41744453940a114c01687aa8f2b1e547048e1b1c32374c3dc8e2318c61efc71087cb1b7a1f4407c8df88fa3004c4b787a90f9f115c11d86e28f9705c43378a4908ae25bc6fc47bf9c321e5470487b388f21c6a3cac7b31c32374c3df87951c421f2c6fc8e230f9b03e463147cb86be02ac4b7800b10821f264d984c10f631e7c03bc07707051e563ca80a905361144289845708e61ec23e3c98707051efe6e987b91c311ece70d8dbd0f6637e46e987bd82e2292463147b989461e523d9ce19015636f470d8dd31c46005468884a308a2115c3d98e210f6b19bc63147b381561144239847708ae1ec61b383850f5f0d8c1c147ad88ae261a244c4890c151eae28b84fc8f53269419a87c48f4f1e546e947a581da001a3d1ce1d03da002c31b8975173d1e862758d9285630ac4017479f898a13040174539979e2f2c0a28bd681bb022436b80dd000d0c8e29c83228f3b090464e479b802a36023ccced7002a35c23cbc0151a251e5600a8d108f270b2c5a2479183422b0a3c7c14301da0a847bd452d838a229a074c4450a2641340744435994e0a6c621442d88c21782190c0a909460e0c14d83910a7e14b422842a786420a9c174417b885a10d40bd406f802201ba1b8c2cf0449081e1b882068f17248c0bd85c68f1302a481c44bb898212ec4b747818aba157c24145e991460ab44b4437188e20e4c1b84207845e1e042878411040d16666c78d870c0e3632226c51b0b310c26173844c855f0c242b1834b055e2342184c5ef061217a23c3c2b910021d9a206c0ab0c450c26184841c86f71e1c24f849907ae10341bd854906e11e1e24f849907ae1e06117850f0759170e2e18c2103563a722e1c1b10f022ee2108c2110b851dbe00788e68e8704843a188f28a4314846c64633801a12ec25c8376873700341cd80a3005d14866c4863f1b21033e50285210a2e033a0fcc63903f218ca20dc22f083614c2215c1df1266067a1eec01108550f5e1ee83d68e632c0c66b442391461cc44b443e996d22edc6098c1b0cde3062103c2070509097e1f4839b159508fe4728515024105163c38145179a1e245e38bd50c0e263c3b7878b087e1b8c2ee848b091a123c11d823f205a05bc2c28581070a108c1c1825f127d1e2e3c38145179a115c44983b70db22e5a3b7cbd50f0e05145e68789178e004c462876f08ae05bc2f683850b091e263c38145179a004c5ea878b09222df405380070f1e09c23c3cbd50f0e1e245e68b970f1f27dc5b0478b8d162e5a3c3cbc717aa2ebc12187858e521b8a3b7c16102be1e140d08bd1038a1dbc5e2414597aa1e245e3878716c240b4122816f0dc605142c2478981561e2400983fd16c2115c3c586e28f1302ac5d787890cde2d823c6c47900591e2e11d824b134a1f145d780130669128614282e70942115207ec26513b603f41a5830902791e1e5ea878717a21e143c5478797aa08ec5b087870f172f5411d89d50dc61e2622b800d07f91e1e00986e308ae0ff45cb80ab07a22f1c52c8bc48f0b08ec3c28bc900261b8c22b85ed070a224c1db90a717a51e16371846b16c11e0e08780c700f2085a17ec23905fa08d23c0c1b3035a2f823bfc1b11469143e277850e8eeb0f8c1ec82848ecf28fc3b2c76505a20b346fb4765a0ae37922a8c5510eca3e742328fb08ecb118c5124761836206b45da475f99da06bc673475d86ee02941ba42ff84220bfa3adc0a70c591d660538757802a2e0a1abc0ab06ad1d560f981f5003e166c453475384ce0cdc01e80a115311d4632f844e8e9b1194337474b846e08e449d82a3068209a216ac2d5007a06fc1334749802a2e2a33ac0151711191e2f085dd05ea191a339c6730cea17723a3c00911cd146608b85191b251d1611d87e30c1d011625f80448e8710cc0224741861a) (ReplayFast.packedGroup 6 0x36e22b8348819f033c10e80b11bbe375406d81451052373206dc0cf016237546ef821d01b6051653b8143069203f63948dd081b7033c6ef86b1012a37646eb8db51bb6285c0588dd501fa05bc06d8ddd028a374438d839508ae1d341a48d08828b05e40bb8461123e20dc382836907120e1c4e4814b049215ec1de83a103120a242d840fd9bae377c3518b9701fa37742c283c3070a16ec4298dd102a211842b5836881fb17646e8801107e2079206dc0cf1b6a05bc6ef86b1012a376405884a90bb2192c01682dd1ba2155412685eb0142095a067c0fd014e001406780db043a098c390814510f9098e0b882018e1a287a0a2c01501621ac44bc8d0b118207b410084a881fb033c06d817101fa0c8413181451bdd0c8617082b1946608da131c01502e2098c6f8876918b9098e0b881ed152206340b68835057209ac34d40fd819e036c05880fd0d61051654888ac81fb05c407e815102a608ec11b823505c209ac267816d0c9628ec28e88bb0d9a405444240fd82e203f480a800d20622d743518c5c81fb03f41708895046d03f644685d91141036e10e86850d62033c0588e2701fa383471c81451c6e1c6c1ca8457069234543a680db18cd05163588e39028a20a44074145819e1ac40588e2701fa3834325802d0aaa17ac00a860f1a2a03a44088a450a8e0e542a1838281fb050c07e8e3708c20da41e0886681fb050c2ec8e330d9a319a067c21d019e00547fe40cf8d6237146e48dc1016220a43eb8db703da00540c68d0705721a6c11b84a911a102c635880cf01fa051442a80b0828b03f43588859042e374207ec0cf11b603f40a280cf04c61ac41c8801506420ac423680a910ed11b60b88153116229241218c6c8723217c70242b1828a033c07e826302e210e400a8321109e0ac2190c8e31bee1d9c4de42b1828a033c07e8171002a098c3d58385056234345248c3c8563128c225838284c7098c10bc0ab02fa1c6c1ca800d08e20184158810f0e7e085a131c0ab028a033c0b88263111a20c41358a331349098e07e86b101561dac00a8835094625bc22587ad0705033e3588539015603f46e58dc9028a36d46e28b4b04c636ec0678dc70c0e1cec2fe826b04fa122c4d282fd1a0e25bc225826908da11c4190426389421ac20a2cdd7028a38340be87da828b37043588dd70872098c3ed80a90d921f4207ec6b1028a16cc1c8885101fa02c66e88dcf18b60904111817d016103f607e8dd090a3214442d876b0d922e5a428c72f015600e442843918d62051443085b307222244471c17111c620c413b80b102fa3852471cdf70f66220a448c1710872224484c8a491e15224645881710ed61fd45248151002a090c61e81a10536128c22884570d520da41db8adb0b4a1cac212889091631dac3f448618d6205142d98e391bae21847068c6701fa19b63368dfc90c31f6c05490090fa31dac5d145b3872214e66dc8dc91b6a09dc29c8dbb18b21ecc4a145398872128400a8b20894340243b58b94872302ac4144215815212820a2c6b10b660854458853911c60e446e78dd11bbe025462d8dd904821e344a880d102890e4621c83910152218404a80150fa22bd43c68876872305c435188ed1492005461e829b094613342758451074e10041c184c109420e4463048ed9bee40545cd48b18a7223b4458885590aa216e0548dcf0162216a458c43911de02a400a87f511623432477c1710d461fa45248015187a1f1e14d84a3099a11441d3845708021f1a476c53911c7378c6e681711492317229cc43904c737ac6eb8e35002a2b0c57381ab10cd085605585b30d6208546e68ddf1bae21646e88c5b0f66377412586e312a2115c29c801107f9085635882630b65027e055864b005a115c2aa85eb0c1e0da404f83b705ba1cac2cf821504ad098e0558263111a236e3d9817d10f922366f28e0d02e21a8c446426381561dac13185d910ce05c43fa8151002a08ec0d088350f8a0a6c2668425121e0e922ecc64b005a115c2aa83690bd60edc11d88ed0e5516ce35885b31b7236dc6e48db51b8a1f5c13b81ed158606340d082b9044623d42ec8c588b6736d42d986b091ab02ac325802d0aaa17ac3078201013d16ce6e08dc91b6e37140f685b3031a2b0c15c81a1013e1f1447a88d18e8a371a414c82902391b4601e82d50f461f1207ec72f131a1b4407e48cfa0122eaa466d0091741230e13586009183345c04a8d0a917737a471781af1c511fb63f68e04917312a415c876c9163090456846c980721b22149c21f1446288414948ada0122e9a454c1ab031620940aa48a589b623e462d43db87b604722d9cdb71b8607b456186bb03422c5c2d948a198ba31ac5638c68913f257423d8a1a913b37047198deb158e38d244dcdff12021fa244ac23b0fea319a448c093175122368048b9c911740245d6426381561dac131900917491db6016845706d20edc3b6818a910f38dc7018171149231b2442cde5158e3842375c9410dd62312441cdfd1c0628bc62f487d802a21de68a8d1b145e30f2067c0ab019d19b613b86c08cb309ac39d40cf88f22a2c33680cf0cb121b64298b9a90cf40245d148619c5e02ac0548c6f1c0a02c4360485f82e221765248c6e90b71b0462d48598156215680488518ed62e5a427ca9f14922b42425c039131506660d08198907b)) (q (ReplayFast.packedGroup 6 0xb42b84033807e00c40198e7708260c2c739899118ed00ce01882b7006608361858e7e80670d7415b803f00622394209823f0242150c279803306160484266820d18f2409474342b786ba00fc01888e5082608fc090854309e600cc47283b706be08342b88368853b0edc7c3420d824213cc11f88e50c5a00fc14e820d07fd09961eb8422830702743cf40f794a6402206bc50b195501160b8890080630d7420d85230082011421c88e5082608fc09084cd00361dd4142867908660e0c479808b0dae047c06b81f3006a060c1a58933100a0ae4084401b8082150c185823f08262394291856d07320ffc0fe8383112e00b424e84bf097a1b5c1458539015a099445e801b056d00be017803101ee0bec0c142b185720ac220dc35d08790c2e09084f30826239420d830b070510f6022803f11ca104c11f8121099a13cc14e828507320e0c0fe848b083612741ff802d002a10e4359843c8a63192c39e43a9863a33ca106c20d0aba13b4522420d8c9600b424089eb0ada157c1cc8a4507060ea439582290b3d011615d803f041a14c42a1856b11ca05c40228c230d463d1a022c12109e608fc209829d050a0e641c1849d13e6005456181ab170d00ce00180a70dae10cc14280a107320e0c022803303060d0c58685788ad7307c7eb831d1e85150e19088e48a630834191c32302410e46135816c8647104c0048747201e2842106c03f06ba23941c8832308da05c409084f3047e104c14e828507320e0c24e820d0f820f8e5248ca6853b104c1cb8433070623cc36b808b01ae04bc14e803486470e4427a852305560c8c117830b0a610c8e0b88a4919910aae291835f0542001c15583d907c6225c3ba8399082604840fe8383005a127425f832304ca0a2c36b801b056e14e63a983371631148e20884f306b10aae209823f02420ffc279843301161b5c2b681f3047e0ffc21988f3024213cc209817105b20e0c06b803503060aac159834b0c9a24cc40282b90a46292467345239202407461244f59fb609dc3608ce487233de45f9817112023dec00a84130242359c2798adf0ee90d761c8835c88db3f6c3e08f4287433e8c3e08f268723157c3a3839908262134505432185c2287c825874112090746325872b0b3e074449142bb89ea0482106c0151b3505de35880b1019e03f47158dc51c9238d400a8177128222b41db83c102ca38420bbc391216503f635880fd02ee033c0588de1079a0e9445283b702ca37420bbc0fd0d6202c406784ff02ee08347278e3909b60aec0a188c50e52385215dc2bb1be600f40038009001a2eac4c08e14857705c435188ce841b08340b8801505760c840028143074216cc32385ba864305c4190846d09b61a4c28ec2b9090f1c34453446d9c0e2924638432182e20ac415c8321085b136c3494321890e222c48081531c8608ec39a82d4857705c400a8321074215ac38d8457118a37d415d8e068743050c001821d21421bac597432182e20c84524876902a608ec1d0851d1bc50e8611b823504d60c7c0b682e903da0c0c2678df0864331c426d869314060ae431e82b1118a115c38d876508c21fd44a38886856305c4158420d9c76136c63385fb1a2a083401e866d201e2314231800d1c19083668a8e3b0cbe37ac0f6818d05720b346fe85c1047208dc1408283095e22ac0fb801f041a083c447877712d606b40d585ce82ef03f435880cf1b963164462845708c61c6c6dd40fd8162389c6df8dd5002a344c07e80a70a8503f60588dbf1c4e37540b886b1019e38c4717865f01fa0e8401e8007119a00340a98c651c1608ec12589810c4e148a07ec5391bd1033e06780fd02ee38d2149c02d1bb905de700846d1bb503f60bb829301fa00140678dcf085a05dc0678dcf1bbe03f40588dd50286374435882931bae000c6e680951bb20c8437682b9099a18e4254863d1bba090c2ef42939b6a05de35880fd019e02c40bb829302e200142a181430af616cc2dd8a4918de191e4de897b103d16ee38d839508ae10fc24583830cca220c20a834e8b6705c46fb883104ee38522bdc1710ad615ec5248c5d03da2b0c3e9885e8af705c46f183950d4621b43f6456b828637dc6f281ed15861f4c70a454382e20e82149c0cf1bfa0a4c0bbc0fd016236fc0a18dbb019e36e40028dc902ee1c6c1ca8457137a110421f82b9099a122c0cf863b11a60e0a250c4a5070503f607e84a11bb514e635188cc8a3b1a8c3f444a181fa033c70080fd1c6a11b66e2839182e2292463542498c0e191a07ec0cf049203f41c88dcf007a10b64898c5a872303f412480cf072205c4216885d1c0910b60b8842d033326f440f82b903ce06640a8442d82e2226c0a881a111060f0e32583f6874337ec5248c64872309240678dfd052738e413b82230482319a07ec2490d62033c05882931b9e377c6eb8dd51b9a02546ec8321057212a46ee82430c0e10b407e86e2864340740c58ddd034206ac3b6872b172e0fc46e842938492033c30d832102e20e440f6818d158605b40d1829302a50e460b880b11bc637cc4de87d9057212a40a890090a390c8606780b11bfa38e444e82770fca089c144c2b90951092635880b11b7e36d46e48177201240c45ca800d18b236ec0bcc463204505de0678db904ee02c435887d7044e0ae42548dc701f231620a2c1ab0d89) (ReplayFast.packedGroup 6 0xe540b287d70642019401742898036035c0df87250286005459682b50512029c3708ac302ca06b40d58d8907e22e12144c143165a05c421c81110e36115c0618f710cde3dbc7ff82891ee50ad678f80a71aa506fe06b801b1eda029c38f40d781ae00cc01e8aac806700cc00d879701ad00ce01981bf02e2006c06782b505963ffc25fca91106506fe019900902d22db40b38ca881af06fc06b8033003612fc00a853102e229246234531a01200f4298891316cd14c60b8803d087224044898579199a090c0728cd0897f035c0df803319960dbe01e8912837f00cc0df836f02e205a400d9009097e15e411d824302a2068429886db019d12fe42781be86df00cc0df8169109e0b7a0dfc01b037e00cc6638b031f1d06fe804836f0066006c0df80d706de00cc21c8b03002a006c0b8821d189233745a38cdb02a6090c072855286df006c074801b15fa2bfc019861b19b20904231902f0add035e01980d706de05c425f8a490ec912fe1b7817101ae00cc25f8579018605a411d824301f640240d0853196e614c45b744bf81ae00cc0b4875286df00cc06b816905bf40245b641bf96062da206bc03305be035c019816702e2292465140d7806606fc16f83c10d96059c65683c10d9610e45a380d706d10b7e0b38169195106fe0df8a91037e05c4019801b056b292465241bf80363cdc00d871881d340246094033802a00cc01e8aad006620a407483e9037e0ad400d882908721b2425f8bfd16ca1b342318bf70cde03945fd42b5905221720dfc82900361dda074c829003603a46b28d6307821b2c62240e9803620a415a80e902e220a421c801b109e32d44808f6101ca1da47b240e990523dc47ad843901d22d1c7b740e990523dd47ad818501ca167c343866f1ee5039601e802d0c9612a416f81bf01e62a1407280e903f10ad67b6884d1ebd00ce019801b0cda216c33f901502ce2ff45fa809502e22fdc0a8815303420ad4016864b0e5625f443d836f06d62ce233fd0150cfe2fc242dc66d0066006c3cb8f1e8cdb00cc336885980361e5e1ca800d019e1a2436c466d806619b400d8797152220cc42ac2b11ffd1e5e80a8c130e330c747e3466d8066006c38c8f3f1e6e05c42cf83950e5219bc79e871b08fa11ec1b1890107063ce422281da806700cc33687971e3a059c8048bee8f2f006c3cb885510b2115c232900902ce30346058095005a301a42acf971f1e05c40618f9110aa19bc7ca802d0c96155451985ea90ab115c232802d1f291e5e21c801b1e4a3ca442a81710f2e3cac28584408f2f24043cb43e9a0122e02019c66d08c6006c01983e910b6408c42e900908c610e400d8bfd0cde02545fd88b917ed21768048bf490b71ddc33fc31d1ee10fa62318f1f204616ca019c01b0066215447c40338066118c42d9009003610e41f488b90cfe03ea42dc01b03562b0c5488fc690b3006c220885589ba033a019c463087200cc0bc88512012118c21c801b17d619bc36680cf17d20d745f24851a0122f8a019c01b1e7e3cdc3378f3d006640245ef4033808629b479c8221006519b63368ca3199605c435187648cdb19b442787532012006c06784dd08722dd404a844116de22e4531484f80362136067883587821b62336c01b0cd920ce8048c168cdb167c8048b69035619b2418c2a11991060e0c18a1a90270a84793480f82862cbc59e84dd204a15623fdc14308723ffc56182b9035a12a459f45119662029c28847ed802a36323f2cf6f01da3d6a3edc7c11e691f663ec801516611f6605380150a211f5e00280a714360c82343c68705f2118c7bf47d38a3612023e8d00917e51eb68048b648f2f40245ee4777a0122fc23bad00917c11db68048b6a8ecb40245b3475b802a2dfa3a9d00916c51d3600a8d768e832fbc8068f608e7b0edc1e089fd17e51cee7bf8bf3209232e239ac64b074a13340fc84548e43408c40989808e3340545ef469b9af63fec6c04685802a363a33cc015189119b65618cdc8bcb40245bf45cf802a35422ddc0151ac916ce8048bda896b071c38c84b48b3f32dc4148ca48af700546a945798af2088a0b4c241149205a4111416783561a8c0b381888af305a40a9456f88c615ae1b48367087e11042938505095a107c014455f88e208522a1ca33046914f60be8ca289cf109c08244bf8d922fba25ec6350a2e15ba169c26b05a510f629e816488471dec38d435d8a7a00ca191c24b14c100ce01984a88557118c2308cde817b090405e420d932a025a019c64b0e560b5c17084e680370aec00d4031802a2aca00dc0af006236fc05780310066006c3e08ea2806700c405780331b7d006e05780311cd60d7401880af041a00c40578bb91d3636fc0198413047e239409082a10a4622f47518e9f04ee006c16c83390eea0a1463e83831d3a10c408687430bca16f43fd4031857600c405784230646087401880af055637a421e883311990aae191821d006202bc41987470646087401f8031015e23941558e2686470aec19144238616382a191c031015e37ec2118de9087a2e8401f8322887b06ac5618e2a884700c4057875b0f2d09964858264855b004415681d28837050c6dd41bf912e099c19b81be87271f0469a40af91ca104c09084cd09e60b64057838285b30e6416c402f872600ba132c52304c90f5e64082b788ae))) (q (q (ReplayFast.packedGroup 6 0x29c206bc02f0329027e017809f18fa050c63c843d18b1027e04f801501ae050c017885914a2293c20d84dd1d1209dc0728e8308820e9411189bd074e117c22d83bb016a0b1427340e5805e0adc22040d7805e006c6958b21054239fc75180f90f823a84735871b08f63a7c0b283b70a360e5400181bf06c63a741c18591088a18f40fc40d38006060a04fc02f013e050c00a8ffd087a016a04fc02f0061016e73980a71a4d00be02d801b013e034c017805b013e005400d80cf09ea03940e3824101ae208c1cb84a31452114206bc01501ad071e16f8c4d02fa1dac66540e581522c1406bc2411046368204fc20101ca071c04f80d702e2016c00d829b094613ac278907702a6090c10a8cde8403071c04f8015003631220e3c0e504020a6c27884a301ae13ac00d9077051213340e3809f00b6085c131819982e20662131c1bd1302334a10bc7530ed6328a100c1c701ca027c06b8015188600f48048aad16b61dac62341c7813e035c02d801b030e033c165818b035606f68048b74830f05c40c340e5813e035c0b8805b005e006c0de81c702a6090c6538ceb0eda03944808ce6838f027c0b8805b005e33b40c3c9bd01f6061c40f41bd813e00540178c4a81af005401780d7013e2c54002817100b6191c2df418f813a0cca088cf49005a3d1206bc01500b600bc04f8ad1059626f42df409f82e2292402dc015005e006c06b809f022202ac054805b0b8a353c0018005158606840d58a9b013a27a41a0834d03ee1c2a02dc0ab155e2cd40b88769166e1ecc02d8a4d01da2c9a02dc9990c9600b41fb8449031e29142a388110a96016a088c111037a2a947be8003000a2b1c5618aa7034206ac54d809d029e27a41a6865110f106f60888d67000600141008a9b038e02744f481bd039612d43c780f3018e3d72100c1111ace2cd454f8aaf062a05c4001804312022a9c1008f5d0e36115c0df866f1efd080639e873b0e0200b2088caaf166a05c405385c502222a945638ac3154e06840d58a9b029e02741f88333062a23d4359866f1b3104460028200813f035c0888217013e35b4251829b08a2133427582891ec626041d28bf9076e21ba04fc09f1b3e098c8048b8c84c705c435188291ab5027e251845108ae0a2413182b502e21a8c04f90091811027e13181710d462084251845108ae402461b8c33013e30d43378b70856b3e9c81190091859098e251845105120a6c4148f2d026e40245f342618aaa09848174217822200bc7be8111042e00bc0a290091845085e4148111005e3d1a088c01b019e04440b882b5042e2b0c0d5826307221eb210bc2b50222035c10b832106e60e461f484a308a2115c14d84eb20122ff4337821517f50dce06b8111056a085c190817112020dcc6a78d6b007a2ab46b183c120921cd46b7437389460a6c22884cd09d6115c14489811ece19bc10a8f6486433114251829b08a213341448cb513021eb2144c29b09d6128c332855e842f0ad408880d7005e20a419082170bca128c14d8451099a115c1448829074a0efc8048beb17ca19bc04f8be8842f20a40b8890106e635641c882171aa10e46824809f1ab90dce41484a30536114426689810513115c14d84eb094605f4798866f1e5e0856239828904290c864148c43086a13343a989810a790ad60888171005e0ad456181ab0fa2098e0f68262856b04440b880d7005e006c15a8f211ace00f480487d1155a24047ae8f7b01ca1cea15ac171005e20a46aa8f4b194e1dd44808f45056a3c9c1ca825f001a0ddc22b866f1e920d3c20a84a0856b3d141af83c10a160da2088c0d7005e0c840888373056a0e448048b890e42085c6bc439183da128c14d84cd063a0e44804821718090e5e8048c2e872320841af9009185623544d984bb207a0e0a1b9c02f01ae0c8408881ed2012187c60f432190523de415acd690536133442e817d13023d7a088cf431aae0a6c266885102fa260479440d7805e006c28880d702223dc44148f3b003612fa088c0d7005e006c2888111030a20a47b58d6509460a6c22884eb09e23dd422b859f0cde3dcc239837305130d8c1cb83828223144414481111e7d0a260b881ed158606ac3bb82638722150a088c5111e6a3c7c6a9829b094640240be84eb09e241dc2cf8bdf1e4a115c3378a6d1e7a027c79c40d7805e006c2888f6d10523cdc7e3831d01d100be00a802e80cb328c5638ccc805f006c06780650222035c002891301ae00bc088806504c605c426e814300060a243768cce851313740a180030dda0e9c200844309160e0c66983850b5a207a131cacd028604d466540658036033c06b802f00ca04420dfc25f005a12a432581e5069e11ec23e83f7026205740c7805a80cb137403281710286000c00286ed074a110459e83b708ae11940a882630ab20684016814f0e8101962e084dd0286019400186ec8223044401780d70036033c830816909ba050c00186ed1945044600d80d7005e0444067813580061bca088c1430a82203c0a187fb100501966bc80a71ebd00be06b801b005e00540698171149205c40a1813519be331c624871b072a11ec23e806481a7336412088231f9100be00a8289037e035c0a1843900362cb45a18111005e02b41ca871b02ca115c28d866f1ee611ec032c3630706034c252839b050900be0018005143e) (ReplayFast.packedGroup 6 0x197c7744089829a04dc044820703d207bc42380151a1a268c6b941ef9da63b5c6e78ecb03063b620f4c137108604dc0a680890f6607a401781ef1ae235a46b78d2515860684350823b0f0907be0448137002a07a63d982071dae3b3c7658ed50c0e0e5438d816508ae11d423883b70bba0d8c1d2863d070613340fc414d826e40146a74137826e053418881e903de36b43678ff883df0c141ec41e9811204dc0a68311005e07a472386dd1d5d07a600a81ee829b022409b814d03da07a43d982f3002a108468e42f384ee1f0400a8d1b1a3e1adc68a41e9840e00bc0f482f3002a39ec68e42f380262caa0f4c0b1002a0e4a0a6c13701121ecc2ba8277002a07a209bc089026e342469c8d4b05960bcc6a484790a1e34fc0a68d4d09c21842179c2cb203a1b74690414d8f1a351436e8094826f022409b87b3029a377c78b89bb0dba398a0a6c7b3029904de76282790f660f147614089811204dc69d8d631a9e35a46b68d711a1a0bcc6b78fff15860b440d08d73057600bc6b28d2500161f546b5903302c605fc11d87e310f50bce686850f1aca35b46b881831ae635b47ff8ac3057206843ea88f51ad504de044883f002a02246e78eb51dae3b2476781371daa0bcc76c82d103061a4c765833f899a0482179c2bb1d9632344d583ef08d627747298ed106d208ec1e088eb178d04de0448ec91d6a3b5c2878ecb1b9e060c76c87d51da200b422b847706d20edc1e0886f178d022604481371ab6351c6d681ef8f8234620f4cd5d0daa310a09bc089026e34746a590611abd04de0f4827703de04dc3e08d1b0daa30f209bc1e903de09dc6a88d571aba04dc35b8d60826f10e415d8d5300921b542458b1508aa04dc2f241ef8a1e07bc3e081ed01622b0c40f81a102de40ca0f7c50f04ee342c6a88d53044e088c15c82cf047635840178d2311661f542928d5883d3342469c89f113ea0b2c0c68227146a07bc0f4826d044a0bcc00b81fe811302248478e79060a005419f43d98dca26f41658e48811302241ec801508923c5c6ef89bb1cc611ce00586a4889300540a6c279029a088c6ee824518b50f66044844887630ec409083d90a15112683180151d8609e41e2c6d51915022627e80890892143c00a8f1b1bbe3bd416787ef09c20f141d34449802a09e40a686e51bc1080e10181da811314c400a8ddf1dce143c77a853d1e2200b4239847706c6150c00284491022249420383250112023c05081f68a8740245eb8981099a076c22a453d81da40243bf8bd68a6300542878279029a1a5411180b11ba21ac415c823b11661f542928dd88a2f05fc81944fd89fa143e01f841302420ec427786d70866142e2878499147913f65a884fd0a16418a27ed06304f21a5411182b90476145c27e88b30a4b192c01689250bd611240384517802a322c1208e508a17406434a8015139913f613c82230476002c0b1801503423af475b8ebf077e17da27ac7671e663c94278c4e10d25139e1c184ef05b112fe77986e31dd912d665282451e7911366c680f91891104600582ea86f71b245c24207840e0dec117800d072a0e0c1bb841108991086165818c80eb20ac03a8420892b1334349415985720562247cd39091e079c2a6840106b23424266908c891f2d540d0815504823102244c0151b0510d61208c90886334a40178d3e885335d40768d88884f159c4dc84fd16ad09a6134831f051a0d2c17442fd81561d2a134c23505fa09a41a182e8883709f40244419859212244b743fd848a39821fbcc730486326a1f4c68f11c10f5e29980b080c702ac38b82590f8a0c7c146834b00c62a1209ec13d099d0c2600985db08f217b4485842f06fe0c2202cc0ab0946038c02c89b2878b16bc31543bb8f9e0ff21cbc17d1d910e4605487c686e7003c062435d878214ca199c0ab08510c8620c8494862b0d7c34342c78bd20dd215ac3df159d098e3a188e484c317cc39b4209869a0822102c2050d5d015e2ae8056842f11c42a44201915e1e2a0efc5251c1d01860558060838f0f7c2d2402f829200ba09ec2a3027904e609c8426825304e409441bf8d26352a0c1c4e11429015e28b805716ad039606b809f00360394067802f20122ecc21e88351ce505b600a8d2481cb006c06780e501ae027c01784dd002a05b41af8183012a110423183d6830740244c08bc082db027c06b84dd03da00bc21e8e8914a2293c8048bb508860e940c68ac3074e123c2468417078a0b1c02581290209039600d80cf01ae027c017801b09ba3abc04a90091d520d7475689c9074a1be474240d7805e06fc73580e51cee3a8c13b8e9f14aa295c04f803d01ae02fc0c18bb9155a39fc1e083a306d20e94201850306ca125430086030afa16bc0b641bf805e3a8c01780e51cee006c3e080ce8307027c80440e581ca00bc04f88291cd63a8c74f81831d423ffc15c8195846e1d1411c4183805e3a7c04f88291cd607b400d9009177231f406781830b8606220c1c35f0c9600b415b826081cb00bc00a8d2b1cfe00bc04f90151772006c0678829072a2ab4006871b02ca146c63e8117021a039424186330f61039628d8e6b1d3e11ec1b18383094a0f942228a4508623a742e181df0b7a1f9a04fc09f003600bc74681431cfa31ec072871b02ca0e5422b851b1d2e03e43da8e9481cb00bc04f801b002a)) (q (ReplayFast.packedGroup 6 0x2f4c5b0898f1326101423384f1140626ac30b82c10d3d053602280ab105200f4804849f0932327c5ec90491e320e0436b80a3050a015c23b8a0480bf00f4420841311460d6410384ef0dae017c0f74075808a008c01e8841015620a403a8137859225bc225860b070611a43884075891601140118075015602c441480151aea360c6be84e10cbe1df437e862a824f05c47d64075808a02ac011882900ea104c1ac840d099a0ae477481370c5501d60228023007a02ac804882900ea210409382c912de34f409b8bc9191e133428980b1021a0ce440a80cb0209049e022802301564024414848b1db63ba469e8ee31792323c3be80b1021a13840648104818702ac13482fc80e32e240248b8e804701c401180c3024e011405590090ee2081c00a87211a51049e02280ab2012049c10380ab002a0534548876b1b0d05365c487f5171a08ec4cf8ffe824f081c02280ab201202ac3ad876b0af5030e0388045015640242e787730eae1a8c00a814c804701c402280c302da088c45481b903620f3c0558a6d1586115c4b78127031616541b2848b0572008c11c8577118509e600a8d908447011411187210a1e39a2111c545008a02ac82c876b0a1e3cda0b6c0c300e2011405585cf028a1dca061c071008a02ac804875b0ee21d2406181710ce901c6038816d040f00fc179416d808a05b475c8e57015640240a28bca83873adc4548e5482db0114055816d03861c8402241c39d6e051472a416d816201c402280ab20122f145d78bc9179e2f4c0c18bd916c217644d58bd480e30114038850f0156402475c8bcb1dde395c76d8a7d1dd902260d881b31ca101c602280ab201201c43b5882117a101c675b8ee117923b8c76f87610de901160388799011200f41828089008a01c414583af02da081c01e800b123605043f283f90456171c0e187a50d01070e6b18f611ec63d7c13e881d0b7a23720b6c03d1d92002c3d281411da101160e1807102da022401e8305008a063c17981c300e216ec0178439002a358c5c08d73078214cc54f876a83df00f4182841311ca048411f84ef07fe028c36b404583de070c03880151a4a35ac6b48045170107be04481c300e200f41829009002a35ac0768d62838701c4044803d03860bcc0f78bc7007a0c147648c8d1d9e394c76583c106d226ac22b8ed5005a0f5c76c41ef8112070c0c7c0930396063c80441c380e2022401e830503863b4c7298ed11d922f1c1e781b30bee3b3a0e1c089007a0c1403890091da203b47644071811200f403881c303de00541e1803d1b520c1400587a51b01081e01e820683df070c03881ef1a6a36840b88a4918a907be00a81c380e2022401e81c307863c4401e8309060a3b9a0e1c0710112398c01e879d1221023e3b58bd680e302240f78071011e070c13c420788262394090823f05e613bc36b83af040e10cc1ff41c3807a0e4c1828277044e088c11d82b90016246c45981630386070419b880108520a4407683c91b5614cc68b42919b060b3c6874279811201c4047827703de00f41138223057209e4120821b189909e669b88571a0d086e0b8881f02a2079c845414d8c8235e2047c01500e302240f7803d00e2023c1e2836f1881023e6a38d4d0cbe350c01e8d450b7a1d440f385b10802023c0458407043605346908c4104f235243d983091a7909e631f82450bbd05366a385bd0cbe00f40c283051a7a123c0768b471a7e001c5be83bf00be24da038c08903de09e40388291029a1a3c29642f388260ec20a6c279044e088c15c8093114e06840a6850f086a395a0a6c2790446089c0a68241193e0b3c62d414d98e62ebc1e0893880e3022414882f300e20534184c0ed123505362878eee80e30a440448279044608ec11382b9007a229c0cf81f5061203b40a6900912660d2c18680710bd50c2601e831085e70a4413c8089044e088c15c803d033e07d401e87d506210a4613c8089007a0a4417987b3029a004c0a042f3807a0bcc1e18e5485e709e41118241191d0a460f78089007a0c14148414d829a088a148c279044e0ae401e819f1dd23b7c7718ee103ce1d420f7c089007a0aec14581ef04ee0054148830908621ac42268c49075e2e14535810d05e62e141af8d8907f21fe2184c089051607bc00a829106120cec1c9c7790a590cee044828b03de00541488309005e09dc4de8223057221ac48386b8861300bc13b8309007a0d7c15d84390016246c3d283af15a62b5c1e48b8b14d60fe445f43098faa34ba148c2bb052210c46ba830908990a460178291007a0c141e18d26852309dc0178291057600f41828d0f1a4e311c1f483f9170629ac81a42919af634bc1848c4f0daa369a0f7c089057607bc19d8d431a7e1f546a2803d112e14e400b8c4105221a6423380ef07260f161e18d20872726ac1208d490f9a02ea19dc2bb04f20cec7768ef107260aec777803d19221b0472b83c38016050219dc695057221ac0fa8279044600f43ea8311120e14b40a643118476325c1208e5d06762a020f7c03d03de0c1469e41ef862207ba1c9c2270572229c43581a103ce07a2188c03d060b0e54556871b08ea11c422387ae83df3b7c0f78ee285e707141e141ef84f2089c15c88a710d606840f381e91dc207144838e550e2a3b920f4c5bd089e1bfc2c9414d87ee09041fe41379dc6) (q (ReplayFast.packedGroup 6 0xe141c186a508da3d347a381f90c7a1642046cef91dfa2f348018eba80ff3bec7ef8e7b1e8901d603280211f363e747cf85bd1dba002c2d38e7b1e4e00f448d8015161e0ebc1fc8c03078e0434535880680cb008403282a1201201d47ed8e9b1df23f5460f89bd202603fc549407580420a848048075077e404c299807f01ae31fc5818cee80ff396477e8b47179901d60108e9d1df63f8c0c381991e89019676e8fa3006a09dc42b8fa480b3406c64740579d36035c72c40359dba00bc73f4023840600b2010c0570046016425182c912de115c0108035015205f480480750896182c358838302620e140718027011a0a9c11b823b06ce30048178cc680c7338c5818fca80b3015c01184a30152018a02bc0230946104c09084e711c900860118021094625bc22b82c9073e015c01a80a902fa112c3058075070604c41c280590f12038c8048411050603ac01385cd011a0a9c0fb8237041e08ec0fd8367017631e40328cce8043008c1c8802080c700d414d84510896182c1c181310b561e240798027036e0a1a010c023015205f41cf803500c637dc7b38f691ec6060c0108f1c80c7008c054805702fa00d4031891b00161d9c038807b937a3852038c6a5137a3cc2031c0230152015c01a817d20120e7c0588063004340c401184a3006a02a414d84510896182c1c180210b55018e3b3802b137a3eac7988a911819015e0118391073e00d401184a302fa015c09b80230946015c054900902fa2f241cf80750385015e01180a9201205f401a805712363ba45e48c8f0ece3744030c10d09c2041a02bc057004605f401e839700bf39544898c8e80af008c0be8035053613347748ee3072e3adc773865f059a18aa01ac0230152015c02f88290069017e01180a90946114422b82bb00ae017c358807100f600bc0308e931d2e3a3c74a81ed0f82018c73a407b80460aec038805f00ae02a480480611796395c454803480e30aec02b805f1d7200bc0308e6880c701ec371405f80be018c02b80230152128c228828908ae0184038802f1ce63a047428e871cce3a2430381ed0bc201ee412818c80e339547738ee51dbe1b8c1258c8e80c7015c0308062806b008c05484a308a20a244d983eb01ea0e640718383025e01ec14382a50069018e01184a3015211441448057057602c402f8063005e00aa031ce551dca26ec75b4061804602a425184510512002c3e4800680bf0e440114057804602a4251845108aa13ac10a4045901a15ca015ce670f823a22011c04500461c6c1ca847508e201841b1839b042e0e0a011c0450056017c055805700464024031879b008a017c01e8841001602c4055900905c6005469a8c55209236ba031cef5011e3b9a015c045015600ac2d48023001622f403f80630f361a1417183c1002a36cc2998d1c80c73b9c5eb8ddf00c63bd2015c057008a00ac1ab80c28057008c0388045015640240158685002a1dac5c8402b80560112038c0231d123eac7988045015640246068a911dcd015e2878045004602ac804841100ae01c43cd86850a1e02c402280ab105200545c8835d1b6501c605880ab10523b9c77a8bd700c70d7478d4057808a02ac2088023201200ac00a8d5f1a6a2e4418e8dac80573b1473188a917ad008e01180c1007a011421b80ab0b52045402f8075093e126424588290056018c27b8427050a015c13788c90192040c03885210d6231242cc810d1035040e05581028193005406440c1819200ac02280ab004616a4005807f05d622f4060848b029a1ac400a8d911aa61664300816b0235053602280ab0b520054081c72100e32e245ad8b8f00e211ac38e86e2819301140558023123600ac02280ab004616a4005807f05d6210445e80c1091605345e58d3f0d623bdc7798eed1d72324408682d100920324081414d815616a40a6816d0372060c0ca41b98e4209c20cac72117a505b63908bd8829b1c845e240c1859225bc20c84e911ca26e410383fe8057030401580450156008c005807f05d622f409b8f951aea3e3c245841a80c709644b68062826f0b241998418818300ac02280ab004616a448d807f002a360c6a88d0f170602dc623407f808a002c42082eb01561ea4128807f018225bc4d984bb0f61030600587a904a202ac36f884109320dfc04d867104ce028c17385f28057011401180ab0056002c45e8eda8057011401580230156246a015c0450156008c2d4800b1dbe3adc5e48dd100563ba464780b789c20b4480d402b808a008c1758ee51a7a374405585a91792323c08687a9032a08ec15c80b70182040a011c0450046017c0158075807a21040558829026d00ae022802300be02ac414814d0162122c03a9009005605b47498e990cba34a20b6c0150e422dea015c0450156122c02f8829005609e400a837b1b16361c5a3877d0bfa362413585990da2094c11a402b808a02ac804802b0ed600545c48b8d056213c2015c045007a02ac804849f00be20a400a8c571b462e4c0b89049078204344808db11b56146436883810e7e114c36b87dd08ee00aa0a6c0450046017c03a804500be02ac41490090162053472b8e6506ba2eba0a6c04501564024245805f1052053477b8eed1de22f2c3be85fd168e09ac3038eef046a3bcc12986d0829b01140559009029a1384299876b074e404c1de83b9179e) (ReplayFast.packedGroup 6 0x32601082a10d9226f415c891b114e31ec5db81a108c603e48058a6d1d2a12a424940c380420a84364802f01863f4c60d82cf09be406c67040c3805e26f415c82cf1f9600f410d40c1803202c40518f970182023c73e40c1804200bc6788f99059e1a4c7c940bb88c60752051c0a3017602c400c80711cad02ee0518019006a02ec060801900423bc477a83cd211a3bda060c0b1014600d400c8ef300420a843648eed17964164777802d017b115c05e8c90816302c406180c920c2006479b8e690182006479f82770daa3292060c00b1e7a030479f8f3b00420a844de8823057208ec254900902c63ce45858bde819302c400c8f2508e639f2061c0b100323ae42398e5681630064058802f20c203067a082cf137a3cfa058c0b1014502ee2e98461048612fc77a40b180420a8400c8eb9146a40240d58bca8147006476d406d9cd239ec7494035803200847b5803500423bac7e187db00da01fc746406d805e26f41678fc4806b00640108f8d003200847df8f6b1dd63eec01082a11cf63cd448d87311d19006601a843d003100d600c8021006a01b4051807f1e41028e010803500323df40368f8103063e0c01083951d9a07b42f686090a360edc7bc83a50746005435d8fff099a10046b38f7b05720e0c24e8925090501b600c8021006a059476683b7006619f41d24035803200341ca803500da01fe1ca85ed0c12146c006803d01760ebc1fd8191081e199405180dc80db008430483b700da14cc35f406d8042030430483b700420e9435283a3099a3d2c20089bd04ee0e0c2458158806b00640068395004201b401a90310b920edc1d1853308023a947ee8feb1e063fc41c1817104ee207c24582f0806b008403680351e8e3bf403a8fea806b0084036803502ca0edc2998e7b1e9900d60108e59006a3aea036c00d072a008403f80331cb23be401a8ebb206217244ae83b708ae3c041d183a5141210042668eff070607e40ed863d0b223bea01ac021059623c4649403381ae00bc74d4019803200cc01a807100da13740a19009016226045fc40b1906a01c405884dd1392050c8048bc717f61b6c5fb81ed031a2b0c15c84c7034223d2058c4dd028626042d940718042246c05d878e80db00640108f7d006a00cc7908ecd03da01c43c7806917e60f044c080210cfa063415c806c80d30014005809d03ae23ac0a7806907e641fa038c019004200cc3e883c1074a008400c8f7d1ef200cc7908ecd0fa219f41e081ed031a1aec15c8f7b00db0da42548314806b00cc00c80350286402426e806d13022eca036c4dd0882118c65d84dd1392110436c836107822f1c5fd81710f5500d60108019006a3c840198e771d9a00bc33e9013074a1cf47bd4035803200847be8e770032008401a81a103561f445f980050006027403683b7074a3b34017867c806b00845618ecc806700640108f5d006600d405d8f6109ba0e941d7881c806b00640198f1d00423d747b18ec909ba2b0c1d383a51ffe068420083b70ece1a2c7b39033035e122c0bf8f61070622bc2d1403380323d8c0108f5d09ba2afc5608e731d9200bc7b48f5f02e2250446288c7082e142420084050d163d9c24584ab09e2280c1c186fb05820e1439182f90ec6192200cc033006a006401082a11236402400584dd08820e94352846300cb0f045b14019806600d426e8019017601941d780711f5e1fac604408f937a208c15c823b10d6023c4534071807a137422083a7074a005420284030a12038422184ab00e226f441182b90476229c0cf808f91661e52038caf3012d019626e804b9dc20e941d7880c803300cc01a800b0032012a02fc50d0255006626e8021002a11041d383a50d4a01c420084170a1200645518f291e5a3cc41628443080a208c24584ab0c3208ec1c181390cd205841c2810502de02d42c2846e80971a9475b4033806a012c01980210542402426e8441074a118c1e08b5f16da06f40cc8b60806700841509009019a137422083a7074a118c22e845907820ee407084430a5e017c0198bb11cf62ef2019c0330af2131c11e8107137a26c4331405f802e264c30a404b806a012c01e805f09ba008422083a7074a1424200841701c2110c24584ab0a5e0e0c1c280b100ca023c74489bd059e0adc74540b195ca3a047d58913132a1c9a047c4ab00ca3a0c5288e851d12156c3b189bd02ea05cc16282bd049d0196255891302e200542c18677041a1c9a025c03500ca0b2c26e8441074e0e940c682270a12100420b81e7062e09d40838109146a110c8088535009612ac4d0812880cb3adc7338f2d1e6200bc27a403580ca00d405d80b100420a8405d800b0b0e030423686a5011e005455580191e960f0413b836907460e94299836508ae13547a6832100920442060c6a51d7502c601080b11db902ee1e8891a816300841d040758fde05ac372403580ca01d401a408fa01200843ba9061179901fe77e80d71fad01d601082a100ea00f4804807f078214cc1b4808f056e3a92047c08d005e15e41208cee811b244c649407f80422ee45e681690ed901d601082a1201201d4165818d044e05ac51a8e5903562f3203ac0210eea3d0c75d83c101ae132a01ac0211f3e00d46788fa5059e00843498fa280cb019403a80210542246c804800b00fe0efc04690130e0e14cc266840106ca))))) (q (q (q (ReplayFast.packedGroup 6 0xd423185fb1a4d04de0d182b905b604dc16a81750d26321a09bc0a7026e15c422041758d2605d20c8c01503210666015821d029a007407e843d0331068e053803d033e067411c823703ea0a0400f4199843a007407e803d1d32066469489351d2d06660538aac830f00ac10e814d003a03f40c381991cc9061e015821d029a007402dc0fd087a395a00ec03d0826056405d812113be0e0c27d853f11e600740c98143002a016a0a6c14d1d4a39ac6df89a31cb10536015814d073e03f40c38c751ce210f42dc8e66830f0e7c07e8187034a068c53a41a58322068e4d1819982da07520c8cd371d16029c36c83c120122f0a0c3c39f087a03f20a6c18718ea39c47348db709be05640a64187832206640c381a31346316447c8dba834713340908c7e830f32240c38e98833339940b681d51b6906460c8819902b2268c07e41999cc62a1c6da419182b23a620a6c8f91ccd00ae010802b0186006c05980bb882600fc72a814d1cb100ae01080c3005639dc63b819101670564061402b8332030c01f841302b200ac1ac89df09f60e0c29f88f3003a40c41508e8b1caa2a5c744402b818605640cc9091034600ac0598ea3137a3962059c4df016602ec3ff8c74805700ac72a41a39ce239943e08eb2833331646df80c3007e104c4ef838302b20e145758dba832b31ec47c8e7c8323279c739418793ce3a2a059c0b31cc505f661f85fb190d05d674486cd1d5505ce31e8a02802f0e7c00b416d98e6118c72a4035806a3a220acc3950e3608bc0fe414d932231ca09dc343026d048e00881228273234c31d413786a20a04088413188c229b2019c01b00663a32097c0571d1904ae73381431cd504a68048bae822f0b4c084411184ae08d2082c09f1d4d040e26f901a81e704ac0844019873e087400c40ef843a030a064c0211db9030e00b80c280e303bc05c4017802e01c40648102802f03cc00b810480e303fc079801700e216840a1909880e303cc00b810500e237dc07980171bfa1fa400b80f301fe0f044a08e070042380481181ed1ffe1aec23082b91bfe12a47014071802e03cc0818df701e6005c0388de2820b00846fd4103802e03cc07e8e0081ff03cc00b8dce81eb050c76440f3802e006435840dd88ca2512061c0170d61018e0108eea8033030c00c80dd0042018c00b80f31c5e319407c82771c5a1b941138e31057206bc2548e2881e7008403f8de881bb030c00b80d78042035a064c3950c120edc3f9406380c6030e00c808f872a00341bb816508ae023a04cc93f0705023e1db87c280eb03f46ed4063802e00846ea4019802e018c00c80c30132023c1e0807520460e941d1801508c2118c266840111960e141c18c7103f218f432d80c9094a31b45228c688193346c0118d16811f005c00c808f0192002c01082a1200e2e8a064c02100320a84047800b000e030c0318017019201d420440c9813200640478017019203741b4846316b9037600c801700c6026404780c9002a260c4c283b9077a0efc5d28b5d08c6119c47c843f06ce133426b848b070a025c1c180f90a8e2ea204cc0c3004200640318017011e03745d08e27004202641668fff1c5502661e08021074a0e8c294836506d20e1c1c4850309ca1bc4377865703ba19ec20581ed158606840d29033013205bc027881f164a04ea06ec0210542010c46640d781fa38aa061c0170032023c01080c301920a840058007007a2e640bc8c5c8193008415085a881870084150891b1bd1023e031801702ed0066031801700da023c00c876700f50066036808f1bca00847058e151ff6383c70a8277004226f415c84a9003103061e38940811f023c70a40bd866e21aa036c0fd1c21018e0368063002e377c0108dd5017a3fec6ec80c1172e0f041b4845708c20a4a060c0210542402205ecdd5079a1e4c0598de08163118c64f40a38782250203ec179191501b601080630542005c6ea8dcd0d922e5c1e089411bc201c40674063802e374201ac463190d006670986d518c1005e00c803501460e5400b8f6d1d96018c73a85ed0c12115c28d8f7100fe3c7c0f680151aca01b47b7825f00fa11ec1a78363094101f600c80170146018c73a80351d9600847ba83950bda115c7b8807f1e3e07b400a8d65196e3db40368f6f10a62fc408686090a36045c7b984830c0e127446b839d070601f43f8406d8f6e41b2031c01700323b2c051800d072a00d4010802f0cfa1dec1bb4017814600341ca8019006a008400b806d00fe40c44ae845700c63a3c0ea809f1d3101b600b80a3003200d41ca800d06ee018c1bb8457087e122c03686a50706199479f841510460d3c25a4063805e115c22084df00c5005e0518019006a005c03f8e57001a0e5405e8376802f028c00c80b100322a0c53f8eb91dea0b2c51a82270d2a06a40d1801704da09cc0ff40b1801a3ae43528e56814700640518f5b016203040388e748183028c00c80351eb60084765802f018102c600c80a31eea3c7c76580a3003200d47ad81431eda00843bb80b1018319f447c8cb681632b14564861b01623dcc230860713921c1448f883714da177426c84d3091a0e1c17a8212816300847b881ed1ffe25d415c84a91edd028e06480b10146030400c8035018600840388c7f1d32416c74b40c9803200d405880a30182030c06480711d2d) (ReplayFast.packedGroup 6 0x16c0108097043a3d240db8be10b52083e00a8aa4836f008441e8ca6812f016c04c8f33012e08743dc80150a81025e0108f270a562314792405b8132016c04b81b70396002c10e87d9018906de005821d0ba2031204bc05b012e06dc0e5c1430f7106de04b805b004206dc00788ff018a029c076872c836f025c02d800b0042087406280a7002a2a6c6ce835d153d025e02d8099012d053e2448015165e03ce4d18802812f002c12c821d018a058c05381a1091200540788b2e80b7025c007805b036e03ca04bc05b029e072c04b8cdf19c6082e10389c8812f053c04b8fd100b6072c155820a812f016c0a781cb0556083c60e8a6d16222c4c38289c906d20d9c00a85270a0a0f2c25680970c2e11fc1248fca841f050c509870513920d9c29384d1083e12b437b86730c2a195437386d3002a0e3424b89dd0c0e08ec2ee82350c3a19620e5c05b029e026405bccc7016e3e520a7c05b01e6053c10781cb16e5083e2309023118a2dda0a7c5b9029e118c8118c3a829f118c4e488c506d213741e08bac81e7016c04c80f319aa31844d18cce81e702dc7db8e1313463eca05bc021190a409202dc0b7001e00840798cd719de319429984e1076e016c80340f3813202dc079800f021f087400a8511200d03ce1078021021e3fbc58f8fd91c5a14cc348811b09c20b442338015077a03ca087c46b00420d9c1b483b7077a0efc339814f0712043c7f28e2909c20b44348811b002a03ca107c021041b3e9470589a31f3d02de0108099016e3f040108fa1184a3fbc1ae8e2c816f008405b8fc500421ac44d18fbe816f026401080b7041a2dac67783c10a663192106c46b00420da41e08c291742268c61140b78042300c6648fa5016e382a101c2511165053e7ea810f83ae053a04cc2030132043c65280211e6a3cf42328f4104171104103c4df0d61043e01080990026081c1ca81650e361d741db851b0ada131436c80d5021e020c1fd81810cce0e3c4134207813200847a68165076e14cc6f440998026026447e82590d42082c2f5886502c902660098021040e026206ac3950e360a543ae409981aa026438d84570d62075413c4099802600841ca81650e361d741db84b90131035610180d484170acc043420384b21a840b2871b10ca255a06ac0d5002620e406a900903fb0e54069871a81ab0084009821d01aa00542888d850102001a06ac0d5014e004c010820281ab008406a80151b3a07f468940d5804203546088fbd03622b0c7df40d58026008406a8207814e080e040900e81ab008400a8b871b3a366406a8d94840327dc5d541ff9bd61b8c6f941fd89c20e941db80f103420b920fdc267039e145a0fcc267039a145a0d2cfc31fc633b439c8e2e80f7030c0ac80c300f6002c0fc81a517b907e60fc807b0042030c00580af102622f20fcc07b0186002c0fc81a5194507e603d80c3001622f40908175099a37943b3901a832b06546a8407b816601ea081c4b70bc101ee03d81f90186002c0108103059622f4209812111ca02b426684f305b204241c1811f093a098a081c00b1c222cac70a407b83f21d9c03d8b9d0f82303203dc02100f61f047d18fb90206334a0fcc0c3001606920fac1db0e5507be08684dd020d03e67d08cc901f23e8a0f0c3ed08fa0de20adc64b005a076c39584b102b617ac26184810ace08a20eec33f0881076e14f87d28397340c0518cde838713344e441978376057c1058196837b0cd411b41b98d4a3c2a0dbc143200d06a63a380c2834b05d445e41a38b7a068a05ec1e10179068e2c9858f0b0106660a188bc832b050c6aa4191897a18ea0c7c7550335061e07e8dee81b300546ce404586be011203fc15900fd033e01080d8806b033c01a417d806e190a07fc39f01fd05ee010878e82eb00841504105803a397a072c01d020a0f6a037c1f1056a0804072834d15750046008803907e2024c0e5837900de169428f830106d905b600e8d30829b15841ff40e5908a05ec072405183660f3c0284117859e137c0f18117044d0156002805507c20ab41d94137803a320a097c01d1d2504ae069847d052d04a626e877b005903960e382291089038e00e8e9e8177138429983b700b5027e00e8e8480e70074758405b8006001416880f1121a041a019c2b90065015e1668682806b03f472440339e8e1a4c7a54031835603c2015c1ad0d890076010801d1cb200cc00e8057006a3a3463f802b1cfe404c74e818f13022ee2015c057007a007472c802b043a00c45564035803a015c02088e508260edc4ef815907061c2473f401d8056015c00e803505c2068c414809f0aad00d600e8057005600d441481431ca900d602d80350039015e03980bb1d1a015c0a6407380e602ec071812901ca31d4095812f20122ec2097c1791ccd0396015821d029a01cc07180bb02520394740814320122eec1e086d901f904a67348e7d028631ec23181ed005640245db80fd031a0ae4346902e81c702ec0398e571caa05b40a19023025101ce05d814d025e02ec07e8073087a28aa06cc5610ada129c33240738056029c80a814d01762ab41ca800d02ca1c6c28d80730eba0d8c1c184a5088a0d3c0fc839b0bce036411a407389921e7c24e807301c502ee0a6803580360c2c05d401d829a00ac10e801d01fa31fc0c38199032a064409b88c502fa)) (q (ReplayFast.packedGroup 6 0x16c65e8083197e07b44ba834716c90096041805b027e01ec012810182ea1dba012c05b010604fc03d8025001e0054352817f00b6020c09f807b004a38440f68ac31ffe1dbc17682c31c26077c1228465145a0404081417f917a00543528af4827f016c09f8083001605860bd88bc827f020c02d8021027e056e7b2810f1eb904fe041802500b604547b08bef03622b0c7b1411582b2020a080c1a70311021e16686b48107030c02dc02100b6021c03c808305c214b203cc25900f206dc18d8001000a031203cc2590c9617ac01688ff09520b7416b807903b61cac17f815b11f901e681682b300f1020e0808083022a002c0cc805b010e025c00a8c47021e35fa08ac08300b6021c04b81010042045400a86b31691043e4fd81208203016c043809701060084087819500b6021c08780830042080c36f81fb05ba17cc11b84cd047614ac2208100812f080c05380970dbe07ea087c10f00b6021c10188eb04aa07ec4aa817f004201a416e826104720c9c307864f09f214ec808410f8106008410e810f027e029c0a18015165a343c359838a827f020c010805b010e043c10186df03f6025c2f984cd03a5043e0108083043a043c05381150c8a005454d86b320450456010874c821f020c010805b010e080c36f81fb068a0b742f982370472086411d860f021e193c27c85610b961e442d1410f9f3e3f9c6118ce9208e38aa041c05b010e0084009808307be037c0e5811d20e2193c2f981cf038d04067a58f490dc63d0a041c05b010e004c01081010406097c0b2871b072a1e0405284c507ca020c1c18667027e0b7404b86390b3a1a8411d808f0345040602d8087002600841f3820302ca1c6c1ca83ed08ae1e0405284c50106199c16e84f90c721674350823b021e0404817811482030404613411d84a223a411a4087823a016c0578086823b008404381610016087400a8191043a293408e4191807e082c45e417d838604820b0c0870616016a08ec00b117904566758ce50dc633b2087ce2f1c4e1b8c7164101983e1b8c612408780b6021c1708101021e096411b88710e0600140018327032e183447e410f80b6021c08082e10322043c2b488df03b1043e195832f16120472080c255038224ba04cc0ed0131021e043810104b2016c010800b040623f40b1810f022904ae26e8108821f0fd42b1864c810f040400980c5014e0964350902d0406021c08a812b0109040602d8021021e0404005820302c6058408a81cd012e27cc2bd8015034a342a080c05b021e0404005820302c605840d08115039a025c56190928203016c087821d0016080c0b18161034204540e682dd012e08dc08081431586005485986f30d35040602d8021158604047f441158ffa08441a0858d0465043e02d823b04aa0944087811503f2025c0be81a38d0a1fb433c84650bc20d242cc417d84aa094408a81f9021e002c11d802102fa06940d1417d80b6025c005802103fe05f410081af0aa20e2c634420199fa18dc66941ff80b600840be81ff035e15441c583491a2d07fe0ff8e410d9a385204bc2dd012d07fe26e89f711f23ed208ac10f001608ec0108115034606946528bdf14c23cf20d2c6f30a560e2a0d1c1ff18b90456087800b0476008408a86b1034a08040d18213205e0aac2ea421398321aac609420196d2336c17b8cdc834b3f3c60d82f71f990456087800b0476016c010811503463fec2a8838b1c7e1b8c71941158016068c08a81a508ca0804812902309ba38520d2cff70d9a3ed208accff19ee33f42c48b74821f002c11d8021021e3d2c7a48f451e863d1c2de86070dc6115c295835506ed043e08a800b0476043c02d80210ebe008402d81a502fa06bc7ea8fe10aa21b8a080c1011fbd0696010805b1fda3f6c7f18fe907de07b45618fa310761aea0bec00b01a904560058255004204540be8ca71e6a3d147a18be11bd23d1c1e3810d0b7a068c2d383f9100d05f6010800b0476016c0be8217034a08541098739205e068c2a8417d801605f40d18f8c842f339c67482f716d508560d78c20834b069461341ff9be211940ff42139c520bdc715417d8d623f0466b90471821053e12c896d0016080c0b181c1029e259202dc05b040608ac01e843704ce0cdc0be420b8f4a2a9a0eec2810a01074e22080150d65068e1ca81650e361d7428d87a682fb0b6c0cf4097814e0a0c11c405b82fa025c02d80210016031405381a3036e06520d1c17d0016031405380970042068c1af8195802a06520d1c17d04b2002c0b181a111fa05bc04b820b1e563ca40d18f2c836f004c06f80c482fb05f4010809700b6082c29581dc82fb016c0db835b00b606dc01d800f0042025c7a2817d0f4a3c9a0bec021001e25cc1f081d320ea147c0be41b78042025c7a48ca700b606dc7a2806f1e4e422450941b78042025c5f081b70417056402d41b78a5629b4793414f836e158a04bc05b012e0564005821d007e22f48078143029d072e1ba907506f106de2b284c3083a247204cc015154d025e02d80210016026400a80971b390266010805b0016005404b8d971346344a04bc0a71179016e010805b012e026479a81430f72025c02d80991e7a008479a820b1e81026604b80990396016c04c8021043a002c10780c481330264010805b036e14ac04b88c51eae272426e8df4836f) (q (ReplayFast.packedGroup 6 0x40238d4d00ba040c69f405d80ba258c000405d80023514023802986163532000cd3d01d2000469c8029004204fc6a04029805235340008d3901d234f40108d411a7e042c26d832913022df2014c0011a7203a469e80211a8200a469f810b0652342426e89c900ba3522014c0211a8204fc69e400181d203fc69f800101b23522000cd3f1a8e34f400082cd0201000669f80211a82050c0008d4502621dbc5be40019a7e00846a0846113e227d41ad8b7d1a9627243828369099a14142468527076e0f2c1d9802900021a9207fc21d01fd042e69e8d3f1a8a00842838d40820700846a08ffb1a9503a6690810301d23532081cd470042350469e821d00d634e416681011a7e23142318c408203048426681be81d308740618021015e3502023c0471a72350c0798d21002603a422b88930bda0edc1c290a71a8d03ce10e806a808f0b3407980471a4103ce009808681d300846a080e9118a34fa074cd4306320c3c5768d4681b300846a0800b02b234f40a18193018a342469c86a51a75023602088a312d214ec363406b818605640358ec9191a00841778ecc80d7056404680411226323c64b806b122205d411d81a916c229b41e781b308ae42ac2cb408d80820364010808c81b3010420988e50242258c1db84cd122619ac6474099845e01bc484834f03e101ae4d78c9a806f0264079806b028600dc4f380d90e8e2d9206cc1670201026601b80c280d700dc08080f3004201ac7b58f7d063a2fcc3a386a702f501ae00b803781e601ac01b8143201100de03580f3006e1a9c8048021013100de0358101006e00bc01080250012035c807864501b2016e04e8009006e1384168805a80d704040798103028601ac4f380e915220ea2074c2df10aa2dc2035c167028600bc074806b1862215461c40e981d2215460b406b828600540158025118a1184035811482070404010810315220c747eb4103820200bc0108c291846307c0f689a3031a1fd454a86c281e7040c080802f01e602cc7b480c30d4e3d8c7b38f6103da1d447af410381e602cc0808bef15223d7a079c10102060024085802f107200548048b2f01e6360a081c1010206059c0968c0903da1d646028171031a1b0c0a9412d82b200bc09681ab15220c740c58e3505a23fd2096c00d004a04543798c171346307208ac0fd174d040e0808103005e0084106810b801200841ca80d50012402441c889e820700840818f9f063a300a081c021005e00940ac80d7020600840d58c29184630440c18c26820700bc561818b05a23faa080c08f004a040408189e7026d040e0128159013d023e080808f028640240478025003a04dc5de81791d25023e012801d013e023c7494101804a020e01080e280d70b44270811b020e18ac084862903d614dc096405b80d6042c083403b89b6081a012c083004a016c209809d0076404419688f28077003c01d81cd04ba07e207ccf6102863dea02dc0830202016c03dc1c501f1016e02d807b004a020c080805b12c604540ab8ca1196a005408141578042016c0128083020204544b1800b002a055c08189e71e41040e02d80830016008408180210106016c45e8143153e268c7c141578106008402d8f631e3a3da40f688bd0236063a08ac115068a258c00580210c9600b40af887b12ae13b40ab84810732291a0afc811064a249208ac00b00760602081c1991ef904060418101022a040c0af8159075605d4666415f8202020c0818041001605640c8411581060084080805b022a32e465a81430756040e080805b00f6328465e8b6505ee32fa080c025020205fc041802502b20084472823f12c20ffc2b682ae8203057c02d80250106045408180410042104c09088e5047e0edc4b083ff0ada10bc1578383140a18f43178805034204044c88f631ec216447af410380b6020c08a800b0206058402d8f1d1ec60bdc7b0410380b6020c010810317dd063e6fd81431bed06060e7825d03f505fe005817e80bb071401681f507a2071451b87a100ba1caa0afc05b00f502f601e80bd03760bec0af417f845600ec05ec03d02fe070405e417f831e058a01dc18104b50096012808302b60104010811502fe00ec2a88712807704540128083008200ec00581918f4a332c6678afb01f105fe08a805b004200ec65c8831004a0eac04140f98456002c5aa8805116e166c0b1403b8076009404180f902b707145aa880503e60484212887a81f303e404181590042056c09088e5047e02bc0da83fe82b7020c010802500b6056c7d0413f82860eaa07cc083021e020c012805b022a04fc07c815b82f60eaa07cc02101f104fe010805b17e63d747bd82f914d904067bc8f7b0bee3df201dc3af004b016c04180250076328403d83470202328a01dc03b004a020c02d807b068e04fc0808f2e827f0094041803b00b601ec1a380210a56040412280211e4e178436a874f0bf23cc201dc05b004a00840418f23021e3c82012c03b01060084012835b00b601ec00581591972066465a403b810600941ad805b00f600ec02d8021062a2d22081c9e717e500ee041802506b6016c03d81590042056a012c08300b60094081807b0076003c09f876e8077016c081807b004a020c01d800f0d4a162c630413f828606e2081c02500b632f46608103196a00840bd8cb9026216a45b24103804a) (ReplayFast.packedGroup 6 0x12602f804908ca10fc2488ddf004a28bc6e4404998de012413e8c5a80bf16d471c405b80d2050c02f80a7015602bc75b8dd1191e34f402d8ee91dce021477081030691021606480851ca9016e034814300be02bc6e8805b17923adc05580030062075472a8b3b04b21ab407840af80be02bc6ef805f015e029c6848069017712443e540af80be01a405780df026a018a057c05b014e02ea02dc0a703fa01a40a1805f1ba23adc0538d3d015e3b8435380630156016c774810302ad02be034814300be029c10e8003015e34f453b834701d502be05381fd00d2050c02f8eb71ba2323c0578e551dce0216248874f087e036422b882f010a09ac302860080d30344055805f00d23bec00180ed02323b7420a840f0e360d3c06a40d180d2017c067c0ab1df6029c0768edd017705640b280cf0fee1c6a034c05f0156046c0348e5901762f340d5811f015637548058c9281770344055805f00d2324c72c8edd01763bfc59d8966817702ac02f811b1baa1a9c08c8063080202ec1d18f03076e0742034c0ab024a01a45e641258156029c6a08dd5009e047e1db800502ca3b741e0812500c5046e0558ebb00bf017c055821d006e083a02fc21d006e029c41380150236087401b805f014e10f46a9411b82b2017a08cc0a70006001408c8a0b202204cc10481f680bf087401b80ab014e0652025c4dd023601ac72a805f0095046e08f8ee102361b64364880c823f1ba469e80a709ba20a47748693057208dc11c82a301b9046e26e80a7096634f202fcec900be0ae4165852d1d6d017e26e811b1dd204a402f411b823e2f24007832902363ada08fc061191d046e47584dd0d4a3b2412c805f82ba036202ccec902c2395402f806309be0b3c084811f02360ebc02c8bc882373adc08d81e71011017e0b08e551d920b3c26f8a7b02de3adc4628ee70256041c34b853303c612cc08d848d00bd05be1d7880d0db10586057816082cf188c15c86931dc50126248804882bb409464740c9819202be5208ee902920574057806282c708740b0c06b1d6d057e01080191d99057677380951dd1056e1ea8612829b228c27d8515029903d607a8ecc82af0d24773405380a604fe809802119260e7c09dc4dd00e9014e0108c9301da16a45b0898109ba316a027c0bf0016013c05688bd0185013e05f804f1dba014c59d836880a7002c649810d04b2058c0d08052809f324c086871b0406202c0638091009d042e053813a81ef0edc50640579e0200f477e806b1baa324c04b841300ae2f3442580f6812f025c78183db143e03b40d08efb2106194c01c409780c60d7429984f1179a26b408a40579926043402b8a931df5015e0358c930216068409f80971e06015c3294097821a0d7404b908900a5042e01e8efd114e287c0cd82b91e06079c349810b099a40041e6413f81b204c68418c9280fb01f4031412d88c2408a06dc021021e3aea06cc0211dfe377406c8ee5001a036c075c6f300c5036e06d80d981d6018c01080d91dfd03ae0108eff0286377426e898120122f5206dc1591dc901be18580628073377406d8ee500de018c0108eff028613744c08bd500720f6c64d85b91e31036e0378063004210f477f406f80423bfc0378ee501b3279c64d406f9e26008477f806f0b0e03ac730830f068e03641db85f71e0d01be787806f01b503ae02080eb1daa008477f8f1300de04b478c82e1143e412c0d081e703d23c1a096c0eb1daa008477f806f0b0e326c78981491e2e0bbc772834717aa2404783816f0ea209340f3886881d72ad464d406f9e1e10e4075862d00de10e40208b3b0e2503ae77f814301be3b9206dc15b00d6398206ccbd51e1e068406c81b11cc20c6476140b994be06b42a7406380c602e476d812d1922008c7658245204a11942f18225099a18f415c86210c723bda011c0b91db632440758e570046036c69f8ef308ca0c4a075c0b91db63244075824b025903ae05c8edb01d604b606d8ef281d73bb4648846501d5036e00680db08763bac1ca87bc81b700840618eeb043a26dc1ca895d01b63bd205cc8730186050c1af8ef51922025c1b4900916b1008e77680a70046004c05c87be8047029c01187b91de5008e0318edb014e3bb4230812d0016008a096c23b01d71b8c77a40b9814e004c062812d1de5025e0108eeb1dda02e476d846311f210fc1b38349099a0f3424583851a7e0e0c04b85471cae26ac77940b9843a0084775871b0172115c1a489b681733bac35881650e360fc422b8bcb08820d24817810d099a0f3469f823b017217cc280823701d60a043c1412d8f520eec77a41159dd60efc77d410b9dfa3c042a68f028207115c0168b3a8203130424040e5804a00bc01e872f01c903fe4ef829c81d300f4209812109f6277c1c1853f0e21037601e82d5033e1d5411b40d99e1e06cc5ea401b804a006a02ecefd02863b8a02bc041143e0b8429180570c6a1674472405791b215a2023c45708c200b4761402980423f1400c80371e99008e0de85008003087400080231a42006469f806b1a720d1c5be80570051008e00080211a82004c02e8d3f00461bac6a640238002011c0098d43004235046a58c4101ba3524011802d03c2079423d815d06d60e0a023c05d1a7e00040098d431a8a011c6a680d91a720ebc5be8d45017a351c2fa88b481b3)))) (q (q (ReplayFast.packedGroup 6 0x2060408003018503b608582d4813b042c06e407b8042027403d8009179901ee04e807b1925000e00187b881bb000c06e40eb80060dca073c0030239037e00181a881ab000c08b40d380060512068c003022100ae001802a819f000c41440c980062ab2062c0030c4d02060018080817f000c2f940bd80060312026c003009902ee00185a88163000c80340af80064022056c0030dbd02ae00190308153000c11a4099800608da03dc09d00f6396402080678006019a03dc09d1baa0434001809d00f63bec5498193001a3b7203dc09d004201ec72c809900ae3b7204cc003013a00840548ecd00820f6c04c40a9813a008403d80f31cb10276025809c814f000c311409d830a0564008409380420166049809d00b23c0a049c7291dd23c0c0498c9e813b00847818159013a3ba2050c00311790026004800311cd024e0498bd908c6408c4f38062813b279c64f409780061dba049c00301260084781874700b1024e01080b11e0502360128062810b087401b406980061b2202fc00312290176001823080b7000c80a4059879a1102003c003000d014e0018122809f000c64f900901462d82025c41302422d3c47240398006246c082402380a6325a008ceb7000a0cfc001874700063b9c0088e5500d618b40b38ee880232f246e88edf191e16dc0018ee300423b7440088050c46079c0d081c51dc201640f48ee8800b3adc0108edd00c63b8c773804b1ba1000e0108003017e008a001c0390152000c02d805d004a0014526805f15e9001602e8025000600e40548011000a05d473b400580ba00e40548005005e013c20980ff11c9017e5878b1b005e09041b88fa480bb00e4054800300b63b74008817501e9016e0ac804e80ab409406c4003809e05640014027804a05da001c1430006009c02d8055009d016e01b854080ab050c0018011004e006c3b38025013e08941208ca31ffe333a013c0390286000c02780270152009404f802f013a104c09088f30a7e13ea013c0110186015401c8003028602a400880050036009c0c78cb517de3da407c84df204a156480d82b90f0e20140e4841311ca08fc19b89df10ca0e0c0808916804f00e40a180030152006c012809f000a104c090823f13be0e0c27d853f02020e6447980a1004e039c135815b0cc21af42f78fa91606334202ac039000602a42c3804f0036104c0a68120809f00440614003828600440278e5500aa3adc6e880050006050477080591dd23b9c02d80631dc60ebc002800302823b8447280bd076e22d44248ede80b7012c77140558286013c72a8011007202a407a894f1ba1013e0088039015203d40a18c8f1ba2090402789a71d6d013e0a1818502c50126121857880730084011c0ad0023013c0ac8011014e00e402d804f004600bc0248143043a2cbc6c08d831afa197c26f862b1af20ae40b8870d1009013e0248143004600e4017801100b6029c002804f00ba137402a8d811b0635f432f862b057206742bf8d7880bb008c0a48011043a03f485940558006013c3798048809f008c01c802f0022029c02481431b2235d401d84228093004410e80ab014e008c01c85c5005e2a7c6ce8d9b0cbe016c0248d850a6622041db82b902ca35dc1e083bf1536024c55340498046029c0558011007200bc002815911ca104c07f8d768073029c00880ab043a09ec0a18d3d14ee008c02d80031a861bcc031834701be2df46a28d47036617dc1db82c6804701240128011014e016c01181431a7a087485a8a770072018c02a830f06322df41db81a1201500e602480250022016c011821d216a29dc26e902500720362024c011014e05b2011c011014e02ac10e8d41004a2aca008c015002202ac024804f00aa008a027c0ab002201240278efb01be008e76e80110156008c72c805700b5013e0088587019d008e02d804900460044055800507a20ebc77d8bcd009e0edc1e783071db90126011801100b602ac024802507a2018c77d837d179a0f1c02740498046005400880ab1cb2324c02d80a7000a3bf478080971dba0e540b2871b076e115c0698bcd021a1cca011c0110156413a008c14300220054024805d0c36008c6e8805f0069008e02e8049002a00440a1802300be20b4773405f80b60b840028a1f014e037c1ee842b06820d2c146886280470054011405d802a01240a1805f010a01a477480df0047017401140859ba2376c06f80fc80d300540a184df00ba018c06f808c80bb016c00a8143015604d402e405f802a0124055800300d2008c1e680750dda017a034c069002a050c0428dd109be02362598ee6810b004400a8049020a016c0348003000a015404683b70c6202146ec8ddb172e06cc2fb8dd6810b137c008805b000a110422b85f1122e08b43d14069802a050c774806900ff05640314069802a27146f0405f802a050c02d80ab00bb01740258ee68093004402d8039829e000c47e805b000a412c170835310e1004600a8011028602ac59d81568023016c024805f002a00e464a80111e0a01a403f8e5a80d3126c031805514e62f3a008c05b0072000c00281410022396c1918bce8023266c008405f8092017c00a800300b60014379806300d2326464e83490922181c2fe8457193e000c132406988ca40941a481d5099a3c6c1da904b05c204e202fc01501b1012602480bb1c95) (ReplayFast.packedGroup 6 0x5c057802f02a608ec0148b63196632b465889010cbe32ac4b180c5194a32bc26d90270c4900a60008171005e054c11d821d06be005c12580291eb23d540548099099e0ae431e80e900a500a60ac8001005e05c40a9824b047602a404c82b9063e00a4267830305d100a600b8001005e3d4c7ab842d1e79005e0108001002e00bc7a6800d02b20e546f48f350d1214ca00bc021000200bc7a680af002e3d0c3fa823b005600a46f4402b8042048404c84cd0065005e0108f2100023d0c0b883e2802301942318001005e00447a08f3f087e2bac245838507063cec79b84010cbe15342d8816b0aee17fa008c001005e019423190230b7202bc5f6400993ce3172000c021002200ac00280011d763bec7668dd5059603bc0c581ab0d4e2f32000c02b0292002400b802d000201d44b18dd8805b002400880051d6a029c06f8683178d005e00480110056001400b8ec91d6a373c05384df0316272422081ab08c6041c0898628802f005c0048011000a052401680751b9a029c34186a7172d00b60048001859e137c08481e30196000200bc009002200ac7708ed11bb20334000c0d500010026008802b000a005c031802d1d7e3b446ec82cb0316002405c402d812600e400b8063002200c4764802d02fa0362016c02d08ae110421f889906cd00c60498039002e018c002805100de3adc018804706d213341db83ad0a8e016c06c406f8596407406c802d0c96115c0c581a1035621d42d28221179101460498039002e374450c8a170ad6010e22b8461005a036201cc06f002f004400b40318056001475f8eb7008e1102008c051002200e4015803116c2263c4c9839f179e01f45e4846315d623e421f846706d20e1c021407d8056258c5e84051801200e2021c5050a4e0f4a01cc011008600e40578b60808700c40288423006100e6031807d0086024c0088031005616e453c8a7b0072117c22d8ee3118e25042018405028d01f601880051d6e322c02888f88023034c0028c8b0062034c03e809300fe2314031815913ce004203fc00508ae118c38d8eb680fb034c002802b1d7e373403e80d90c9600b409e845719161f7c054407d8062034c0028dcd00b63adc03e8323019101f600280db1915016e00280e11356322a028c063029204ea018c021000a3aec03f80210062018c01586a71df500c601080511dba00c406c802100563bec0028ebb072a214c5e681ab00f900c601080511dba0e7c0a480750062016c5e64031804200ac77d80051d760e7c0d5803101261eec254407f81a62f32028c0211dfa001475d814906be010c049839f00ea060c7804043804200ac0218efb00a2040c0109023179a033c07b8368808700840288149073e01fc044804300e902260158c9680ff0e7c0a4813b11f1014601580211dc23b746e8804389ba040c220402b805601fc028804300f628e4647407f80fe00ac02881ad0292006476b80950126029c0c5407d804204c2015c02b00a300140288bc501c23b042c380b900863adc37a807e80a30014021805b1d6d010e010804300c600140288ebb0b0e0374354404380a20014021800917890146015804300a228e406f8b6080a3010c06f8bc680870524002808900860f3c0aa83650b2a054414c8204808700841e78149000a0224021858700a2018c387827f00fa3aea028c005017201445a380e080a300fc209818903ce022c048805081eb008401280d900f2024a079c7bb013103c601080af1845033e0aa80cf031503a607481591dcd03a601b815900ba3cc2070c0051d790376231802281a32e5c4758dd8819f08ec15c8098815701f45e240658042329c65280ab01921b640578064819302ac064843d194903260108ca6815737340128186805300847938f3517c20d7401440a7859a0b446e740819bbe1b8c6eb406580ca328a03dc0371d9101ae00a80048077118c01d844080bb001400d802101d20282024c69302e21472020c04900ba010466c405d800a009409b802f00ba010467c8cf7197609dc11382cf18cd017602e8041000a009409b802f19e633e467b8c6709be1a4c15c80a680bb00840208ce4809300840208ce50082006465d8049000a009409b804100f6136c0358cf70cbe1a4c50182b9114e06840aa823b0bae0a3c02e406b800a01ec035839f004a03f407085330d2e078c0ea84170a12101425589d90e4d01ee002802f19f101ae002802f19f2136c4c080af16d901266798041800a009409b8171002a054c11d804102a206840108049007a229c0cd81dd067901260028025026e00bc6288c5700d202ac0068b5b188e03a407e835d189101060028025026e00bc0b8815103420084061804116aa20140f382b90092331465f8cc3092a0482024c171005e012440f8d0119da3414389812108ae13343084053807618a2027c013017900e64628062800b014c078807b00c60614030800500721b3409f403980a601ec078807500c60614030800509ba23e401c805300f603c403a802100d6018c0c28061000a2af406c8c970ca6013a030c03d0191015e06e834306a2094c06882a90ef617ba029c02100f6018c0af80571baa00847808053179a01ec031803d019e3bf404983cd09fe324c535865f00c2043440b82b9066212ba02bc07b01e2008472c818500ae0012003c0130102001a078c03d00cd)) (q (ReplayFast.packedGroup 5 0x21c646400d800a008401280111d9a021c007800c80230084012839f0c3600442428b3b09fe0f344c083a5179a04540eb80f711110046010802501d600365e6835d1ba900260828083000a00dc004800d1cfa006c74582cd1ffe3a12006c04b011d0026002839f010a030a002c00d0042004c0088009000a009400a8e7f002e3e6c0b88069180601ac4808d77013a3e7200bc0210012004c00a8005004a004473f8fa100821da40b88f9a802b002402e80130022005400b8f91004200240088013000a03946428057016d005e00a80110026002400280251cfa01a4600890102e23e3a00ac009002600140728011004a027c0208015049640940a984db024d005600480410022004c0028025013e039400b848b002a3ea47db88c502e2136c0a980b500da14740834015801201040088013000a009404f801f118a115c004803d00260044002802500da1a5c200838315aa18f402982b90029007e0108013001200140728011004a3eb40b88153047601a404c8c0f057201b4642901a802f00840048011002600140728c850885005604c8005004a06740cf805f009a007a009c06100110046004800d0042004400280e5004a010400980e30b7201ca009c00500ba004402080250026118c2dc844109ba00d2009c021000a01740208069002a039401280131b3a30a406b8fdd021a41240b88a931fde121c0768fe480270084002801100d2017401280d709c20d7461380f10092307a008c021000a010402e801100d203940098fbf1f8a30447e1865f004200140728fc5004a035c7dd90490fea3f0411d80c480270014072805d002a0044034846306ce0da4220843f083e149c28284ad0dee1ac401d8b13183a1864817810d0d3a091c0384011800a0094097400d801201740614009801a02c40508009004a004c0558010801300340098011001239440508e69004e2534032400d8012005c012800c802f00240058e5080270084009401180420044009c0091cd6009475d40118022002473380251d6d00460048011001b003473640118026009405080630de63732006c01d0013005c004800d002200a44f38ca0805300a40068011002e000401f89e7195232b465887f50cbe08ec38980c514b500a6000800d002e004401789e7196500460068011002d0036014800d000200bc79980171e4a136c0578bdd1e5225040b880c1076e138c0a881a10b4a3cb40b98f30805300340048f1d000200bc7998ca31e5a3ca40b881530ed208ec79780e90cbe0312004c017001a000401780ef002a05a46518cb318860354004400d816600a400b81491e9e00340ac8f370de603f2014c00102e2) (q (ReplayFast.packedGroup 4 0x3ec0024007800200dc00240018002000e00280070006007472f80850165001e001802102ca1c6c1ca806702b2030c003804f0406202c05280c70c6601da001c009004a000c0058dd100420014012800d001e01ec0758c8f06b6018c76e84dd0021003e012800d11d608ec00782248023008402a8edc801b00340108005004a0ae4007807b0022036400980631dba323c4fb8dd0801f0054002400d80420094009806317923b746e881ef191d002e0018009001602340128ee1000a009404b8bc90362003406c800f1d92062c00ac2cb1ba1003e002825901e5003601080251dba043c647400b8012000c00280251dc23b8c76f858901762f22001c0090006002c007400380420024012800d00b2005c00a8003004a010c00c838b18b5006601284632046006405d8bc6802f00240068003004a008c06e86cd0716376200ac0150006009400b80d901d603740228368802f2af455c8dd8802b0084001802500b2161c07a807916762af4040823b025a0342001c021004a01640098021004a030c00180d9002a21fc649401580420094061806700c60e1400a83c1057d0056056800b074a133404d80e7017e099a009c00b01410036004800b0019004612c8098801b0034007c0a1011900360108005004a003405185b916c2003c4628819017a) (ReplayFast.packedGroup 1 0x3000e000400280090af2002c0a587e1044d002e0018001000e00142bc816b043e0632004c0010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35007 : (runProg 6 (evenMask 217) (s35007,get4 s35007 0) p35007).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6661 := (m.poolC false [51, 57] [15] 0 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 60] [15] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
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
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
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
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h57 h68 h71 h74 h77 h99 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u7 := (R u71 Z300 71)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u115 (R u113 (R u99 Z2604 99) 113) 115)
  have u119 := (R u115 (R u113 (R u99 Z2613 99) 113) 115)
  have u123 := (R u115 (R u113 (R u99 Z2615 99) 113) 115)
  have u83 := (R u115 (R u113 (R u99 Z2617 99) 113) 115)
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
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s35007 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5143,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1216 32),Z6261,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1977,Z6993,Z1977,Z1977⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R Z7440 u77 77) u119 119),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u71 Z341 71),Z5476,(R u71 Z341 71),(R u71 Z341 71)⟩,⟨Z1389,(R Z6418 u83 83),Z1389,Z1389⟩,⟨(R Z2184 u74 74),(R Z7210 u74 74),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3331,(R Z7525 u116 116),Z3331,Z3331⟩⟩,⟨⟨Z634,Z5721,Z634,Z634⟩,⟨(R u96 Z1548 96),Z6609,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2347 u77 77),(R (R Z7290 u74 74) u123 123),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3827,(R (R Z7616 u83 83) u123 123),Z3827,Z3827⟩⟩,⟨⟨(R u68 Z1029 68),Z6040,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u115 (R u99 Z1808 99) 115),Z6921,(R u115 (R u99 Z1808 99) 115),(R u115 (R u99 Z1808 99) 115)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z7360 u123 123),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z4905,(R Z7716 u123 123),Z4905,Z4905⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z5213,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),(R Z6305 u77 77),(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R u48 Z2045 48),Z7017,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3115,(R Z7465 u77 77),Z3115,Z3115⟩⟩,⟨⟨(R u71 (R u68 Z385 68) 71),Z5555,(R u71 (R u68 Z385 68) 71),(R u71 (R u68 Z385 68) 71)⟩,⟨(R u32 Z1432 32),Z6453,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2228,(R Z7227 u74 74),Z2228,Z2228⟩,⟨Z3452,Z7549,Z3452,Z3452⟩⟩,⟨⟨Z737,Z5779,Z737,Z737⟩,⟨(R u96 Z1600 96),Z6644,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2388 112),(R Z7307 u83 83),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3877,Z7636,Z3877,Z3877⟩⟩,⟨⟨Z1095,Z6063,Z1095,Z1095⟩,⟨Z1873,(R Z6939 u77 77),Z1873,Z1873⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z7386 u116 116) u123 123),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z4927,Z7751,Z4927,Z4927⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5311,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1315,(R Z6348 u77 77),Z1315,Z1315⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R Z7175 u74 74) u83 83),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3179,(R (R Z7481 u77 77) u123 123),Z3179,Z3179⟩⟩,⟨⟨(R u3 Z517 3),Z5597,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨Z1476,Z6495,Z1476,Z1476⟩,⟨(R u112 Z2279 112),(R Z7245 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3591,(R (R Z7574 u83 83) u119 119),Z3591,Z3591⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5833,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1643 96),Z6685,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2432 112),(R Z7325 u83 83),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z4745,Z7666,Z4745,Z4745⟩⟩,⟨⟨Z1126,(R (R Z6184 u74 74) u83 83),Z1126,Z1126⟩,⟨Z1931,(R Z6957 u123 123),Z1931,Z1931⟩,⟨Z2852,(R (R Z7405 u77 77) u116 116),Z2852,Z2852⟩,⟨Z5047,Z7800,Z5047,Z5047⟩⟩⟩,⟨⟨⟨Z287,Z5408,Z287,Z287⟩,⟨Z1355,(R Z6386 u119 119),Z1355,Z1355⟩,⟨Z2144,(R (R Z7192 u74 74) u77 77),Z2144,Z2144⟩,⟨Z3229,(R Z7498 u83 83),Z3229,Z3229⟩⟩,⟨⟨(R Z559 u67 67),Z5681,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1510,Z6541,Z1510,Z1510⟩,⟨Z2315,(R (R Z7270 u74 74) u123 123),Z2315,Z2315⟩,⟨Z3686,(R Z7592 u83 83),Z3686,Z3686⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5857,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1723,(R (R Z6904 u74 74) u83 83),Z1723,Z1723⟩,⟨(R u112 Z2474 112),Z7342,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z4779,Z7692,Z4779,Z4779⟩⟩,⟨⟨Z1145,(R Z6221 u74 74),Z1145,Z1145⟩,⟨Z1957,Z6975,Z1957,Z1957⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R Z7422 u77 77) u83 83),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,⟨Z5082,Z7824,Z5082,Z5082⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5164,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u96 Z1229 96),Z6274,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2001 u7 7),(R Z6997 u119 119),(R Z2001 u7 7),(R Z2001 u7 7)⟩,⟨Z3060,(R Z7445 u77 77),Z3060,Z3060⟩⟩,⟨⟨(R u71 (R Z348 u67 67) 71),Z5489,(R u71 (R Z348 u67 67) 71),(R u71 (R Z348 u67 67) 71)⟩,⟨(R Z1409 u123 123),(R Z6422 u83 83),(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨(R Z2188 u74 74),(R Z7214 u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3339,(R Z7529 u123 123),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5731,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1558 96),Z6620,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2359 48),(R (R Z7294 u77 77) u83 83),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3831,(R (R (R Z7621 u83 83) u116 116) u123 123),Z3831,Z3831⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z6045,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1832,(R Z6926 u116 116),Z1832,Z1832⟩,⟨Z2748,Z7372,Z2748,Z2748⟩,⟨Z4910,(R Z7727 u119 119),Z4910,Z4910⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z5228,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1281,(R Z6317 u77 77),Z1281,Z1281⟩,⟨(R u112 Z2058 112),Z7021,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7469 u77 77),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u65 Z447 65),Z5577,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1446 96),Z6465,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2242,(R (R Z7232 u74 74) u116 116),Z2242,Z2242⟩,⟨Z3467,(R Z7557 u119 119),Z3467,Z3467⟩⟩,⟨⟨Z747,Z5788,Z747,Z747⟩,⟨(R u96 Z1604 96),Z6649,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2403 48),Z7312,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3881,(R Z7646 u116 116),Z3881,Z3881⟩⟩,⟨⟨Z1100,Z6081,Z1100,Z1100⟩,⟨Z1899,(R Z6943 u77 77),Z1899,Z1899⟩,⟨Z2795,(R Z7390 u123 123),Z2795,Z2795⟩,⟨Z4932,(R Z7756 u116 116),Z4932,Z4932⟩⟩⟩,⟨⟨⟨Z263,Z5353,Z263,Z263⟩,⟨Z1325,(R Z6352 u83 83),Z1325,Z1325⟩,⟨Z2116,(R Z7180 u74 74),Z2116,Z2116⟩,⟨Z3184,(R (R Z7485 u77 77) u119 119),Z3184,Z3184⟩⟩,⟨⟨(R u3 Z529 3),Z5646,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨Z1482,Z6503,Z1482,Z1482⟩,⟨(R u112 Z2286 112),(R Z7250 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3617,(R Z7578 u83 83),Z3617,Z3617⟩⟩,⟨⟨Z883,Z5841,Z883,Z883⟩,⟨(R u96 Z1647 96),(R Z6692 u119 119),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2436 112),(R Z7329 u83 83),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z4749,Z7670,Z4749,Z4749⟩⟩,⟨⟨Z1130,(R Z6192 u74 74),Z1130,Z1130⟩,⟨Z1936,(R Z6961 u83 83),Z1936,Z1936⟩,⟨Z2866,(R (R Z7409 u77 77) u123 123),Z2866,Z2866⟩,⟨Z5058,(R (R Z7806 u116 116) u123 123),Z5058,Z5058⟩⟩⟩,⟨⟨⟨Z294,Z5413,Z294,Z294⟩,⟨(R Z1359 u74 74),(R Z6396 u123 123),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2154,(R (R Z7197 u74 74) u77 77),Z2154,Z2154⟩,⟨(R (R Z3259 u119 119) u123 123),Z7504,(R (R Z3259 u119 119) u123 123),(R (R Z3259 u119 119) u123 123)⟩⟩,⟨⟨(R Z564 u67 67),Z5692,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R Z1516 u77 77),Z6549,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨Z2326,(R (R Z7274 u74 74) u119 119),Z2326,Z2326⟩,⟨Z3719,(R Z7596 u83 83),Z3719,Z3719⟩⟩,⟨⟨(R u3 Z944 3),Z5864,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z6909 u74 74),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2479 112),(R Z7347 u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z4850,Z7696,Z4850,Z4850⟩⟩,⟨⟨Z1152,(R (R Z6228 u74 74) u123 123),Z1152,Z1152⟩,⟨Z1962,Z6979,Z1962,Z1962⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7427 u77 77),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,⟨Z5101,(R (R Z7828 u119 119) u123 123),Z5101,Z5101⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5175,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1238 96),(R Z6288 u123 123),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u99 Z2014 99),Z7009,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z3077,(R (R Z7449 u77 77) u119 119),Z3077,Z3077⟩⟩,⟨⟨Z353,Z5505,Z353,Z353⟩,⟨Z1413,(R Z6432 u83 83),Z1413,Z1413⟩,⟨Z2205,(R (R Z7219 u74 74) u83 83),Z2205,Z2205⟩,⟨Z3394,Z7541,Z3394,Z3394⟩⟩,⟨⟨Z695,Z5743,Z695,Z695⟩,⟨(R u32 Z1573 32),Z6625,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2364 48),(R Z7299 u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3861,(R (R Z7625 u83 83) u123 123),Z3861,Z3861⟩⟩,⟨⟨Z1071,(R Z6050 u83 83),Z1071,Z1071⟩,⟨(R u99 Z1845 99),(R Z6930 u123 123),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z7376,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,⟨Z4916,Z7743,Z4916,Z4916⟩⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z5258,(R u68 (R Z190 u67 67) 68),(R u68 (R Z190 u67 67) 68)⟩,⟨(R Z1301 u81 81),(R Z6324 u77 77),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u112 Z2070 112),(R Z7026 u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3147,(R Z7473 u77 77),Z3147,Z3147⟩⟩,⟨⟨Z472,Z5583,Z472,Z472⟩,⟨(R u96 Z1456 96),Z6473,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2253 48),(R (R Z7236 u74 74) u123 123),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3528,(R Z7563 u119 119),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z768 71),Z5807,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u96 Z1608 96),(R (R Z6660 u116 116) u119 119),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2407 48),(R Z7316 u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z4735,(R Z7650 u123 123),Z4735,Z4735⟩⟩,⟨⟨Z1105,(R Z6095 u123 123),Z1105,Z1105⟩,⟨(R (R Z1920 u97 97) u117 117),Z6947,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7396,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,⟨Z4936,Z7760,Z4936,Z4936⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5362,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1335,Z6363,Z1335,Z1335⟩,⟨(R (R Z2133 u97 97) u121 121),(R (R Z7184 u74 74) u119 119),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3193,(R Z7489 u83 83),Z3193,Z3193⟩⟩,⟨⟨Z541,Z5661,Z541,Z541⟩,⟨Z1486,(R Z6512 u116 116),Z1486,Z1486⟩,⟨Z2301,(R Z7254 u74 74),Z2301,Z2301⟩,⟨Z3654,(R Z7583 u83 83),Z3654,Z3654⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5846,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1652 96),(R Z6704 u123 123),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2462 48),Z7333,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z4769,(R (R Z7676 u116 116) u123 123),Z4769,Z4769⟩⟩,⟨⟨Z1137,(R Z6204 u74 74),Z1137,Z1137⟩,⟨Z1945,(R Z6966 u83 83),Z1945,Z1945⟩,⟨(R Z2892 u116 116),(R (R Z7413 u77 77) u83 83),(R Z2892 u116 116),(R Z2892 u116 116)⟩,⟨Z5064,Z7816,Z5064,Z5064⟩⟩⟩,⟨⟨⟨Z299,Z5427,Z299,Z299⟩,⟨Z1370,(R Z6402 u83 83),Z1370,Z1370⟩,⟨Z2164,(R (R Z7201 u74 74) u77 77),Z2164,Z2164⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7511,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z591 u4 4),Z5698,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1523 32),Z6560,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2333,(R (R Z7278 u74 74) u116 116),Z2333,Z2333⟩,⟨Z3741,(R (R Z7608 u83 83) u119 119),Z3741,Z3741⟩⟩,⟨⟨Z993,Z5868,Z993,Z993⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z6913 u74 74) u119 119),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2484 112),(R Z7351 u123 123),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z4871,(R Z7708 u119 119),Z4871,Z4871⟩⟩,⟨⟨(R Z1172 u7 7),(R Z6241 u83 83),(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z1969,Z6984,Z1969,Z1969⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7431 u77 77),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,⟨Z5112,(R Z7832 u123 123),Z5112,Z5112⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z178 68),Z5189,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R u96 Z1245 96),(R (R Z6299 u77 77) u83 83),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2035 48),Z7013,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3103 u116 116) u123 123),(R Z7461 u77 77),(R (R Z3103 u116 116) u123 123),(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨(R (R Z378 u4 4) u7 7),Z5537,(R (R Z378 u4 4) u7 7),(R (R Z378 u4 4) u7 7)⟩,⟨(R u32 Z1424 32),(R (R Z6444 u83 83) u123 123),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u99 Z2217 99),(R (R (R Z7223 u74 74) u83 83) u119 119),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3432,Z7545,Z3432,Z3432⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5749,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u32 Z1578 32),Z6636,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2378 112),(R (R Z7303 u77 77) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3873,(R Z7631 u83 83),Z3873,Z3873⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z6056,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u99 (R u68 Z1853 68) 99),(R Z6934 u77 77),(R u99 (R u68 Z1853 68) 99),(R u99 (R u68 Z1853 68) 99)⟩,⟨Z2774,Z7380,Z2774,Z2774⟩,⟨Z4922,Z7747,Z4922,Z4922⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5297,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1306 u81 81) u121 121),(R Z6340 u77 77),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2083,(R Z7033 u119 119),Z2083,Z2083⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R (R Z7477 u77 77) u116 116) u123 123),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5589,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1466,Z6484,Z1466,Z1466⟩,⟨(R u112 Z2269 112),(R Z7241 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3542,(R Z7570 u83 83),Z3542,Z3542⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5814,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1636 32),(R Z6672 u116 116),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2428 112),(R Z7320 u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z4740,Z7662,Z4740,Z4740⟩⟩,⟨⟨Z1121,(R Z6172 u74 74),Z1121,Z1121⟩,⟨Z1925,Z6952,Z1925,Z1925⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7400 u77 77),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,⟨Z5015,(R Z7768 u123 123),Z5015,Z5015⟩⟩⟩,⟨⟨⟨Z282,Z5386,Z282,Z282⟩,⟨Z1342,(R Z6377 u116 116),Z1342,Z1342⟩,⟨Z2138,(R (R Z7188 u74 74) u77 77),Z2138,Z2138⟩,⟨Z3208,(R Z7494 u83 83),Z3208,Z3208⟩⟩,⟨⟨Z548,Z5669,Z548,Z548⟩,⟨Z1501,(R Z6520 u119 119),Z1501,Z1501⟩,⟨Z2308,(R (R Z7266 u74 74) u116 116),Z2308,Z2308⟩,⟨Z3672,(R Z7587 u83 83),Z3672,Z3672⟩⟩,⟨⟨Z923,Z5853,Z923,Z923⟩,⟨(R u96 Z1656 96),(R Z6712 u123 123),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2469 48),Z7338,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z4775,(R Z7687 u123 123),Z4775,Z4775⟩⟩,⟨⟨Z1141,(R (R Z6211 u74 74) u116 116),Z1141,Z1141⟩,⟨Z1953,(R Z6970 u83 83),Z1953,Z1953⟩,⟨Z2962,(R (R Z7418 u77 77) u83 83),Z2962,Z2962⟩,⟨Z5070,(R Z7820 u116 116),Z5070,Z5070⟩⟩⟩,⟨⟨⟨(R u71 Z334 71),Z5459,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1376,(R Z6409 u83 83),Z1376,Z1376⟩,⟨Z2170,(R Z7205 u74 74),Z2170,Z2170⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7516 u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z614 u74 74),Z5704,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1534 32),Z6602,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2343 u77 77),(R (R Z7282 u74 74) u116 116),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3761,(R (R Z7612 u83 83) u116 116),Z3761,Z3761⟩⟩,⟨⟨Z1004,Z5872,Z1004,Z1004⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z6917 u77 77),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨Z2646,(R Z7356 u116 116),Z2646,Z2646⟩,⟨Z4900,(R Z7712 u116 116),Z4900,Z4900⟩⟩,⟨⟨Z1201,Z6245,Z1201,Z1201⟩,⟨Z1973,(R Z6988 u119 119),Z1973,Z1973⟩,⟨Z3009,(R Z7436 u77 77),Z3009,Z3009⟩,⟨Z5129,(R (R Z7851 u119 119) u123 123),Z5129,Z5129⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5147,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1218 32),Z6262,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1980,Z6994,Z1980,Z1980⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7441 u77 77),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u71 Z342 71),Z5477,(R u71 Z342 71),(R u71 Z342 71)⟩,⟨Z1398,(R Z6419 u83 83),Z1398,Z1398⟩,⟨(R Z2185 u74 74),(R (R Z7211 u74 74) u119 119),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3333,Z7526,Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5723,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1549 96),Z6612,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2349 48),(R Z7291 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3828,(R Z7617 u83 83),Z3828,Z3828⟩⟩,⟨⟨(R (R Z1037 u83 83) u116 116),(R Z6041 u77 77),(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨(R u99 (R (R Z1813 u67 67) u97 97) 99),Z6922,(R u99 (R (R Z1813 u67 67) u97 97) 99),(R u99 (R (R Z1813 u67 67) u97 97) 99)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7361,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z4906,Z7717,Z4906,Z4906⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z5221,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z6307 u77 77),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2047 48),(R Z7018 u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3121,(R (R Z7466 u77 77) u123 123),Z3121,Z3121⟩⟩,⟨⟨(R u71 (R u68 Z386 68) 71),Z5557,(R u71 (R u68 Z386 68) 71),(R u71 (R u68 Z386 68) 71)⟩,⟨(R u96 Z1440 96),Z6455,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u99 Z2230 99),(R Z7228 u74 74),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3456,(R Z7550 u123 123),Z3456,Z3456⟩⟩,⟨⟨Z743,Z5780,Z743,Z743⟩,⟨(R u96 Z1601 96),(R Z6646 u123 123),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2389 112),Z7308,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3878,Z7640,Z3878,Z3878⟩⟩,⟨⟨Z1096,Z6064,Z1096,Z1096⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R Z6940 u77 77) u116 116),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7387 u116 116),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z4928,(R Z7752 u123 123),Z4928,Z4928⟩⟩⟩,⟨⟨⟨Z247,Z5312,Z247,Z247⟩,⟨Z1316,(R Z6349 u83 83),Z1316,Z1316⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z7176 u74 74),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3180,(R Z7482 u77 77),Z3180,Z3180⟩⟩,⟨⟨Z518,Z5624,Z518,Z518⟩,⟨Z1477,Z6496,Z1477,Z1477⟩,⟨(R u112 Z2280 112),(R (R Z7246 u74 74) u123 123),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3614,(R Z7575 u83 83),Z3614,Z3614⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5834,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1644 96),Z6688,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2433 112),(R (R Z7326 u83 83) u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z4746,(R Z7667 u116 116),Z4746,Z4746⟩⟩,⟨⟨Z1127,(R Z6185 u74 74),Z1127,Z1127⟩,⟨Z1932,Z6958,Z1932,Z1932⟩,⟨Z2853,(R Z7406 u77 77),Z2853,Z2853⟩,⟨Z5053,(R Z7801 u123 123),Z5053,Z5053⟩⟩⟩,⟨⟨⟨Z288,Z5409,Z288,Z288⟩,⟨(R Z1356 u74 74),(R Z6388 u119 119),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2145,(R (R Z7194 u74 74) u77 77),Z2145,Z2145⟩,⟨Z3234,(R (R Z7499 u83 83) u123 123),Z3234,Z3234⟩⟩,⟨⟨(R Z560 u67 67),Z5682,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R Z1513 u77 77),(R Z6545 u116 116),(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨Z2316,(R Z7271 u74 74),Z2316,Z2316⟩,⟨Z3708,(R (R Z7593 u83 83) u119 119),Z3708,Z3708⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5859,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z6905 u74 74),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2475 112),Z7343,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z4783,(R Z7693 u119 119),Z4783,Z4783⟩⟩,⟨⟨Z1146,(R Z6224 u74 74),Z1146,Z1146⟩,⟨Z1958,(R Z6976 u116 116),Z1958,Z1958⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7423 u77 77),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,⟨Z5087,(R Z7825 u123 123),Z5087,Z5087⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5168,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u96 Z1232 96),Z6276,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2002 u7 7) u35 35),Z6998,(R (R Z2002 u7 7) u35 35),(R (R Z2002 u7 7) u35 35)⟩,⟨Z3061,(R Z7446 u77 77),Z3061,Z3061⟩⟩,⟨⟨(R u71 (R Z349 u67 67) 71),Z5497,(R u71 (R Z349 u67 67) 71),(R u71 (R Z349 u67 67) 71)⟩,⟨(R (R Z1410 u83 83) u123 123),(R Z6423 u83 83),(R (R Z1410 u83 83) u123 123),(R (R Z1410 u83 83) u123 123)⟩,⟨Z2189,(R (R Z7215 u74 74) u83 83),Z2189,Z2189⟩,⟨Z3340,Z7530,Z3340,Z3340⟩⟩,⟨⟨Z671,Z5738,Z671,Z671⟩,⟨(R u96 Z1559 96),(R Z6621 u123 123),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2360 48),(R Z7295 u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3832,(R (R Z7622 u83 83) u116 116),Z3832,Z3832⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z6046,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R Z1840 u4 4) u35 35),Z6927,(R (R Z1840 u4 4) u35 35),(R (R Z1840 u4 4) u35 35)⟩,⟨Z2749,(R Z7373 u119 119),Z2749,Z2749⟩,⟨Z4912,(R Z7730 u123 123),Z4912,Z4912⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z5231,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1283,(R Z6319 u77 77),Z1283,Z1283⟩,⟨(R u112 Z2061 112),(R Z7022 u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R Z7470 u77 77) u119 119),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u65 Z452 65),Z5580,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1450 96),Z6467,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2243 48),(R Z7233 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3510,(R Z7559 u123 123),Z3510,Z3510⟩⟩,⟨⟨(R Z748 u7 7),Z5791,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨(R u96 Z1605 96),Z6650,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2404 48),Z7313,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3884,Z7647,Z3884,Z3884⟩⟩,⟨⟨Z1101,Z6084,Z1101,Z1101⟩,⟨Z1906,(R (R Z6944 u77 77) u123 123),Z1906,Z1906⟩,⟨Z2796,Z7391,Z2796,Z2796⟩,⟨Z4933,(R (R Z7757 u116 116) u123 123),Z4933,Z4933⟩⟩⟩,⟨⟨⟨Z267,Z5358,Z267,Z267⟩,⟨Z1327,Z6353,Z1327,Z1327⟩,⟨Z2122,(R Z7181 u74 74),Z2122,Z2122⟩,⟨Z3189,(R (R Z7486 u77 77) u123 123),Z3189,Z3189⟩⟩,⟨⟨(R u3 Z530 3),Z5649,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨Z1483,Z6504,Z1483,Z1483⟩,⟨(R u112 Z2287 112),(R (R Z7251 u74 74) u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3619,(R Z7580 u83 83),Z3619,Z3619⟩⟩,⟨⟨Z894,Z5842,Z894,Z894⟩,⟨(R u96 Z1648 96),(R (R Z6696 u119 119) u123 123),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2437 112),(R (R Z7330 u83 83) u123 123),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z4751,(R Z7671 u123 123),Z4751,Z4751⟩⟩,⟨⟨Z1131,(R Z6193 u74 74),Z1131,Z1131⟩,⟨Z1937,(R Z6963 u83 83),Z1937,Z1937⟩,⟨(R (R Z2887 u116 116) u119 119),(R Z7410 u77 77),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩,⟨Z5059,(R Z7807 u116 116),Z5059,Z5059⟩⟩⟩,⟨⟨⟨Z295,Z5414,Z295,Z295⟩,⟨Z1360,Z6398,Z1360,Z1360⟩,⟨Z2156,(R (R (R Z7198 u74 74) u77 77) u119 119),Z2156,Z2156⟩,⟨(R Z3260 u123 123),Z7505,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z565,Z5693,Z565,Z565⟩,⟨(R u32 Z1520 32),Z6552,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2327,(R Z7275 u74 74),Z2327,Z2327⟩,⟨Z3733,(R Z7605 u83 83),Z3733,Z3733⟩⟩,⟨⟨(R u3 Z953 3),Z5865,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1749,(R Z6910 u74 74),Z1749,Z1749⟩,⟨(R u112 Z2480 112),Z7348,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z4854,Z7705,Z4854,Z4854⟩⟩,⟨⟨Z1159,(R Z6236 u77 77),Z1159,Z1159⟩,⟨Z1963,(R Z6980 u123 123),Z1963,Z1963⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z7428 u77 77) u116 116),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,⟨Z5102,(R Z7829 u119 119),Z5102,Z5102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5181,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1241 96),Z6292,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z7010 u116 116),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z3078,(R Z7450 u77 77),Z3078,Z3078⟩⟩,⟨⟨(R (R Z374 u4 4) u7 7),Z5506,(R (R Z374 u4 4) u7 7),(R (R Z374 u4 4) u7 7)⟩,⟨(R u32 Z1414 32),(R (R Z6436 u83 83) u119 119),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2208,(R (R Z7220 u74 74) u83 83),Z2208,Z2208⟩,⟨Z3395,(R Z7542 u119 119),Z3395,Z3395⟩⟩,⟨⟨Z697,Z5744,Z697,Z697⟩,⟨(R u32 Z1574 32),Z6627,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2375 112),(R Z7300 u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3862,(R (R Z7627 u83 83) u119 119),Z3862,Z3862⟩⟩,⟨⟨Z1076,(R Z6051 u83 83),Z1076,Z1076⟩,⟨(R u99 Z1846 99),Z6931,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z7377 u116 116),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,⟨Z4919,(R Z7744 u119 119),Z4919,Z4919⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z5259,(R u68 (R Z191 u67 67) 68),(R u68 (R Z191 u67 67) 68)⟩,⟨(R (R Z1302 u81 81) u121 121),(R (R Z6328 u77 77) u116 116),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u112 Z2071 112),(R Z7027 u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7474 u77 77) u116 116),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z475,Z5584,Z475,Z475⟩,⟨(R u96 Z1457 96),Z6476,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2254 48),(R Z7237 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3530,(R Z7566 u123 123),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z770 71),Z5809,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u32 Z1628 32),(R Z6661 u116 116),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2408 48),Z7317,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z4736,Z7651,Z4736,Z4736⟩⟩,⟨⟨Z1114,(R Z6096 u123 123),Z1114,Z1114⟩,⟨(R (R Z1922 u97 97) u117 117),Z6948,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7397 u123 123),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,⟨Z4960,(R Z7763 u119 119),Z4960,Z4960⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5368,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1337,Z6372,Z1337,Z1337⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7185 u74 74),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3202,(R Z7490 u83 83),Z3202,Z3202⟩⟩,⟨⟨Z542,Z5662,Z542,Z542⟩,⟨Z1489,Z6516,Z1489,Z1489⟩,⟨Z2302,(R (R Z7255 u74 74) u123 123),Z2302,Z2302⟩,⟨Z3656,(R (R Z7584 u83 83) u119 119),Z3656,Z3656⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5848,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1653 96),Z6705,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2464 48),Z7335,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z4770,(R Z7682 u119 119),Z4770,Z4770⟩⟩,⟨⟨Z1138,(R Z6205 u74 74),Z1138,Z1138⟩,⟨Z1948,(R (R Z6967 u83 83) u119 119),Z1948,Z1948⟩,⟨Z2946,(R (R Z7415 u77 77) u83 83),Z2946,Z2946⟩,⟨Z5065,(R Z7817 u123 123),Z5065,Z5065⟩⟩⟩,⟨⟨⟨(R u71 Z328 71),Z5429,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1373,(R Z6404 u83 83),Z1373,Z1373⟩,⟨Z2165,(R (R Z7202 u74 74) u83 83),Z2165,Z2165⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7512,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u68 Z599 68),Z5699,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u32 Z1530 32),(R Z6563 u123 123),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2335,(R (R (R Z7279 u74 74) u116 116) u119 119),Z2335,Z2335⟩,⟨Z3758,(R Z7609 u83 83),Z3758,Z3758⟩⟩,⟨⟨Z996,Z5869,Z996,Z996⟩,⟨(R Z1760 u97 97),(R Z6914 u74 74),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2485 112),Z7352,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z4875,Z7709,Z4875,Z4875⟩⟩,⟨⟨(R u71 Z1177 71),(R Z6242 u83 83),(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨Z1970,Z6985,Z1970,Z1970⟩,⟨(R Z2998 u114 114),(R (R Z7432 u77 77) u123 123),(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z5114,(R (R Z7833 u116 116) u119 119),Z5114,Z5114⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z179 68),Z5190,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R u96 Z1247 96),(R (R Z6300 u77 77) u83 83),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2038 48),(R Z7014 u123 123),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3105,(R (R Z7462 u77 77) u116 116),Z3105,Z3105⟩⟩,⟨⟨(R Z379 u4 4),Z5538,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1426 32),(R Z6448 u83 83),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2219,(R (R Z7224 u74 74) u83 83),Z2219,Z2219⟩,⟨Z3433,(R Z7546 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R Z721 u77 77),Z5751,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1580 32),(R Z6640 u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2385 112),(R Z7304 u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3874,(R (R Z7632 u83 83) u123 123),Z3874,Z3874⟩⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z6060,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R u68 Z1857 68),(R Z6935 u77 77),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2775,(R Z7381 u123 123),Z2775,Z2775⟩,⟨Z4923,(R Z7748 u116 116),Z4923,Z4923⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5302,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,(R (R Z6341 u77 77) u123 123),Z1307,Z1307⟩,⟨Z2084,Z7035,Z2084,Z2084⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z7478 u77 77) u116 116),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5593,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1471,(R Z6488 u123 123),Z1471,Z1471⟩,⟨(R u112 Z2273 112),(R (R Z7242 u74 74) u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3564,(R Z7571 u83 83),Z3564,Z3564⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5815,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1637 32),(R Z6676 u119 119),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2429 112),(R Z7321 u83 83),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z4742,(R Z7663 u119 119),Z4742,Z4742⟩⟩,⟨⟨Z1122,(R (R Z6176 u74 74) u77 77),Z1122,Z1122⟩,⟨Z1927,(R Z6953 u116 116),Z1927,Z1927⟩,⟨Z2840,(R Z7401 u77 77),Z2840,Z2840⟩,⟨Z5028,(R Z7797 u116 116),Z5028,Z5028⟩⟩⟩,⟨⟨⟨Z283,Z5389,Z283,Z283⟩,⟨Z1348,(R Z6380 u116 116),Z1348,Z1348⟩,⟨Z2140,(R (R (R Z7189 u74 74) u77 77) u83 83),Z2140,Z2140⟩,⟨Z3210,(R (R Z7495 u83 83) u116 116),Z3210,Z3210⟩⟩,⟨⟨Z550,Z5671,Z550,Z550⟩,⟨Z1503,Z6524,Z1503,Z1503⟩,⟨Z2312,(R Z7267 u74 74),Z2312,Z2312⟩,⟨Z3675,(R Z7589 u83 83),Z3675,Z3675⟩⟩,⟨⟨Z926,Z5854,Z926,Z926⟩,⟨(R u96 Z1657 96),(R Z6901 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2471 48),(R Z7339 u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z4776,Z7689,Z4776,Z4776⟩⟩,⟨⟨Z1142,(R (R Z6212 u74 74) u116 116),Z1142,Z1142⟩,⟨Z1954,Z6971,Z1954,Z1954⟩,⟨Z2965,(R (R (R Z7419 u77 77) u83 83) u119 119),Z2965,Z2965⟩,⟨Z5072,(R (R Z7821 u116 116) u123 123),Z5072,Z5072⟩⟩⟩,⟨⟨⟨(R u71 Z335 71),Z5462,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨Z1378,(R Z6411 u83 83),Z1378,Z1378⟩,⟨Z2176,(R Z7207 u74 74),Z2176,Z2176⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7518 u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z621,Z5706,Z621,Z621⟩,⟨(R u32 Z1535 32),Z6604,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2344 u77 77),(R Z7284 u74 74),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3762,(R Z7613 u83 83),Z3762,Z3762⟩⟩,⟨⟨(R Z1014 u4 4),Z5934,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u99 Z1796 99),Z6918,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2647,Z7357,Z2647,Z2647⟩,⟨Z4901,Z7713,Z4901,Z4901⟩⟩,⟨⟨(R u32 Z1209 32),Z6248,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1974,Z6989,Z1974,Z1974⟩,⟨Z3018,(R Z7437 u77 77),Z3018,Z3018⟩,Z5134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5160,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1219 32),Z6266,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1991,(R Z6995 u116 116),Z1991,Z1991⟩,⟨Z3052,(R (R Z7442 u77 77) u123 123),Z3052,Z3052⟩⟩,⟨⟨(R u71 Z346 71),Z5480,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R Z1407 u83 83),(R Z6420 u83 83),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R Z2186 u74 74),(R Z7212 u74 74),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3335,(R Z7527 u119 119),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5724,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1556 96),(R Z6616 u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2350 48),(R (R Z7292 u74 74) u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3829,(R (R Z7618 u83 83) u116 116),Z3829,Z3829⟩⟩,⟨⟨Z1042,(R Z6043 u77 77),Z1042,Z1042⟩,⟨Z1818,Z6924,Z1818,Z1818⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7370,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z4907,(R (R Z7719 u116 116) u119 119),Z4907,Z4907⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z5225,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z6308 u77 77),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2048 48),Z7019,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R Z7467 u77 77),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u68 Z391 68),Z5566,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u96 Z1444 96),Z6456,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u99 Z2233 99),(R Z7230 u74 74),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3460,Z7551,Z3460,Z3460⟩⟩,⟨⟨(R Z745 u7 7),Z5785,(R Z745 u7 7),(R Z745 u7 7)⟩,⟨(R u96 Z1602 96),(R Z6647 u123 123),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2390 112),Z7309,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3879,Z7644,Z3879,Z3879⟩⟩,⟨⟨Z1098,Z6072,Z1098,Z1098⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6941 u77 77),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7388 u119 119),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z4929,Z7753,Z4929,Z4929⟩⟩⟩,⟨⟨⟨Z261,Z5323,Z261,Z261⟩,⟨Z1317,(R Z6350 u83 83),Z1317,Z1317⟩,⟨Z2110,(R Z7177 u74 74),Z2110,Z2110⟩,⟨Z3181,(R (R Z7483 u77 77) u119 119),Z3181,Z3181⟩⟩,⟨⟨Z519,Z5643,Z519,Z519⟩,⟨Z1478,Z6501,Z1478,Z1478⟩,⟨(R u112 Z2281 112),(R Z7247 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3615,(R (R Z7576 u83 83) u123 123),Z3615,Z3615⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5835,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1645 96),(R Z6689 u119 119),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2434 112),(R Z7327 u83 83),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z4747,Z7668,Z4747,Z4747⟩⟩,⟨⟨Z1128,(R Z6186 u74 74),Z1128,Z1128⟩,⟨Z1933,(R Z6959 u83 83),Z1933,Z1933⟩,⟨Z2864,(R (R Z7407 u77 77) u119 119),Z2864,Z2864⟩,⟨Z5056,Z7802,Z5056,Z5056⟩⟩⟩,⟨⟨⟨Z289,Z5410,Z289,Z289⟩,⟨(R Z1357 u74 74),Z6389,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2146,(R (R Z7195 u74 74) u77 77),Z2146,Z2146⟩,⟨Z3235,(R Z7500 u83 83),Z3235,Z3235⟩⟩,⟨⟨(R Z562 u67 67),Z5684,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1514,(R Z6547 u116 116),Z1514,Z1514⟩,⟨Z2318,(R (R Z7272 u74 74) u116 116),Z2318,Z2318⟩,⟨Z3710,(R Z7594 u83 83),Z3710,Z3710⟩⟩,⟨⟨Z941,Z5862,Z941,Z941⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z6906 u74 74),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2477 112),Z7345,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z4812,Z7694,Z4812,Z4812⟩⟩,⟨⟨Z1147,(R (R Z6225 u74 74) u123 123),Z1147,Z1147⟩,⟨Z1959,Z6977,Z1959,Z1959⟩,⟨Z2988,(R Z7424 u77 77),Z2988,Z2988⟩,⟨Z5096,Z7826,Z5096,Z5096⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5171,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u96 Z1235 96),(R Z6280 u119 119),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u99 Z2004 99),(R Z6999 u123 123),(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z3073,(R (R Z7447 u77 77) u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u71 (R Z351 u67 67) 71),Z5501,(R u71 (R Z351 u67 67) 71),(R u71 (R Z351 u67 67) 71)⟩,⟨(R (R Z1411 u83 83) u123 123),(R Z6424 u83 83),(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨Z2192,(R (R Z7216 u74 74) u83 83),Z2192,Z2192⟩,⟨Z3341,Z7539,Z3341,Z3341⟩⟩,⟨⟨Z676,Z5741,Z676,Z676⟩,⟨(R u96 Z1560 96),(R Z6623 u123 123),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2361 48),(R Z7296 u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3859,(R (R Z7623 u83 83) u119 119),Z3859,Z3859⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z6048,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R Z1843 u4 4) u35 35),(R Z6928 u119 119),(R (R Z1843 u4 4) u35 35),(R (R Z1843 u4 4) u35 35)⟩,⟨Z2750,Z7374,Z2750,Z2750⟩,⟨Z4913,Z7741,Z4913,Z4913⟩⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z5234,(R u68 (R Z188 u67 67) 68),(R u68 (R Z188 u67 67) 68)⟩,⟨Z1286,(R Z6320 u77 77),Z1286,Z1286⟩,⟨(R u112 Z2064 112),(R (R Z7023 u116 116) u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3134,(R Z7471 u77 77),Z3134,Z3134⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z5581,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R u96 Z1451 96),Z6468,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2247 48),(R (R Z7234 u74 74) u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3512,(R Z7561 u119 119),Z3512,Z3512⟩⟩,⟨⟨(R Z749 u7 7),Z5792,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u96 Z1606 96),Z6652,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2405 48),(R Z7314 u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z4733,(R Z7648 u119 119),Z4733,Z4733⟩⟩,⟨⟨Z1102,(R Z6088 u119 119),Z1102,Z1102⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6945 u77 77),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2797,(R (R Z7393 u119 119) u123 123),Z2797,Z2797⟩,⟨Z4934,(R Z7758 u116 116),Z4934,Z4934⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5359,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1329,Z6356,Z1329,Z1329⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7182 u74 74) u116 116),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3190,(R Z7487 u77 77),Z3190,Z3190⟩⟩,⟨⟨(R u3 Z532 3),Z5652,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨Z1484,Z6506,Z1484,Z1484⟩,⟨Z2295,(R Z7252 u74 74),Z2295,Z2295⟩,⟨Z3620,(R Z7581 u83 83),Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z5843,(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨(R u96 Z1649 96),(R Z6697 u119 119),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2457 48),(R Z7331 u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z4761,Z7672,Z4761,Z4761⟩⟩,⟨⟨Z1133,(R Z6196 u74 74),Z1133,Z1133⟩,⟨Z1941,(R Z6964 u83 83),Z1941,Z1941⟩,⟨(R (R Z2888 u116 116) u119 119),(R (R Z7411 u77 77) u83 83),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩,⟨Z5060,(R Z7810 u123 123),Z5060,Z5060⟩⟩⟩,⟨⟨⟨Z296,Z5416,Z296,Z296⟩,⟨Z1364,Z6400,Z1364,Z1364⟩,⟨Z2159,(R (R Z7199 u74 74) u77 77),Z2159,Z2159⟩,⟨(R (R Z3262 u119 119) u123 123),(R Z7508 u119 119),(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨Z588,Z5694,Z588,Z588⟩,⟨(R u32 Z1521 32),(R Z6556 u119 119),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2329,(R (R Z7276 u74 74) u123 123),Z2329,Z2329⟩,⟨Z3735,(R (R Z7606 u83 83) u116 116),Z3735,Z3735⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5866,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1753,(R (R Z6911 u74 74) u116 116),Z1753,Z1753⟩,⟨(R u112 Z2481 112),(R Z7349 u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z4857,(R Z7706 u116 116),Z4857,Z4857⟩⟩,⟨⟨Z1161,Z6237,Z1161,Z1161⟩,⟨Z1967,Z6981,Z1967,Z1967⟩,⟨(R Z2995 u121 121),(R Z7429 u77 77),(R Z2995 u121 121),(R Z2995 u121 121)⟩,⟨Z5109,(R Z7830 u123 123),Z5109,Z5109⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5182,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u96 Z1242 96),(R Z6296 u77 77),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z7011,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R (R Z3099 u116 116) u123 123),(R (R Z7451 u77 77) u123 123),(R (R Z3099 u116 116) u123 123),(R (R Z3099 u116 116) u123 123)⟩⟩,⟨⟨(R (R Z375 u4 4) u7 7),Z5508,(R (R Z375 u4 4) u7 7),(R (R Z375 u4 4) u7 7)⟩,⟨(R u32 Z1419 32),(R Z6440 u83 83),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2211 u35 35),(R (R (R Z7221 u74 74) u83 83) u116 116),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3397,Z7543,Z3397,Z3397⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5745,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u32 Z1576 32),Z6628,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2376 112),(R (R Z7301 u77 77) u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3863,(R (R (R Z7628 u83 83) u119 119) u123 123),Z3863,Z3863⟩⟩,⟨⟨Z1082,(R Z6052 u83 83),Z1082,Z1082⟩,⟨(R u99 (R u68 Z1848 68) 99),(R Z6932 u77 77),(R u99 (R u68 Z1848 68) 99),(R u99 (R u68 Z1848 68) 99)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z7378,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,⟨Z4920,Z7745,Z4920,Z4920⟩⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z5261,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R (R Z1304 u81 81) u121 121),(R Z6332 u77 77),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u112 Z2073 112),(R Z7031 u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R (R Z7475 u77 77) u116 116) u119 119),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z478,Z5585,Z478,Z478⟩,⟨(R u96 Z1458 96),(R Z6480 u119 119),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2259 48),(R Z7238 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3531,(R Z7567 u83 83),Z3531,Z3531⟩⟩,⟨⟨(R Z773 u77 77),Z5810,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u32 Z1630 32),(R Z6664 u116 116),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2410 48),(R Z7318 u123 123),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z4737,Z7660,Z4737,Z4737⟩⟩,⟨⟨Z1116,Z6100,Z1116,Z1116⟩,⟨(R (R Z1923 u97 97) u117 117),Z6949,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R Z7398 u77 77) u83 83),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,⟨Z5001,(R Z7766 u123 123),Z5001,Z5001⟩⟩⟩,⟨⟨⟨Z276,Z5372,Z276,Z276⟩,⟨Z1338,Z6373,Z1338,Z1338⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z7186 u74 74) u123 123),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3206,(R Z7491 u83 83),Z3206,Z3206⟩⟩,⟨⟨Z544,Z5667,Z544,Z544⟩,⟨Z1497,(R Z6517 u119 119),Z1497,Z1497⟩,⟨Z2304,(R Z7256 u74 74),Z2304,Z2304⟩,⟨Z3658,(R Z7585 u83 83),Z3658,Z3658⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5849,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1654 96),Z6708,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2465 48),Z7336,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z4773,(R Z7685 u123 123),Z4773,Z4773⟩⟩,⟨⟨Z1139,(R Z6208 u74 74),Z1139,Z1139⟩,⟨Z1950,(R Z6968 u83 83),Z1950,Z1950⟩,⟨Z2958,(R (R Z7416 u77 77) u83 83),Z2958,Z2958⟩,⟨Z5066,(R Z7818 u116 116),Z5066,Z5066⟩⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5453,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1374,(R Z6406 u83 83),Z1374,Z1374⟩,⟨Z2167,(R Z7203 u74 74),Z2167,Z2167⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7514,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u68 Z600 68),Z5700,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u32 Z1532 32),(R Z6564 u123 123),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2338,(R (R Z7280 u74 74) u116 116),Z2338,Z2338⟩,⟨Z3759,(R (R Z7610 u83 83) u123 123),Z3759,Z3759⟩⟩,⟨⟨Z998,Z5870,Z998,Z998⟩,⟨(R (R Z1761 u97 97) u114 114),(R (R Z6915 u74 74) u123 123),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u112 Z2487 112),Z7354,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z4892,(R Z7710 u123 123),Z4892,Z4892⟩⟩,⟨⟨(R u71 Z1188 71),(R Z6243 u83 83),(R u71 Z1188 71),(R u71 Z1188 71)⟩,⟨Z1971,(R Z6986 u116 116),Z1971,Z1971⟩,⟨Z3005,(R Z7433 u77 77),Z3005,Z3005⟩,⟨Z5123,(R (R Z7839 u116 116) u119 119),Z5123,Z5123⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z180 68),Z5191,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1254,(R Z6301 u77 77),Z1254,Z1254⟩,⟨(R u48 Z2039 48),Z7015,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3108,(R Z7463 u77 77),Z3108,Z3108⟩⟩,⟨⟨(R u71 (R u68 Z380 68) 71),Z5540,(R u71 (R u68 Z380 68) 71),(R u71 (R u68 Z380 68) 71)⟩,⟨(R u32 Z1430 32),Z6449,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u99 Z2224 99),(R (R (R Z7225 u74 74) u83 83) u123 123),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3434,Z7547,Z3434,Z3434⟩⟩,⟨⟨(R Z723 u74 74),Z5752,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1581 32),Z6641,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2386 112),(R (R Z7305 u77 77) u123 123),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3875,Z7633,Z3875,Z3875⟩⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z6061,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R u68 Z1859 68),(R Z6936 u77 77),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2780,Z7382,Z2780,Z2780⟩,⟨Z4924,Z7749,Z4924,Z4924⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5306,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1312,(R (R Z6343 u77 77) u123 123),Z1312,Z1312⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R Z7173 u74 74) u77 77),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z3158,(R (R Z7479 u77 77) u119 119),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5594,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1472,Z6492,Z1472,Z1472⟩,⟨(R u112 Z2274 112),(R Z7243 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3579,(R (R Z7572 u83 83) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5816,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1639 32),Z6680,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2430 112),(R Z7322 u83 83),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z4743,Z7664,Z4743,Z4743⟩⟩,⟨⟨Z1124,(R Z6180 u74 74),Z1124,Z1124⟩,⟨Z1929,(R Z6955 u119 119),Z1929,Z1929⟩,⟨Z2841,(R Z7403 u77 77),Z2841,Z2841⟩,⟨Z5036,Z7798,Z5036,Z5036⟩⟩⟩,⟨⟨⟨Z284,Z5397,Z284,Z284⟩,⟨Z1351,Z6381,Z1351,Z1351⟩,⟨Z2141,(R (R Z7190 u74 74) u77 77),Z2141,Z2141⟩,⟨Z3211,(R Z7496 u83 83),Z3211,Z3211⟩⟩,⟨⟨Z551,Z5676,Z551,Z551⟩,⟨Z1505,(R Z6528 u123 123),Z1505,Z1505⟩,⟨Z2313,(R (R Z7268 u74 74) u119 119),Z2313,Z2313⟩,⟨Z3680,(R Z7590 u83 83),Z3680,Z3680⟩⟩,⟨⟨(R Z930 u81 81),Z5855,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1658 96),(R (R Z6902 u74 74) u77 77),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2472 112),Z7340,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z4777,Z7690,Z4777,Z4777⟩⟩,⟨⟨Z1143,(R Z6216 u74 74),Z1143,Z1143⟩,⟨Z1955,Z6972,Z1955,Z1955⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R Z7420 u77 77) u83 83),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,⟨Z5079,(R Z7822 u116 116),Z5079,Z5079⟩⟩⟩,⟨⟨⟨(R u71 Z336 71),Z5463,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨Z1380,(R Z6412 u83 83),Z1380,Z1380⟩,⟨Z2179,(R Z7208 u74 74),Z2179,Z2179⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7523,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z622,Z5707,Z622,Z622⟩,⟨(R u96 Z1546 96),(R Z6605 u116 116),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2345 u77 77),(R (R Z7285 u74 74) u123 123),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3763,(R (R Z7614 u83 83) u119 119),Z3763,Z3763⟩⟩,⟨⟨(R Z1015 u4 4),(R Z6036 u74 74),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u115 (R u99 Z1797 99) 115),(R Z6919 u83 83),(R u115 (R u99 Z1797 99) 115),(R u115 (R u99 Z1797 99) 115)⟩,⟨Z2648,(R Z7358 u119 119),Z2648,Z2648⟩,⟨Z4903,(R Z7714 u119 119),Z4903,Z4903⟩⟩,⟨⟨(R u32 Z1210 32),Z6252,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1975,(R Z6990 u123 123),Z1975,Z1975⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R Z7438 u77 77) u116 116),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z5137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z5161,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R u32 Z1221 32),(R Z6272 u116 116),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z1999 u7 7) u35 35),Z6996,(R (R Z1999 u7 7) u35 35),(R (R Z1999 u7 7) u35 35)⟩,⟨Z3054,(R Z7443 u77 77),Z3054,Z3054⟩⟩,⟨⟨(R u71 (R Z347 u67 67) 71),Z5488,(R u71 (R Z347 u67 67) 71),(R u71 (R Z347 u67 67) 71)⟩,⟨(R (R Z1408 u83 83) u123 123),(R Z6421 u83 83),(R (R Z1408 u83 83) u123 123),(R (R Z1408 u83 83) u123 123)⟩,⟨(R Z2187 u74 74),(R (R Z7213 u74 74) u123 123),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3337,Z7528,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5727,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1557 96),Z6617,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2351 48),(R Z7293 u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3830,(R (R Z7620 u83 83) u116 116),Z3830,Z3830⟩⟩,⟨⟨Z1044,(R Z6044 u77 77),Z1044,Z1044⟩,⟨Z1830,Z6925,Z1830,Z1830⟩,⟨Z2734,(R Z7371 u116 116),Z2734,Z2734⟩,⟨Z4908,(R Z7723 u119 119),Z4908,Z4908⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z5226,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z6312 u77 77),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2050 48),(R Z7020 u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R Z7468 u77 77) u116 116),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u65 Z446 65),Z5573,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1445 96),Z6464,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2238 u123 123),(R Z7231 u74 74),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3462,(R (R Z7553 u116 116) u119 119),Z3462,Z3462⟩⟩,⟨⟨(R Z746 u7 7),Z5787,(R Z746 u7 7),(R Z746 u7 7)⟩,⟨(R u96 Z1603 96),(R Z6648 u123 123),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2402 48),Z7310,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3880,Z7645,Z3880,Z3880⟩⟩,⟨⟨Z1099,(R Z6080 u116 116),Z1099,Z1099⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z6942 u77 77) u119 119),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R Z2786 u114 114),Z7389,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z4930,(R (R Z7755 u116 116) u119 119),Z4930,Z4930⟩⟩⟩,⟨⟨⟨Z262,Z5339,Z262,Z262⟩,⟨Z1321,(R Z6351 u83 83),Z1321,Z1321⟩,⟨Z2113,(R Z7178 u74 74),Z2113,Z2113⟩,⟨Z3182,(R (R (R Z7484 u77 77) u119 119) u123 123),Z3182,Z3182⟩⟩,⟨⟨Z522,Z5644,Z522,Z522⟩,⟨Z1480,Z6502,Z1480,Z1480⟩,⟨(R u112 Z2285 112),(R Z7249 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3616,(R Z7577 u83 83),Z3616,Z3616⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5837,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1646 96),(R Z6691 u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2435 112),(R (R Z7328 u83 83) u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z4748,(R Z7669 u119 119),Z4748,Z4748⟩⟩,⟨⟨Z1129,(R Z6188 u74 74),Z1129,Z1129⟩,⟨Z1934,(R Z6960 u83 83),Z1934,Z1934⟩,⟨Z2865,(R Z7408 u77 77),Z2865,Z2865⟩,⟨Z5057,(R (R Z7804 u116 116) u119 119),Z5057,Z5057⟩⟩⟩,⟨⟨⟨Z293,Z5411,Z293,Z293⟩,⟨(R Z1358 u74 74),Z6392,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2151,(R (R (R Z7196 u74 74) u77 77) u116 116),Z2151,Z2151⟩,⟨(R (R Z3258 u119 119) u123 123),Z7502,(R (R Z3258 u119 119) u123 123),(R (R Z3258 u119 119) u123 123)⟩⟩,⟨⟨(R Z563 u67 67),Z5686,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R Z1515 u77 77),(R Z6548 u116 116),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2319,(R Z7273 u74 74),Z2319,Z2319⟩,⟨Z3716,(R (R Z7595 u83 83) u123 123),Z3716,Z3716⟩⟩,⟨⟨(R u3 Z942 3),Z5863,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z6907 u74 74),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2478 112),Z7346,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z4848,(R Z7695 u123 123),Z4848,Z4848⟩⟩,⟨⟨Z1148,(R (R Z6227 u74 74) u123 123),Z1148,Z1148⟩,⟨Z1960,(R Z6978 u119 119),Z1960,Z1960⟩,⟨Z2991,(R Z7426 u77 77),Z2991,Z2991⟩,⟨Z5098,(R Z7827 u119 119),Z5098,Z5098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5172,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1236 96),(R Z6286 u123 123),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z7000,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z3075,(R Z7448 u77 77),Z3075,Z3075⟩⟩,⟨⟨(R u71 (R Z352 u67 67) 71),Z5502,(R u71 (R Z352 u67 67) 71),(R u71 (R Z352 u67 67) 71)⟩,⟨(R (R Z1412 u83 83) u123 123),(R (R Z6428 u83 83) u116 116),(R (R Z1412 u83 83) u123 123),(R (R Z1412 u83 83) u123 123)⟩,⟨Z2201,(R (R Z7217 u74 74) u83 83),Z2201,Z2201⟩,⟨Z3393,(R Z7540 u116 116),Z3393,Z3393⟩⟩,⟨⟨Z694,Z5742,Z694,Z694⟩,⟨(R u96 Z1561 96),(R Z6624 u123 123),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2362 48),(R Z7297 u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3860,(R Z7624 u83 83),Z3860,Z3860⟩⟩,⟨⟨Z1070,(R Z6049 u83 83),Z1070,Z1070⟩,⟨(R Z1844 u4 4),Z6929,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2754,(R Z7375 u123 123),Z2754,Z2754⟩,⟨Z4915,(R Z7742 u116 116),Z4915,Z4915⟩⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z5257,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨Z1292,(R Z6321 u77 77),Z1292,Z1292⟩,⟨(R u112 Z2067 112),(R (R Z7025 u116 116) u123 123),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3141,(R (R Z7472 u77 77) u123 123),Z3141,Z3141⟩⟩,⟨⟨Z471,Z5582,Z471,Z471⟩,⟨(R u96 Z1452 96),(R Z6472 u116 116),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2248 48),(R Z7235 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3515,(R (R Z7562 u119 119) u123 123),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z767 71),Z5794,(R u71 Z767 71),(R u71 Z767 71)⟩,⟨(R u96 Z1607 96),(R Z6656 u116 116),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2406 48),Z7315,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z4734,Z7649,Z4734,Z4734⟩⟩,⟨⟨Z1104,Z6092,Z1104,Z1104⟩,⟨(R Z1919 u97 97),(R Z6946 u83 83),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2807,(R Z7395 u123 123),Z2807,Z2807⟩,⟨Z4935,(R Z7759 u119 119),Z4935,Z4935⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5360,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1333,Z6361,Z1333,Z1333⟩,⟨(R Z2131 u97 97),(R Z7183 u74 74),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3192,(R (R Z7488 u77 77) u123 123),Z3192,Z3192⟩⟩,⟨⟨Z539,Z5658,Z539,Z539⟩,⟨Z1485,Z6508,Z1485,Z1485⟩,⟨Z2300,(R (R Z7253 u74 74) u119 119),Z2300,Z2300⟩,⟨Z3652,(R (R Z7582 u83 83) u116 116),Z3652,Z3652⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5844,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1651 96),(R Z6700 u119 119),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2460 48),Z7332,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z4767,(R (R Z7674 u116 116) u119 119),Z4767,Z4767⟩⟩,⟨⟨Z1134,(R Z6201 u74 74),Z1134,Z1134⟩,⟨Z1943,(R (R Z6965 u83 83) u116 116),Z1943,Z1943⟩,⟨(R (R Z2891 u116 116) u119 119),(R (R Z7412 u77 77) u83 83),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩,⟨Z5063,(R (R Z7813 u119 119) u123 123),Z5063,Z5063⟩⟩⟩,⟨⟨⟨Z298,Z5417,Z298,Z298⟩,⟨Z1369,(R Z6401 u83 83),Z1369,Z1369⟩,⟨Z2162,(R (R (R Z7200 u74 74) u77 77) u123 123),Z2162,Z2162⟩,⟨Z3264,(R Z7510 u123 123),Z3264,Z3264⟩⟩,⟨⟨(R Z590 u4 4),Z5697,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u32 Z1522 32),Z6557,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2332,(R Z7277 u74 74),Z2332,Z2332⟩,⟨Z3738,(R Z7607 u83 83),Z3738,Z3738⟩⟩,⟨⟨Z989,Z5867,Z989,Z989⟩,⟨Z1756,(R Z6912 u74 74),Z1756,Z1756⟩,⟨(R u112 Z2482 112),Z7350,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z4858,Z7707,Z4858,Z4858⟩⟩,⟨⟨Z1163,Z6240,Z1163,Z1163⟩,⟨Z1968,Z6982,Z1968,Z1968⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z7430 u77 77) u119 119),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,⟨Z5111,Z7831,Z5111,Z5111⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u3 Z113 3) u4 4) u7 7) u35 35),Z5186,(R (R (R (R u3 Z113 3) u4 4) u7 7) u35 35),(R (R (R (R u3 Z113 3) u4 4) u7 7) u35 35)⟩,⟨(R u96 Z1244 96),(R (R Z6297 u77 77) u83 83),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2032 48),(R Z7012 u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3101 u123 123),(R Z7452 u77 77),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨(R Z377 u7 7),Z5528,(R Z377 u7 7),(R Z377 u7 7)⟩,⟨(R u32 Z1420 32),(R (R Z6442 u83 83) u123 123),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2214 u35 35),(R (R Z7222 u74 74) u83 83),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3399,(R Z7544 u123 123),Z3399,Z3399⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5746,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u32 Z1577 32),(R Z6632 u116 116),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2377 112),(R Z7302 u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3864,(R (R Z7630 u83 83) u123 123),Z3864,Z3864⟩⟩,⟨⟨(R Z1089 u81 81),Z6053,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u99 (R u68 Z1851 68) 99),(R (R Z6933 u77 77) u83 83),(R u99 (R u68 Z1851 68) 99),(R u99 (R u68 Z1851 68) 99)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z7379 u119 119),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,⟨Z4921,(R Z7746 u123 123),Z4921,Z4921⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5267,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1305 u81 81) u121 121),(R (R Z6336 u77 77) u119 119),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u112 Z2076 112),(R (R Z7032 u119 119) u123 123),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3155 u117 117),(R (R Z7476 u77 77) u116 116),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5586,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1463,Z6481,Z1463,Z1463⟩,⟨(R u48 Z2261 48),(R Z7240 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3540,(R Z7568 u83 83),Z3540,Z3540⟩⟩,⟨⟨Z777,Z5813,Z777,Z777⟩,⟨(R u32 Z1634 32),(R (R Z6668 u116 116) u123 123),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2411 48),Z7319,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z4738,(R Z7661 u116 116),Z4738,Z4738⟩⟩,⟨⟨Z1117,(R Z6170 u74 74),Z1117,Z1117⟩,⟨Z1924,Z6951,Z1924,Z1924⟩,⟨(R (R Z2811 u53 53) u183 183),(R Z7399 u77 77),(R (R Z2811 u53 53) u183 183),(R (R Z2811 u53 53) u183 183)⟩,⟨Z5011,Z7767,Z5011,Z5011⟩⟩⟩,⟨⟨⟨Z281,Z5381,Z281,Z281⟩,⟨Z1340,Z6375,Z1340,Z1340⟩,⟨Z2136,(R Z7187 u74 74),Z2136,Z2136⟩,⟨Z3207,(R Z7493 u83 83),Z3207,Z3207⟩⟩,⟨⟨Z545,Z5668,Z545,Z545⟩,⟨Z1499,(R Z6519 u119 119),Z1499,Z1499⟩,⟨Z2306,(R Z7265 u74 74),Z2306,Z2306⟩,⟨Z3660,(R (R Z7586 u83 83) u123 123),Z3660,Z3660⟩⟩,⟨⟨Z920,Z5852,Z920,Z920⟩,⟨(R u96 Z1655 96),(R Z6709 u123 123),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2467 48),(R Z7337 u116 116),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z4774,Z7686,Z4774,Z4774⟩⟩,⟨⟨Z1140,(R (R Z6209 u74 74) u116 116),Z1140,Z1140⟩,⟨Z1951,(R (R Z6969 u83 83) u123 123),Z1951,Z1951⟩,⟨Z2959,(R (R (R Z7417 u77 77) u83 83) u116 116),Z2959,Z2959⟩,⟨Z5069,(R (R Z7819 u116 116) u119 119),Z5069,Z5069⟩⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5455,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1375,(R Z6408 u83 83),Z1375,Z1375⟩,⟨Z2168,(R Z7204 u74 74),Z2168,Z2168⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7515,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u68 Z611 68),Z5702,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u32 Z1533 32),Z6601,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2342,(R (R (R Z7281 u74 74) u116 116) u123 123),Z2342,Z2342⟩,⟨Z3760,(R Z7611 u83 83),Z3760,Z3760⟩⟩,⟨⟨Z1002,Z5871,Z1002,Z1002⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z6916 u74 74),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨Z2645,Z7355,Z2645,Z2645⟩,⟨Z4897,Z7711,Z4897,Z4897⟩⟩,⟨⟨(R (R Z1196 u83 83) u119 119),(R Z6244 u83 83),(R (R Z1196 u83 83) u119 119),(R (R Z1196 u83 83) u119 119)⟩,⟨Z1972,Z6987,Z1972,Z1972⟩,⟨Z3006,(R Z7434 u77 77),Z3006,Z3006⟩,⟨Z5126,(R Z7846 u123 123),Z5126,Z5126⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z181 68),Z5192,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨Z1255,(R Z6304 u77 77),Z1255,Z1255⟩,⟨(R u48 Z2041 48),(R Z7016 u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3109,(R (R Z7464 u77 77) u119 119),Z3109,Z3109⟩⟩,⟨⟨(R u71 Z383 71),Z5541,(R u71 Z383 71),(R u71 Z383 71)⟩,⟨(R u32 Z1431 32),Z6452,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u99 Z2226 99),(R (R Z7226 u74 74) u83 83),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3437,(R Z7548 u119 119),Z3437,Z3437⟩⟩,⟨⟨Z724,Z5760,Z724,Z724⟩,⟨(R u96 Z1599 96),Z6643,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2387 112),(R Z7306 u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3876,Z7635,Z3876,Z3876⟩⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z6062,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1871,(R Z6938 u77 77),Z1871,Z1871⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z7384 u116 116) u119 119),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z4926,(R Z7750 u119 119),Z4926,Z4926⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5309,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1314,(R (R Z6344 u77 77) u123 123),Z1314,Z1314⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7174 u74 74),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3163,(R Z7480 u77 77),Z3163,Z3163⟩⟩,⟨⟨Z512,Z5596,Z512,Z512⟩,⟨Z1474,Z6493,Z1474,Z1474⟩,⟨(R u112 Z2275 112),(R (R Z7244 u74 74) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3589,(R Z7573 u83 83),Z3589,Z3589⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5831,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1642 32),(R Z6684 u123 123),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2431 112),(R Z7324 u83 83),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z4744,(R Z7665 u123 123),Z4744,Z4744⟩⟩,⟨⟨Z1125,(R (R Z6182 u74 74) u83 83),Z1125,Z1125⟩,⟨Z1930,Z6956,Z1930,Z1930⟩,⟨Z2843,(R Z7404 u77 77),Z2843,Z2843⟩,⟨Z5045,(R Z7799 u119 119),Z5045,Z5045⟩⟩⟩,⟨⟨⟨Z286,Z5406,Z286,Z286⟩,⟨(R Z1354 u74 74),Z6384,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2143,(R (R Z7191 u74 74) u77 77),Z2143,Z2143⟩,⟨Z3222,(R (R Z7497 u83 83) u119 119),Z3222,Z3222⟩⟩,⟨⟨Z557,Z5679,Z557,Z557⟩,⟨Z1507,Z6532,Z1507,Z1507⟩,⟨Z2314,(R Z7269 u74 74),Z2314,Z2314⟩,⟨Z3684,(R (R Z7591 u83 83) u116 116),Z3684,Z3684⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5856,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1712,(R Z6903 u74 74),Z1712,Z1712⟩,⟨(R u112 Z2473 112),(R Z7341 u123 123),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z4778,(R Z7691 u116 116),Z4778,Z4778⟩⟩,⟨⟨Z1144,(R (R Z6220 u74 74) u119 119),Z1144,Z1144⟩,⟨Z1956,Z6974,Z1956,Z1956⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z7421 u77 77) u83 83) u123 123),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,⟨Z5081,(R Z7823 u119 119),Z5081,Z5081⟩⟩⟩,⟨⟨⟨(R u71 Z340 71),Z5473,(R u71 Z340 71),(R u71 Z340 71)⟩,⟨Z1385,(R Z6417 u83 83),Z1385,Z1385⟩,⟨Z2183,(R (R Z7209 u74 74) u116 116),Z2183,Z2183⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7524,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z628,Z5720,Z628,Z628⟩,⟨(R u96 Z1547 96),(R Z6607 u116 116),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2346 u77 77),(R (R (R Z7288 u74 74) u119 119) u123 123),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3764,(R Z7615 u83 83),Z3764,Z3764⟩⟩,⟨⟨(R u68 Z1027 68),Z6037,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u115 (R u99 Z1799 99) 115),Z6920,(R u115 (R u99 Z1799 99) 115),(R u115 (R u99 Z1799 99) 115)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7359,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z4904,Z7715,Z4904,Z4904⟩⟩,⟨⟨(R u32 Z1215 32),Z6253,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1976,Z6991,Z1976,Z1976⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7439 u77 77),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,Z5139⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35007 ok35007)
