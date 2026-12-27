import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s17441 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371873833230728282170) (lf 57349) (lf 57349)) (node (lf 3288703017) (lf 675618014128947214) (lf 3288703017) (lf 3288703017)) (lf 14967070935) (lf 3441021)) (node (node (lf 13624254603) (lf 88520215904270) (lf 13624254603) (lf 13624254603)) (node (lf 12685107381) (lf 82471291338774) (lf 12685107381) (lf 12685107381)) (lf 1684415537855774774) (lf 9371765728147973521432)) (node (node (lf 12147990675) (lf 17248976934) (lf 12147990675) (lf 12147990675)) (node (lf 120410416455883) (lf 11006754866) (lf 120410416455883) (lf 120410416455883)) (lf 3293453) (lf 9298140883638609985564)) (node (node (lf 86441664369572614550765582) (lf 74771488620552) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 65426781003847) (lf 137455329034310) (lf 65426781003847) (lf 65426781003847)) (lf 3227975) (lf 8855364989270316662824))) (node (node (node (lf 11074084997) (lf 9372026966613175435342) (lf 11074084997) (lf 11074084997)) (node (lf 12416622757) (lf 909805195020779534) (lf 12416622757) (lf 12416622757)) (lf 2105567) (lf 7895909104260166680592)) (node (node (lf 6346382602072256233604) (lf 88520752775190) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 17114325179) (lf 11006427162) (lf 17114325179) (lf 17114325179)) (lf 139654890217658) (lf 7895918118056491204636)) (node (node (lf 30238650327047) (lf 17247944774) (lf 30238650327047) (lf 30238650327047)) (node (lf 1695823) (lf 11006820462) (lf 1695823) (lf 1695823)) (lf 3490073) (lf 6862972508620426952734)) (node (node (lf 95119098552453) (lf 9224317867551502254088) (lf 95119098552453) (lf 95119098552453)) (lf 5973385241) (lf 3277139) (lf 7379517380278345973806))) (node (node (node (lf 22541129293829) (lf 1157502079175065608) (lf 22541129293829) (lf 22541129293829)) (node (lf 3825655849) (lf 134149949014030) (lf 3825655849) (lf 3825655849)) (lf 16711753897) (lf 7600842263873569800208)) (node (node (lf 81605370723245044522893318) (lf 115459526115354) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 2105533) (lf 111055640870938) (lf 2105533) (lf 2105533)) (lf 115457138711701987074490430) (lf 7600842270470639566876)) (node (node (lf 10330573028833030774806) (lf 630578717978099720) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 7583965263) (lf 111058593857574) (lf 7583965263) (lf 7583965263)) (lf 3326247) (lf 9298059819944828796958)) (node (node (lf 163831125229612) (lf 90169349029900) (lf 163831125229612) (lf 163831125229612)) (lf 138003542139091) (lf 3473761) (lf 9371900848231422787630))) (node (node (node (lf 900803498022609028) (lf 90170759151628) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8254873651) (lf 945846091768283158) (lf 8254873651) (lf 8254873651)) (lf 1648386740299874350) (lf 9298122862643030704144)) (node (node (lf 7674638256168252850316) (lf 11007172678) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1459212463857270788) (lf 1126015363751493658) (lf 1459212463857270788) (lf 1459212463857270788)) (lf 3227907) (lf 9297996768450533867548)) (node (node (lf 85232590831888008332066826) (lf 90169080496136) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 120410819158163) (lf 134153975185458) (lf 120410819158163) (lf 120410819158163)) (lf 3326259) (lf 7822203205952626606120)) (node (node (lf 61026184060967) (lf 1125976880844161036) (lf 61026184060967) (lf 61026184060967)) (lf 6241755165) (lf 3252619) (lf 7822347328837284118582)))) (node (node (node (node (lf 155655) (lf 9150566947541339553850) (lf 155655) (lf 155655)) (node (lf 7583703057) (lf 134149948260366) (lf 7583703057) (lf 7583703057)) (lf 14967038159) (lf 3359103)) (node (node (lf 24740957921293) (lf 1157536164438687758) (lf 24740957921293) (lf 24740957921293)) (node (lf 1564735) (lf 82471291502614) (lf 1564735) (lf 1564735)) (lf 16712114393) (lf 8043618169236979400728)) (node (node (lf 14295441541) (lf 10805100594) (lf 14295441541) (lf 14295441541)) (node (lf 113263389532298) (lf 111061680865350) (lf 113263389532298) (lf 113263389532298)) (lf 3408145) (lf 9372080982320913285148)) (node (node (lf 999903581619609742) (lf 1125974681820905480) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 103367511432038939215151126) (lf 1126010965705211978) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3490121) (lf 8855392010868080934952))) (node (node (node (lf 1006706695) (lf 9298239993616737894484) (lf 1006706695) (lf 1006706695)) (node (lf 31339772796967) (lf 78073244729358) (lf 31339772796967) (lf 31339772796967)) (lf 2105561) (lf 6198817656675055681552)) (node (node (lf 7527046286980775231620) (lf 141303619960854) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 516153) (lf 16375906330) (lf 516153) (lf 516153)) (lf 1711438235534573660) (lf 9297870667660967264284)) (node (node (lf 87421443301523) (lf 134153975898186) (lf 87421443301523) (lf 87421443301523)) (node (lf 61028197556239) (lf 111055640870950) (lf 61028197556239) (lf 61028197556239)) (lf 3375389) (lf 8043591150937750011934)) (node (node (lf 98967590576260) (lf 7453124193896525578252) (lf 98967590576260) (lf 98967590576260)) (lf 14564384981) (lf 3424597) (lf 8043618181331607306286))) (node (node (node (lf 40133852274697) (lf 141296371286024) (lf 40133852274697) (lf 40133852274697)) (node (lf 8120639541) (lf 82465922433046) (lf 8120639541) (lf 8120639541)) (lf 16174915757) (lf 7379517363785671557136)) (node (node (lf 927837191354310794) (lf 16375881754) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 2105521) (lf 7919255578) (lf 2105521) (lf 2105521)) (lf 2105473) (lf 9297942725255005323292)) (node (node (lf 14563877001) (lf 9224002615577585745928) (lf 14563877001) (lf 14563877001)) (node (lf 5436416017) (lf 16375463974) (lf 5436416017) (lf 5436416017)) (lf 3506473) (lf 7896161313535881281566)) (node (node (lf 1417261) (lf 945846091097194508) (lf 1417261) (lf 1417261)) (lf 138003676356811) (lf 3211631) (lf 9298239972726016966702))) (node (node (node (lf 1138699) (lf 88520081850380) (lf 1138699) (lf 1138699)) (node (lf 137451705696443) (lf 1125990076863430678) (lf 137451705696443) (lf 137451705696443)) (lf 139104933028021) (lf 5829873772398985314328)) (node (node (lf 1812127763) (lf 11007172726) (lf 1812127763) (lf 1812127763)) (node (lf 1468220762355195910) (lf 137455329034266) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 3326211) (lf 9298059818845317169180)) (node (node (lf 33537051025421) (lf 945830694041632776) (lf 33537051025421) (lf 33537051025421)) (node (lf 119861130453138) (lf 115456640434226) (lf 119861130453138) (lf 119861130453138)) (lf 3424567) (lf 7379517376979811090472)) (node (node (lf 7449468943) (lf 134149814239244) (lf 7449468943) (lf 7449468943)) (lf 14832853149) (lf 3424633) (lf 8855392018564662329398)))) (node (node (node (node (lf 1204363) (lf 9372062984415078187066) (lf 1204363) (lf 1204363)) (node (lf 32439284441139) (lf 909817294212382734) (lf 32439284441139) (lf 32439284441139)) (lf 778333) (lf 3473791)) (node (node (lf 81000834017446539126980612) (lf 134151224279054) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228309023) (lf 945838393039405078) (lf 4228309023) (lf 4228309023)) (lf 69827377979451) (lf 9298239960631389061144)) (node (node (lf 954862087519273106) (lf 16375881778) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 5167996941) (lf 11006820422) (lf 5167996941) (lf 5167996941)) (lf 3522833) (lf 7822176178857304195102)) (node (node (lf 270365) (lf 134149545803784) (lf 270365) (lf 270365)) (node (lf 122060287959250) (lf 134154512416850) (lf 122060287959250) (lf 122060287959250)) (lf 3244363) (lf 9298122875837170237480))) (node (node (node (lf 1543626759) (lf 9372026971011221946454) (lf 1543626759) (lf 1543626759)) (node (lf 65424633258023) (lf 78072707956750) (lf 65424633258023) (lf 65424633258023)) (lf 9445732885817342951584) (lf 7526983229984559317008)) (node (node (lf 43432789811215) (lf 10804838426) (lf 43432789811215) (lf 43432789811215)) (node (lf 1056825) (lf 4697931802) (lf 1056825) (lf 1056825)) (lf 1711438235534327868) (lf 7600815248872875294748)) (node (node (lf 118208171548823) (lf 17248977006) (lf 118208171548823) (lf 118208171548823)) (node (lf 114912858300559) (lf 111055641034790) (lf 114912858300559) (lf 114912858300559)) (lf 3359007) (lf 8043618172535514284062)) (node (node (lf 1324087980348203014) (lf 738672811656265740) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 67626206978075) (lf 3359063) (lf 9371783754641110941742))) (node (node (node (lf 79791760533807327459983364) (lf 88519813742600) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16711622837) (lf 82470754271254) (lf 16711622837) (lf 16711622837)) (lf 16107798700) (lf 7600959357463881646096)) (node (node (lf 44531361898509) (lf 137449758998554) (lf 44531361898509) (lf 44531361898509)) (node (lf 5167980549) (lf 7382548506) (lf 5167980549) (lf 5167980549)) (lf 1056881) (lf 7822239228152575868956)) (node (node (lf 50031738724379) (lf 639585918575034376) (lf 50031738724379) (lf 50031738724379)) (node (lf 14027399313) (lf 137455329034278) (lf 14027399313) (lf 14027399313)) (lf 3260715) (lf 9150566932148176764958)) (node (node (lf 11879686285) (lf 1125990076192342028) (lf 11879686285) (lf 11879686285)) (lf 1126021967399051466) (lf 3375473) (lf 8043618184630142189620))) (node (node (node (lf 5033271307) (lf 134151224262668) (lf 5033271307) (lf 5033271307)) (node (lf 4094124077) (lf 945838390623125526) (lf 4094124077) (lf 4094124077)) (lf 138555110105268) (lf 6862900447727854010392)) (node (node (lf 5570256915) (lf 17247387686) (lf 5570256915) (lf 5570256915)) (node (lf 12101460473106039095304) (lf 115459727441958) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 3482023) (lf 7896134290838605381660)) (node (node (lf 990895282853224588) (lf 90169080692744) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 14564368595) (lf 137455329034290) (lf 14564368595) (lf 14564368595)) (lf 3440961) (lf 9371765736944066543656)) (node (node (lf 11812593806) (lf 1098989369148653580) (lf 11812593806) (lf 11812593806)) (lf 8523604059) (lf 3187075) (lf 9372026953419035902006)))) (node (node (node (node (lf 73733) (lf 9372026963314640552008) (lf 73733) (lf 73733)) (node (lf 1378133375436873746) (lf 90169483902990) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 663585) (lf 7822104113566684741648)) (node (node (lf 112710479093899) (lf 88520752578582) (lf 112710479093899) (lf 112710479093899)) (node (lf 8523341855) (lf 134150485884950) (lf 8523341855) (lf 8523341855)) (lf 1702428837122097210) (lf 6346391615862070296604)) (node (node (lf 1237015) (lf 111061479538758) (lf 1237015) (lf 1237015)) (node (lf 14832738507) (lf 111061681225802) (lf 14832738507) (lf 14832738507)) (lf 3326231) (lf 9297915704756752678942)) (node (node (lf 1319069) (lf 1125974681821167624) (lf 1319069) (lf 1319069)) (lf 5973401673) (lf 3391821) (lf 9372080988917983051816))) (node (node (node (lf 4764917767) (lf 9372081028500401651824) (lf 4764917767) (lf 4764917767)) (node (lf 104465954168982) (lf 1098989369282871310) (lf 104465954168982) (lf 104465954168982)) (lf 2039977) (lf 7379454313390888255504)) (node (node (lf 43433863667727) (lf 10805100570) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564849) (lf 16374874138) (lf 1564849) (lf 1564849)) (lf 69827243729007) (lf 9371702679952213475356)) (node (node (lf 963870386017198226) (lf 141304022384758) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 999913480378728590) (lf 7919419430) (lf 999913480378728590) (lf 999913480378728590)) (lf 3211559) (lf 9371783745845017919518)) (node (node (lf 12416524453) (lf 76968364294156) (lf 12416524453) (lf 12416524453)) (lf 67626072694811) (lf 3318163) (lf 8043708253324154880046))) (node (node (node (lf 110511187435657) (lf 725157614727577612) (lf 110511187435657) (lf 110511187435657)) (node (lf 67624059232283) (lf 90170020118550) (lf 67624059232283) (lf 67624059232283)) (lf 69826572574767) (lf 9298059812248247402512)) (node (node (lf 82209907429036952849072136) (lf 17248321574) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 696397) (lf 945866977925742618) (lf 696397) (lf 696397)) (lf 2105585) (lf 7527109337371195686940)) (node (node (lf 50029859659787) (lf 9224011622776840503304) (lf 50029859659787) (lf 50029859659787)) (node (lf 1522263958689046546) (lf 16375136306) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 3195187) (lf 9372026940224896368670)) (node (node (lf 846773498580074636) (lf 945832893064986636) (lf 846773498580074636) (lf 846773498580074636)) (lf 6241820749) (lf 3482023) (lf 8855274924974350483510))) (node (node (node (lf 221195) (lf 88520215707662) (lf 221195) (lf 221195)) (node (lf 8389107765) (lf 82468070113302) (lf 8389107765) (lf 8389107765)) (lf 69827109511223) (lf 8855193843688383250456)) (node (node (lf 14161207443) (lf 141300800765990) (lf 14161207443) (lf 14161207443)) (node (lf 1663051) (lf 137449960325158) (lf 1663051) (lf 1663051)) (lf 3178761) (lf 8855392004271011168284)) (node (node (lf 52231030431771) (lf 90169081184264) (lf 52231030431771) (lf 52231030431771)) (node (lf 16443482325) (lf 1126015363751493702) (lf 16443482325) (lf 16443482325)) (lf 3547567) (lf 8855337967672552390696)) (node (node (lf 1450033) (lf 9224317869750525509644) (lf 1450033) (lf 1450033)) (lf 6376054815) (lf 3342715) (lf 8043699252721969889338))))) (node (node (node (node (node (lf 90117) (lf 8043735281518988918842) (lf 90117) (lf 90117)) (node (lf 3288702993) (lf 1098960781980123150) (lf 3288702993) (lf 3288702993)) (lf 14967070927) (lf 3473789)) (node (node (lf 13624270987) (lf 88520216068110) (lf 13624270987) (lf 13624270987)) (node (lf 12685107373) (lf 945838390623387670) (lf 12685107373) (lf 12685107373)) (lf 2039929) (lf 7527109335172172431384)) (node (node (lf 14295474323) (lf 10805493798) (lf 14295474323) (lf 14295474323)) (node (lf 113813212455051) (lf 16375906354) (lf 113813212455051) (lf 113813212455051)) (lf 3211535) (lf 9371927859933582409756)) (node (node (lf 122608365592719) (lf 909801896485896200) (lf 122608365592719) (lf 122608365592719)) (node (lf 47834326425623) (lf 945866979804856394) (lf 47834326425623) (lf 47834326425623)) (lf 3260743) (lf 9298086847040151207976))) (node (node (node (lf 1155205) (lf 9372081009808703979598) (lf 1155205) (lf 1155205)) (node (lf 16443154597) (lf 945833992576614414) (lf 16443154597) (lf 16443154597)) (lf 1826977) (lf 8043483056850111528976)) (node (node (lf 7526974222789667537028) (lf 909815645481811990) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 17114325175) (lf 111061680865306) (lf 17114325175) (lf 17114325175)) (lf 138555311210682) (lf 8043492070646436053020)) (node (node (lf 47832447049751) (lf 141304022384710) (lf 47832447049751) (lf 47832447049751)) (node (lf 44535523106831) (lf 137449960325230) (lf 44535523106831) (lf 44535523106831)) (lf 3244315) (lf 7379481342685233922078)) (node (node (lf 810742502202318980) (lf 1126034056389017608) (lf 810742502202318980) (lf 810742502202318980)) (lf 8120901705) (lf 3293523) (lf 7822239238048180518958))) (node (node (node (lf 40133315338245) (lf 725157614459142152) (lf 40133315338245) (lf 40133315338245)) (node (lf 3825655833) (lf 1126034056791670798) (lf 3825655833) (lf 3825655833)) (lf 136355549610152) (lf 8043564121643404345360)) (node (node (lf 783713206245908618) (lf 141301337702426) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1515681) (lf 115454224252954) (lf 1515681) (lf 1515681)) (lf 140204578693311) (lf 7822203199355556839452)) (node (node (lf 84628054252200188107210760) (lf 630578719320277000) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 5436465169) (lf 1126010965704917030) (lf 5436465169) (lf 5436465169)) (lf 3375401) (lf 8043699237328807100446)) (node (node (lf 163830319906826) (lf 90169349128204) (lf 163830319906826) (lf 163830319906826)) (lf 138003542139083) (lf 3490145) (lf 9298122879135705120814))) (node (node (node (lf 900812294115631236) (lf 141298251169804) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 67623924949019) (lf 90170020708374) (lf 67623924949019) (lf 67623924949019)) (lf 13577380161132323012656) (lf 9298239956233342550032)) (node (node (lf 7674638256168252850312) (lf 111061681578058) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 47834058006599) (lf 16375463962) (lf 47834058006599) (lf 47834058006599)) (lf 3260675) (lf 9371783744745506291740)) (node (node (lf 85232590957988797898440714) (lf 74769341038600) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 120410953375891) (lf 1126010965704917042) (lf 120410953375891) (lf 120410953375891)) (lf 3391797) (lf 7895990182247599030312)) (node (node (lf 3154436111) (lf 76970511974412) (lf 3154436111) (lf 3154436111)) (lf 8389369885) (lf 3277175) (lf 9298086854736732602422)))) (node (node (node (node (lf 1161938600137375748) (lf 9298140900131284402234) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 11879702701) (lf 90169483247630) (lf 11879702701) (lf 11879702701)) (lf 17114587351) (lf 3383707)) (node (node (lf 42333143965709) (lf 945844441963970574) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228341791) (lf 1125982378402562070) (lf 4228341791) (lf 4228341791)) (lf 1153058410180837560) (lf 7822320290746845429784)) (node (node (lf 14295670937) (lf 115459526115378) (lf 14295670937) (lf 14295670937)) (node (lf 119860459298954) (lf 115459727441990) (lf 119860459298954) (lf 119860459298954)) (lf 3440913) (lf 6420223629252828135454)) (node (node (lf 8191210140627843072142) (lf 74771488718856) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103367511432038939215052822) (lf 134153975545930) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3539273) (lf 9298113868637915480104))) (node (node (node (lf 1543577607) (lf 9372026969911710318676) (lf 1543577607) (lf 1543577607)) (node (lf 31339772796951) (lf 78070023602190) (lf 31339772796951) (lf 31339772796951)) (lf 1777825) (lf 6346391609265000529936)) (node (node (lf 7527046286980976582788) (lf 88520753332246) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 516145) (lf 11006820378) (lf 516145) (lf 516145)) (lf 1711438235534573628) (lf 9371657643955939688476)) (node (node (lf 100615582834835) (lf 141300801126474) (lf 100615582834835) (lf 100615582834835)) (node (lf 61028197523471) (lf 115454224252966) (lf 61028197523471) (lf 61028197523471)) (lf 3391773) (lf 7379517371482252951582)) (node (node (lf 30239724216359) (lf 7748272099076415275020) (lf 30239724216359) (lf 30239724216359)) (lf 16711884953) (lf 3473749) (lf 8855274920576303972398))) (node (node (node (lf 40134926016521) (lf 88519813251080) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825541145) (lf 82466727739414) (lf 3825541145) (lf 3825541145)) (lf 16980222125) (lf 9297978747454954586128)) (node (node (lf 1187857) (lf 17248976922) (lf 1187857) (lf 1187857)) (node (lf 2105505) (lf 137447141163034) (lf 2105505) (lf 2105505)) (lf 1056895) (lf 9371729701549977747484)) (node (node (lf 7969822190145161576584) (lf 738668413341253640) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 7583965201) (lf 7919747110) (lf 7583965201) (lf 7583965201)) (lf 3522857) (lf 8855392005370522796062)) (node (node (lf 4094009357) (lf 90169349619724) (lf 4094009357) (lf 4094009357)) (lf 138003407855819) (lf 3244399) (lf 9372026949020989390894))) (node (node (node (lf 1006739467) (lf 945844441829752844) (lf 1006739467) (lf 1006739467)) (node (lf 137451705696443) (lf 82466727837718) (lf 137451705696443) (lf 137451705696443)) (lf 136905641074869) (lf 6862891440528599253016)) (node (node (lf 3422740499) (lf 137449960644730) (lf 3422740499) (lf 3422740499)) (node (lf 1468220762757849094) (lf 11006263334) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 3350935) (lf 9371846795140289593372)) (node (node (lf 51129237069837) (lf 134149545607176) (lf 51129237069837) (lf 51129237069837)) (node (lf 1744981) (lf 1126015363751493682) (lf 1744981) (lf 1744981)) (lf 3350935) (lf 7822239234749645635624)) (node (node (lf 61026049777679) (lf 1125976880844259340) (lf 61026049777679) (lf 61026049777679)) (lf 14832804045) (lf 3449251) (lf 9298113876334496874550)))) (node (node (node (node (lf 9799024772) (lf 9298086864632337252424) (lf 9799024772) (lf 9799024772)) (node (lf 11289668611578937106450) (lf 945846091231412238) (lf 11289668611578937106450) (lf 11289668611578937106450)) (lf 778329) (lf 3506559)) (node (node (lf 81000834017453136196747268) (lf 141303619895310) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8523341879) (lf 9224317875248083648534) (lf 8523341879) (lf 8523341879)) (lf 68727731871803) (lf 9372026936926361485336)) (node (node (lf 954862087250788484) (lf 10805493810) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12249052440094493458444) (lf 137449960325190) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 3211543) (lf 7895963155152276619294)) (node (node (lf 270361) (lf 1125974681821003784) (lf 270361) (lf 270361)) (node (lf 999917878962176150) (lf 1126034061355073618) (lf 999917878962176150) (lf 999917878962176150)) (lf 3260747) (lf 9371909852132142661672))) (node (node (node (lf 2617368583) (lf 9372081014206750490710) (lf 2617368583) (lf 2617368583)) (node (lf 65424633258007) (lf 134149948456974) (lf 65424633258007) (lf 65424633258007)) (lf 2040049) (lf 7822131135164449013776)) (node (node (lf 43433863553039) (lf 17247289370) (lf 43433863553039) (lf 43433863553039)) (node (lf 401441) (lf 111055640772634) (lf 401441) (lf 401441)) (lf 16980599029) (lf 7822176177757792567324)) (node (node (lf 118209782161559) (lf 17247944814) (lf 118209782161559) (lf 118209782161559)) (node (lf 122609439694991) (lf 115454224416806) (lf 122609439694991) (lf 122609439694991)) (lf 3408159) (lf 8855274911780210950174)) (node (node (lf 1384489) (lf 675616912469835788) (lf 1384489) (lf 1384489)) (lf 67626341195803) (lf 3424599) (lf 7600959373956556062766))) (node (node (node (lf 79791760605864921497911300) (lf 134151224229896) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16711622809) (lf 134150485131286) (lf 16711622809) (lf 16711622809)) (lf 16913105068) (lf 7822320286348798918672)) (node (node (lf 26939175854089) (lf 141304022384666) (lf 26939175854089) (lf 26939175854089)) (node (lf 696393) (lf 16375136282) (lf 696393) (lf 696393)) (lf 2105599) (lf 8855256896282189807644)) (node (node (lf 32437673615379) (lf 7748272096877392019464) (lf 32437673615379) (lf 32437673615379)) (node (lf 16174948497) (lf 111055641034802) (lf 16174948497) (lf 16174948497)) (lf 3309867) (lf 9298140884738121613342)) (node (node (lf 12684992677) (lf 76969169698828) (lf 12684992677) (lf 12684992677)) (lf 6241869901) (lf 3408241) (lf 9372026952319524274228))) (node (node (node (lf 1812062219) (lf 88520082243596) (lf 1812062219) (lf 1812062219)) (node (lf 4094124061) (lf 134150485229590) (lf 4094124061) (lf 4094124061)) (lf 136355885252788) (lf 7379409281792660979736)) (node (node (lf 5570453523) (lf 10805100582) (lf 5570453523) (lf 5570453523)) (node (lf 14027399305) (lf 11006754854) (lf 14027399305) (lf 14027399305)) (lf 3514795) (lf 8855364982673246896156)) (node (node (lf 1302559) (lf 90169080856584) (lf 1302559) (lf 1302559)) (node (lf 14832804051) (lf 134153975185478) (lf 14832804051) (lf 14832804051)) (lf 3473729) (lf 8043618178033072422952)) (node (node (lf 104465417232526) (lf 9224281840953506480140) (lf 104465417232526) (lf 104465417232526)) (lf 6376087583) (lf 3219847) (lf 9372062982216054931510)))) (node (node (node (node (lf 106501) (lf 9372081006510169096264) (lf 106501) (lf 106501)) (node (lf 1482805) (lf 1125990076326559758) (lf 1482805) (lf 1482805)) (lf 106390194915959185433296928) (lf 5829873768000938803216)) (node (node (lf 112711552835723) (lf 90170759233558) (lf 112711552835723) (lf 112711552835723)) (node (lf 12819325111) (lf 1126034057328541718) (lf 12819325111) (lf 12819325111)) (lf 1702429936633724986) (lf 6862900449926877265948)) (node (node (lf 30238650343447) (lf 10805428294) (lf 30238650343447) (lf 30238650343447)) (node (lf 121509793849485) (lf 115459727671378) (lf 121509793849485) (lf 121509793849485)) (lf 3408153) (lf 6862963501421172195358)) (node (node (lf 1319065) (lf 7748542312855034740744) (lf 1319065) (lf 1319065)) (lf 8120901719) (lf 3359055) (lf 8043618180232095678508))) (node (node (node (lf 4765048839) (lf 9372081032898448162936) (lf 4765048839) (lf 4765048839)) (node (lf 12752191671) (lf 945833994456023054) (lf 12752191671) (lf 12752191671)) (lf 1646761) (lf 7600815242275805528080)) (node (node (lf 81604190059559036492267526) (lf 17247551514) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1564833) (lf 7919157274) (lf 1564833) (lf 1564833)) (lf 69827243728991) (lf 6862963500321660567580)) (node (node (lf 963870386419859607) (lf 5239505895649074839560) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 122059751022734) (lf 137447141326886) (lf 122059751022734) (lf 122059751022734)) (lf 3227943) (lf 7600959365160463040542)) (node (node (lf 11342749833) (lf 76969169600524) (lf 11342749833) (lf 11342749833)) (lf 67626072629275) (lf 3375457) (lf 9298086850338686091310))) (node (node (node (lf 110512261177481) (lf 725162012774154252) (lf 110512261177481) (lf 110512261177481)) (node (lf 4228341811) (lf 90170020216854) (lf 4228341811) (lf 4228341811)) (lf 62129856700463) (lf 9298086833846011674640)) (node (node (lf 82209907429036952849055752) (lf 11007172658) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 5704884229) (lf 134153975185434) (lf 5704884229) (lf 5704884229)) (lf 3162371) (lf 8043618171436002656284)) (node (node (lf 50031738740763) (lf 738672811387830280) (lf 50031738740763) (lf 50031738740763)) (node (lf 1522266157712302098) (lf 7919419442) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 3227955) (lf 9372080983420424912926)) (node (node (lf 1433647) (lf 76973196230668) (lf 1433647) (lf 1433647)) (lf 8389369941) (lf 3506545) (lf 9297996782744185028662))) (node (node (node (lf 5033385995) (lf 141296773840910) (lf 5033385995) (lf 5033385995)) (node (lf 4094009373) (lf 945838390623223830) (lf 4094009373) (lf 4094009373)) (lf 66528440148023) (lf 9297915701458217795608)) (node (node (lf 10537345171) (lf 10805428262) (lf 10537345171) (lf 10537345171)) (node (lf 1486230763086635018) (lf 11006427186) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 3326217) (lf 9371900838335818137628)) (node (node (lf 52231030431759) (lf 90169081249800) (lf 52231030431759) (lf 52231030431759)) (node (lf 1098999269854716114) (lf 16375464006) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3293509) (lf 9298059825442386935848)) (node (node (lf 3288719405) (lf 1126034056657453068) (lf 3288719405) (lf 3288719405)) (lf 8523604047) (lf 3375485) (lf 9298077849736501100602))))) (node (node (node (node (node (lf 155653) (lf 9371909862027747311674) (lf 155653) (lf 155653)) (node (lf 3288670225) (lf 90169483149326) (lf 3288670225) (lf 3288670225)) (lf 17114587355) (lf 3506557)) (node (node (lf 111060205011083) (lf 141296774201358) (lf 111060205011083) (lf 111060205011083)) (node (lf 12685058221) (lf 82470754631702) (lf 12685058221) (lf 12685058221)) (lf 13872528070710259286072) (lf 7822257240352062128152)) (node (node (lf 12147990681) (lf 17247944742) (lf 12147990681) (lf 12147990681)) (node (lf 120410282221707) (lf 11006820402) (lf 120410282221707) (lf 120410282221707)) (lf 3244303) (lf 9298239962830412316700)) (node (node (lf 855771900802154638) (lf 945830694041731080) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 65426781003799) (lf 1098993771355979850) (lf 65426781003799) (lf 65426781003799)) (lf 3293511) (lf 9371873823335123632168))) (node (node (node (lf 11074117765) (lf 8855401042256591503444) (lf 11074117765) (lf 11074117765)) (node (lf 1098981675520925860) (lf 78072707858446) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 2105565) (lf 8855139796094808195088)) (node (node (lf 7527046280383705464964) (lf 945844442500841494) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 17114325167) (lf 115459727441946) (lf 17114325167) (lf 17114325167)) (lf 139654822838458) (lf 8855148809891132719132)) (node (node (lf 84023517546404981246148614) (lf 111061479833674) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 61028197556295) (lf 137449960325238) (lf 61028197556295) (lf 61028197556295)) (lf 3277083) (lf 7600842271570151194654)) (node (node (lf 94569275629700) (lf 738668413609689100) (lf 94569275629700) (lf 94569275629700)) (lf 5973286937) (lf 3342675) (lf 9371765740242601426990))) (node (node (node (lf 22541666164741) (lf 88519813054472) (lf 22541666164741) (lf 22541666164741)) (node (lf 8120639543) (lf 1125977980356444174) (lf 8120639543) (lf 8120639543)) (lf 16980517069) (lf 8855220860888101011472)) (node (node (lf 927828394321764490) (lf 10805428250) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 2105529) (lf 7382384666) (lf 2105529) (lf 2105529)) (lf 1153061709118423230) (lf 7895990175650529263644)) (node (node (lf 10330573028833030774792) (lf 7453115184498247565320) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 5436448785) (lf 134154512121894) (lf 5436448785) (lf 5436448785)) (lf 3424553) (lf 8855364983772758523934)) (node (node (lf 163831125213194) (lf 90169349292044) (lf 163831125213194) (lf 163831125213194)) (lf 122610245066955) (lf 3514795) (lf 8855419035764380090414))) (node (node (node (lf 900812294652502148) (lf 88520081588236) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 8254873627) (lf 134151425671190) (lf 8254873627) (lf 8254873627)) (lf 1657395039200477232) (lf 9372026932528314974224)) (node (node (lf 7674638256168252833928) (lf 11007172718) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1468220762757857351) (lf 137447141654554) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 3293443) (lf 7896107269240841109532)) (node (node (lf 85232590957989897410068490) (lf 74770146344968) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117661972979858) (lf 115456103563314) (lf 117661972979858) (lf 117661972979858)) (lf 3424565) (lf 9297942731852075089960)) (node (node (lf 7449468967) (lf 909804095509250060) (lf 7449468967) (lf 7449468967)) (lf 14832853205) (lf 3309943) (lf 9371873831031705026614)))) (node (node (node (node (lf 1138821) (lf 9371927876426256826426) (lf 1138821) (lf 1138821)) (node (lf 11879686289) (lf 90169483345934) (lf 11879686289) (lf 11879686289)) (lf 17114587343) (lf 3408255)) (node (node (lf 42334217707533) (lf 88520216395790) (lf 42334217707533) (lf 42334217707533)) (node (lf 8523341883) (lf 945838392502534166) (lf 8523341883) (lf 8523341883)) (lf 2056315) (lf 7896107267041817853976)) (node (node (lf 810733705035399300) (lf 10805428274) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 119860593516682) (lf 11006754886) (lf 119860593516682) (lf 119860593516682)) (lf 3457297) (lf 7379454321087469649950)) (node (node (lf 1318945) (lf 909801896485994504) (lf 1318945) (lf 1318945)) (node (lf 119311441748119) (lf 1126034060818202698) (lf 119311441748119) (lf 119311441748119)) (lf 3162443) (lf 9371900844932887904296))) (node (node (node (lf 2617319431) (lf 9372081013107238862932) (lf 2617319431) (lf 2617319431)) (node (lf 34638307680279) (lf 909805195020877838) (lf 34638307680279) (lf 34638307680279)) (lf 2105553) (lf 6862900443329807499280)) (node (node (lf 1171471) (lf 141297311465494) (lf 1171471) (lf 1171471)) (node (lf 516129) (lf 137449960325146) (lf 516129) (lf 516129)) (lf 14020102025499227422780) (lf 6715371533333206204444)) (node (node (lf 118207768879251) (lf 1157562556744679498) (lf 118207768879251) (lf 118207768879251)) (node (lf 100949364644900102929465358) (lf 16374972454) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3473693) (lf 7822239229252087496734)) (node (node (lf 1324083581899038726) (lf 1098956383799328780) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 9150562459341049888920) (lf 3490133) (lf 9150422825756193669166))) (node (node (node (lf 40134926082057) (lf 909815644542287880) (lf 40134926082057) (lf 40134926082057)) (node (lf 8120639529) (lf 82468069916694) (lf 8120639529) (lf 8120639529)) (lf 16913400012) (lf 9371765723749927010320)) (node (node (lf 9346855575561) (lf 10805493786) (lf 9346855575561) (lf 9346855575561)) (node (lf 9445588753034933305504) (lf 111055641034778) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1056893) (lf 8043591149838238384156)) (node (node (lf 32437673631771) (lf 639585916427550728) (lf 32437673631771) (lf 32437673631771)) (node (lf 14027448525) (lf 137447141654566) (lf 14027448525) (lf 14027448525)) (lf 3195179) (lf 9298113863140357341214)) (node (node (lf 1351112876781576204) (lf 134151425589260) (lf 1351112876781576204) (lf 1351112876781576204)) (lf 999920078253867210) (lf 3285391) (lf 9372080992216517935150))) (node (node (node (lf 1812045835) (lf 1157540562351046668) (lf 1812045835) (lf 1812045835)) (node (lf 137451705696443) (lf 82468070014998) (lf 137451705696443) (lf 137451705696443)) (lf 139104664330421) (lf 8043483061248158040088)) (node (node (lf 5570224147) (lf 141304022728826) (lf 5570224147) (lf 5570224147)) (node (lf 1646665) (lf 11006427174) (lf 1646665) (lf 1646665)) (lf 3416479) (lf 8043699236229295472668)) (node (node (lf 10478164998020239958042) (lf 1125974681820807176) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 6241820755) (lf 16375463986) (lf 6241820755) (lf 6241820755)) (lf 3375425) (lf 8855256902879259574312)) (node (node (lf 104465417232526) (lf 134149814403084) (lf 104465417232526) (lf 104465417232526)) (lf 14832738461) (lf 3473785) (lf 9371900852629469298742)))) (node (node (node (node (lf 1089541) (lf 9298113886230101524552) (lf 1089541) (lf 1089541)) (node (lf 1378131176279400466) (lf 90169483837454) (lf 1378131176279400466) (lf 1378131176279400466)) (lf 778273) (lf 3539327)) (node (node (lf 95117487743115) (lf 141296774594574) (lf 95117487743115) (lf 95117487743115)) (node (lf 4228243487) (lf 82471291830294) (lf 4228243487) (lf 4228243487)) (lf 69827243499579) (lf 9372080980121890029592)) (node (node (lf 954862087519223940) (lf 137449758998578) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 14027432139) (lf 945866983428735050) (lf 14027432139) (lf 14027432139)) (lf 3277079) (lf 8043537107742221467678)) (node (node (lf 270353) (lf 134149545967624) (lf 270353) (lf 270353)) (node (lf 122060287959190) (lf 16375529582) (lf 122060287959190) (lf 122060287959190)) (lf 3293515) (lf 9298239969427482083368))) (node (node (node (lf 4764852231) (lf 9372026973210245202010) (lf 4764852231) (lf 4764852231)) (node (lf 65424633159703) (lf 945833992576876558) (lf 65424633159703) (lf 65424633159703)) (lf 1974441) (lf 8043492064049366286352)) (node (node (lf 25840603750411) (lf 10804936730) (lf 25840603750411) (lf 25840603750411)) (node (lf 1056817) (lf 115454224154650) (lf 1056817) (lf 1056817)) (lf 16980598973) (lf 8043537106642709839900)) (node (node (lf 819742003801809042) (lf 141304022384750) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 122059751022794) (lf 7382548518) (lf 122059751022794) (lf 122059751022794)) (lf 3490079) (lf 9150422816960100646942)) (node (node (lf 10920724719606218145800) (lf 9224047653772882788364) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 67626072694859) (lf 3359067) (lf 8855337970971087274030))) (node (node (node (lf 79791760605869319544422404) (lf 88519813808136) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1531963) (lf 82471291142166) (lf 1531963) (lf 1531963)) (lf 138554572898476) (lf 8043681215233716191248)) (node (node (lf 44531361898505) (lf 11006165025) (lf 44531361898505) (lf 44531361898505)) (node (lf 5704851461) (lf 7919419418) (lf 5704851461) (lf 5704851461)) (lf 2105597) (lf 9297978754052024352796)) (node (node (lf 50029859659795) (lf 1098956383530893320) (lf 50029859659795) (lf 50029859659795)) (node (lf 1728595) (lf 115454224416818) (lf 1728595) (lf 1728595)) (lf 3326251) (lf 9371927861033094037534)) (node (node (lf 11611185293) (lf 76970511876108) (lf 11611185293) (lf 11611185293)) (lf 8389369947) (lf 3441009) (lf 7600896327959819272246))) (node (node (node (lf 122891) (lf 1125988426924900364) (lf 122891) (lf 122891)) (node (lf 8389107771) (lf 82471291240470) (lf 8389107771) (lf 8389107771)) (lf 138554908508340) (lf 8043492068447412797464)) (node (node (lf 1237139) (lf 17247551526) (lf 1237139) (lf 1237139)) (node (lf 14564270217) (lf 16375906342) (lf 14564270217) (lf 14564270217)) (lf 3547567) (lf 7896161312436369653788)) (node (node (lf 17044242358287) (lf 909817293809729544) (lf 17044242358287) (lf 17044242358287)) (node (lf 16443416787) (lf 115456103563334) (lf 16443416787) (lf 16443416787)) (lf 3506497) (lf 7600959370658021179432)) (node (node (lf 104465417232526) (lf 945832894944395276) (lf 104465417232526) (lf 104465417232526)) (lf 6376054863) (lf 3244411) (lf 9372080996614564446262)))) (node (node (node (node (lf 9463472261) (lf 8855392031758801862734) (lf 9463472261) (lf 9463472261)) (node (lf 1387141674337476658) (lf 78068681326606) (lf 1387141674337476658) (lf 1387141674337476658)) (lf 1827037) (lf 6862891436130552741904)) (node (node (lf 112711552868493) (lf 88520752676886) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819325103) (lf 11006165018) (lf 12819325103) (lf 12819325103)) (lf 140204578660539) (lf 7526983236581629083676)) (node (node (lf 47830836387863) (lf 17247879238) (lf 47830836387863) (lf 47830836387863)) (node (lf 13758980237) (lf 115459727736914) (lf 13758980237) (lf 13758980237)) (lf 3424537) (lf 7527046288075924013086)) (node (node (lf 1319057) (lf 9224281838754483224584) (lf 1319057) (lf 1319057)) (lf 5973385289) (lf 3195219) (lf 9372026947921477763116))) (node (node (node (lf 1122313) (lf 17248976929) (lf 1122313) (lf 1122313)) (node (lf 104465954168982) (lf 1098993767329447950) (lf 104465954168982) (lf 104465954168982)) (lf 16712081609) (lf 8855193839290336739344)) (node (node (lf 81605370651179753903570950) (lf 111061479538714) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 2105535) (lf 137447141064730) (lf 2105535) (lf 2105535)) (lf 115457138711704186634616894) (lf 8043555121041219354652)) (node (node (lf 963870386419851410) (lf 738667313829609480) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1712209) (lf 945866977925742630) (lf 1712209) (lf 1712209)) (lf 3260711) (lf 7896107270340352737310)) (node (node (lf 828759099802157192) (lf 76973196132364) (lf 828759099802157192) (lf 828759099802157192)) (lf 104576584825608357357895706) (lf 3408225) (lf 9371873826633658515502))) (node (node (node (lf 110512261243017) (lf 1157507577001721868) (lf 110512261243017) (lf 110512261243017)) (node (lf 4228341787) (lf 90170020380694) (lf 4228341787) (lf 4228341787)) (lf 69826438094895) (lf 8855391997673941401616)) (node (node (lf 79724190736521) (lf 11006910514) (lf 79724190736521) (lf 79724190736521)) (node (lf 630789) (lf 111058593857562) (lf 630789) (lf 630789)) (lf 3195139) (lf 8855274910680699322396)) (node (node (lf 50031738707987) (lf 675614713446580232) (lf 50031738707987) (lf 50031738707987)) (node (lf 1522266157846519826) (lf 137447141326898) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 3277107) (lf 6715398561528040243240)) (node (node (lf 3288719399) (lf 134149814140940) (lf 3288719399) (lf 3288719399)) (lf 6241820701) (lf 3539313) (lf 7896107283534492270646))) (node (node (node (lf 614411) (lf 90170759168014) (lf 614411) (lf 614411)) (node (lf 8389107757) (lf 82470754467862) (lf 8389107757) (lf 8389107757)) (lf 69826975031351) (lf 7600842268271616311320)) (node (node (lf 12147957907) (lf 17247879206) (lf 12147957907) (lf 12147957907)) (node (lf 1486237360156401674) (lf 111061680865330) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 3178765) (lf 8855419025868775440412)) (node (node (lf 86441664369572614550798358) (lf 1125990075923906568) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1761367) (lf 7919747142) (lf 1761367) (lf 1761367)) (lf 3162439) (lf 7822347321140702724136)) (node (node (lf 3288719401) (lf 738672811790483470) (lf 3288719401) (lf 3288719401)) (lf 6375989279) (lf 3391869) (lf 8043708259921224646714))))) (node (node (node (node (node (lf 90119) (lf 8855419042361449857082) (lf 90119) (lf 90119)) (node (lf 7583703081) (lf 78067875921934) (lf 7583703081) (lf 7583703081)) (lf 14967070879) (lf 3539325)) (node (node (lf 1155085) (lf 909815644944941070) (lf 1155085) (lf 1155085)) (node (lf 12684992669) (lf 134150485491734) (lf 12684992669) (lf 12684992669)) (lf 1693423836756377656) (lf 7896044216647034552344)) (node (node (lf 14295474329) (lf 141304022384678) (lf 14295474329) (lf 14295474329)) (node (lf 119860593524939) (lf 137449960325170) (lf 119860593524939) (lf 119860593524939)) (lf 3293455) (lf 9372026939125384740892)) (node (node (lf 999903581619609750) (lf 134149545705480) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 65426780905495) (lf 134153975480394) (lf 65426780905495) (lf 65426780905495)) (lf 3342663) (lf 7896161319033439420456))) (node (node (node (lf 1351813) (lf 9298122900026426048596) (lf 1351813) (lf 1351813)) (node (lf 1499191) (lf 134149948358670) (lf 1499191) (lf 1499191)) (lf 1810593) (lf 9297861653864642740240)) (node (node (lf 7527046286980976582794) (lf 134151224344598) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 17114325151) (lf 11006754842) (lf 17114325151) (lf 17114325151)) (lf 2072701) (lf 9150296715071022415900)) (node (node (lf 84023517546408279781031942) (lf 141300801060938) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 43435743043599) (lf 4698030118) (lf 43435743043599) (lf 43435743043599)) (lf 3293467) (lf 6862999530218191224862)) (node (node (lf 98967322140804) (lf 639588116256112652) (lf 98967322140804) (lf 98967322140804)) (lf 8120901657) (lf 3375445) (lf 7600896323561772761134))) (node (node (node (lf 22541666230281) (lf 88519813152776) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825639449) (lf 90170020020246) (lf 3825639449) (lf 3825639449)) (lf 16980517037) (lf 9297942718657935556624)) (node (node (lf 927837191354318991) (lf 17247879194) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1450145) (lf 16374972442) (lf 1450145) (lf 1450145)) (lf 140754602934462) (lf 8855220867485170778140)) (node (node (lf 10268893321) (lf 7748263089678137262088) (lf 10268893321) (lf 10268893321)) (node (lf 7583965257) (lf 115456640434214) (lf 7583965257) (lf 7583965257)) (lf 3457321) (lf 9371873817837565493278)) (node (node (lf 163831125229578) (lf 909817294078165004) (lf 163831125229578) (lf 163831125229578)) (lf 138003676356819) (lf 3539297) (lf 9371927869829187059758))) (node (node (node (lf 900812294652559497) (lf 88520081686540) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12752224443) (lf 90170020773910) (lf 12752224443) (lf 12752224443)) (lf 139104933028053) (lf 9372080975723843518480)) (node (node (lf 1204243) (lf 16375906465) (lf 1204243) (lf 1204243)) (node (lf 1468216364308684806) (lf 16375529498) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 3318163) (lf 8855337961075482624028)) (node (node (lf 1286173) (lf 909801896485797896) (lf 1286173) (lf 1286173)) (node (lf 119860996235410) (lf 134154512121906) (lf 119860996235410) (lf 119860996235410)) (lf 3359031) (lf 9371729708147047514152)) (node (node (lf 7449600047) (lf 945832893065084940) (lf 7449600047) (lf 7449600047)) (lf 14832853197) (lf 3408249) (lf 7896161326730020814902)))) (node (node (node (node (lf 1204357) (lf 9372026955618059157562) (lf 1204357) (lf 1204357)) (node (lf 16174686353) (lf 90169483509774) (lf 16174686353) (lf 16174686353)) (lf 17114587295) (lf 3441023)) (node (node (lf 42334217805837) (lf 141296774529038) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228309039) (lf 1098993767866318870) (lf 4228309039) (lf 4228309039)) (lf 69827377979483) (lf 9298059816646293913624)) (node (node (lf 954848893111255172) (lf 17247879218) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1679437) (lf 16375906374) (lf 1679437) (lf 1679437)) (lf 3490065) (lf 7600815249972386922526)) (node (node (lf 270367) (lf 945830694041829384) (lf 270367) (lf 270367)) (node (lf 122609976631447) (lf 134154512351314) (lf 122609976631447) (lf 122609976631447)) (lf 3195211) (lf 8855401018067335692328))) (node (node (node (lf 4764803079) (lf 9298239994716249522262) (lf 4764803079) (lf 4764803079)) (node (lf 30239992635415) (lf 945833992576712718) (lf 30239992635415) (lf 30239992635415)) (lf 1712289) (lf 7379409277394614468624)) (node (node (lf 25840603766799) (lf 11007172634) (lf 25840603766799) (lf 25840603766799)) (node (lf 466993) (lf 3355754522) (lf 466993) (lf 466993)) (lf 14020102025499227422780) (lf 6862945485923151052828)) (node (node (lf 100615985504407) (lf 16375881838) (lf 100615985504407) (lf 100615985504407)) (node (lf 100949364644900102929432590) (lf 7919255590) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3490077) (lf 7527109338470707314718)) (node (node (lf 1324087979945549830) (lf 639588120819515404) (lf 1324087979945549830) (lf 1324087979945549830)) (lf 1794139) (lf 3539285) (lf 9297996778346138517550))) (node (node (node (lf 79790579942186610048679940) (lf 945844441561317384) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8120639513) (lf 945838390623027222) (lf 8120639513) (lf 8120639513)) (lf 16913399980) (lf 8043618164838932889616)) (node (node (lf 26939175854093) (lf 17247944730) (lf 26939175854093) (lf 26939175854093)) (node (lf 630857) (lf 115454224416794) (lf 630857) (lf 630857)) (lf 1056889) (lf 7379517370382741323804)) (node (node (lf 50029859676187) (lf 639585917232857096) (lf 50029859676187) (lf 50029859676187)) (node (lf 14027432081) (lf 16375529510) (lf 14027432081) (lf 14027432081)) (lf 3244331) (lf 8855419026968287068190)) (node (node (lf 11879686309) (lf 90169349685260) (lf 11879686309) (lf 11879686309)) (lf 1126021967399051474) (lf 3342703) (lf 9371765743541136310324))) (node (node (node (lf 106507) (lf 88520082178060) (lf 106507) (lf 106507)) (node (lf 4094124085) (lf 909809593067290646) (lf 4094124085) (lf 4094124085)) (lf 138555110105300) (lf 8855139800492854706200)) (node (node (lf 3422773267) (lf 10804936742) (lf 3422773267) (lf 3422773267)) (node (lf 4899528713) (lf 111061680865318) (lf 4899528713) (lf 4899528713)) (lf 3449251) (lf 7822347314543632957468)) (node (node (lf 10478164998020239958028) (lf 90169080594440) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1531274456747122770) (lf 16375529522) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 3408193) (lf 9297978760649094119464)) (node (node (lf 12752126127) (lf 7748542315054057996300) (lf 12752126127) (lf 12752126127)) (lf 1826911) (lf 3506553) (lf 9298239977124063477814)))) (node (node (node (node (lf 872488965) (lf 9298239987019668127816) (lf 872488965) (lf 872488965)) (node (lf 1378133375302656018) (lf 134151425605646) (lf 1378133375302656018) (lf 1378133375302656018)) (lf 729169) (lf 6715299469142098378768)) (node (node (lf 95118293049483) (lf 1157562552718147598) (lf 95118293049483) (lf 95118293049483)) (node (lf 8523341871) (lf 1125982378402889750) (lf 8523341871) (lf 8523341871)) (lf 1702429936701104186) (lf 6198817663272125448220)) (node (node (lf 954862087519273092) (lf 141304022384690) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 114912724082829) (lf 111061681160266) (lf 114912724082829) (lf 114912724082829)) (lf 3293463) (lf 8855193846986918133790)) (node (node (lf 1319071) (lf 74774710108168) (lf 1319071) (lf 1319071)) (lf 5973401685) (lf 3342667) (lf 9372026945722454507560))) (node (node (node (lf 2617434119) (lf 9372063014101892137072) (lf 2617434119) (lf 2617434119)) (node (lf 93696104730989123407757334) (lf 134149948620814) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 2040009) (lf 6715371526736136437776)) (node (node (lf 43432789794827) (lf 17247387674) (lf 43432789794827) (lf 43432789794827)) (node (lf 96718788214909369626001440) (lf 7382286362) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 9445872513900345000124) (lf 9297915703657241051164)) (node (node (lf 963857191877664914) (lf 137455329353850) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 999913480378728590) (lf 16375136294) (lf 999913480378728590) (lf 999913480378728590)) (lf 3522847) (lf 9297996769550045495326)) (node (node (lf 1333096279248805896) (lf 90169348931596) (lf 1333096279248805896) (lf 1333096279248805896)) (lf 50033349713947) (lf 3539291) (lf 9298059828740921819182))) (node (node (node (lf 92919001391241) (lf 1125988426656464904) (lf 92919001391241) (lf 92919001391241)) (node (lf 4094124059) (lf 1125982378402201622) (lf 4094124059) (lf 4094124059)) (lf 69826572574799) (lf 8855337954478412857360)) (node (node (lf 82209907429036952849072140) (lf 11007172646) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 598021) (lf 137447141326874) (lf 598021) (lf 598021)) (lf 2105593) (lf 9371765730346996776988)) (node (node (lf 32437673615371) (lf 639585921796259848) (lf 32437673615371) (lf 32437673615371)) (node (lf 50033618231379) (lf 7382548530) (lf 50033618231379) (lf 50033618231379)) (lf 3457325) (lf 9298239963929923944478)) (node (node (lf 12684992653) (lf 909804095509151756) (lf 12684992653) (lf 12684992653)) (lf 6241869853) (lf 3457393) (lf 8043618185729653817398))) (node (node (node (lf 5033287691) (lf 725162012908371982) (lf 5033287691) (lf 5033287691)) (node (lf 4094074909) (lf 1125982378402299926) (lf 4094074909) (lf 4094074909)) (lf 1135043461982617780) (lf 6715371531134182948888)) (node (node (lf 1728659) (lf 111061479538726) (lf 1728659) (lf 1728659)) (node (lf 118761216090248) (lf 11006820390) (lf 118761216090248) (lf 118761216090248)) (lf 3383707) (lf 8043735265026314502172)) (node (node (lf 52228882915351) (lf 945846090828759048) (lf 52228882915351) (lf 52228882915351)) (node (lf 16443449557) (lf 134154512121926) (lf 16443449557) (lf 16443449557)) (lf 3522881) (lf 7896107275837910876200)) (node (node (lf 12752117902) (lf 945832895481266188) (lf 12752117902) (lf 12752117902)) (lf 8523604055) (lf 3309947) (lf 8043681238323460374586)))) (node (node (node (node (lf 1122437) (lf 9298239990318203011150) (lf 1122437) (lf 1122437)) (node (lf 169328817668149) (lf 78070023503886) (lf 169328817668149) (lf 169328817668149)) (lf 1827025) (lf 7822122127965194256400)) (node (node (lf 112711552966797) (lf 141297310810134) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819325087) (lf 11006263322) (lf 12819325087) (lf 12819325087)) (lf 139654890217690) (lf 7822131141761518780444)) (node (node (lf 47832447000599) (lf 10805493830) (lf 47832447000599) (lf 47832447000599)) (node (lf 990906280989769868) (lf 1126015366570393682) (lf 990906280989769868) (lf 990906280989769868)) (lf 3473689) (lf 8043555122140730982430)) (node (node (lf 99517413531813) (lf 1098993766926794760) (lf 99517413531813) (lf 99517413531813)) (lf 8120901717) (lf 3227987) (lf 6863008546213539004462))) (node (node (node (lf 13745036271621) (lf 725156514947497992) (lf 13745036271621) (lf 13745036271621)) (node (lf 3825655861) (lf 134149948948494) (lf 3825655861) (lf 3825655861)) (lf 16712081577) (lf 7379481334988652527632)) (node (node (lf 81605370723237347941498886) (lf 141300800765978) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1548449) (lf 4698030106) (lf 1548449) (lf 1548449)) (lf 115457138711704186097745982) (lf 9297933718055750565916)) (node (node (lf 1253401) (lf 630578717172793352) (lf 1253401) (lf 1253401)) (node (lf 5436465225) (lf 134153975185446) (lf 5436465225) (lf 5436465225)) (lf 3309863) (lf 8855337962174994251806)) (node (node (lf 3959808011) (lf 134149814042636) (lf 3959808011) (lf 3959808011)) (lf 121510733439179) (lf 3440993) (lf 9298113871936450363438))) (node (node (node (lf 756688309946753156) (lf 88520081489932) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 3959840795) (lf 909817294749253654) (lf 3959840795) (lf 3959840795)) (lf 1648379043718479918) (lf 9298113855443775946768)) (node (node (lf 114908697059465) (lf 17248321586) (lf 114908697059465) (lf 114908697059465)) (node (lf 696325) (lf 134154512121882) (lf 696325) (lf 696325)) (lf 3219847) (lf 9150422815860589019164)) (node (node (lf 50031738707979) (lf 675614715594063880) (lf 50031738707979) (lf 50031738707979)) (node (lf 120410953392339) (lf 111058056986674) (lf 120410953392339) (lf 120410953392339)) (lf 3309875) (lf 7379481348182792060968)) (node (node (lf 7449485359) (lf 76973733101580) (lf 7449485359) (lf 7449485359)) (lf 8389369933) (lf 3211639) (lf 9371846809433940754486))) (node (node (node (lf 9597722763) (lf 88520215805966) (lf 9597722763) (lf 9597722763)) (node (lf 8389107741) (lf 134150485327894) (lf 8389107741) (lf 8389107741)) (lf 1684412239320891446) (lf 7379517368183718068248)) (node (node (lf 14295441555) (lf 16375881766) (lf 14295441555) (lf 14295441555)) (node (lf 1486237360290619402) (lf 115459727441970) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 3244301) (lf 9150566931048665137180)) (node (node (lf 86441664369572614550798350) (lf 74770146443272) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 65426915254343) (lf 16375529542) (lf 65426915254343) (lf 65426915254343)) (lf 3211591) (lf 7896134297435675148328)) (node (node (lf 7583703087) (lf 675618011981463566) (lf 7583703087) (lf 7583703087)) (lf 8523603999) (lf 3416479) (lf 9298086856935755857978))))))
set_option maxRecDepth 524288 in
private def p17441 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x136426984d51072132400980990e0e04a60c883e304fe30bc5e640fb89b2134c26b8837025203ec096812b0eb21c1c418810508f6233c0a68bbd101d05ee305856681fb0b2416282c1057a03f4610409989aa136404c40fd803a021c0bd80130596135426984d91072135c264842508420af407b80ff01fa03ec0c3882b0fa611dc383875907b609e441e8bcd119614bc0a784f3106a18141e7848d095905ee16584d509a6136421082bd00fe062c3ac817b0e0e026604c809708a905ee0c7807f010e135426984d91072135c41b84c905920af41f1827f179a14ac276856f0f961e740bd8797049a080415b82950a1105ee26984d709b220dc02e805710321994101817a8f97026c2a5450983e61f2a0bdc4d909a6135441c83e3069213241d181910b7a106c1fc88310ade142413f8429058a036c06b803d009205ec34982b7029609140998104987b17142904c3b83fe119261cc8f503ca24725e7c08300252f3613f816e926303dc1b2490189b2135422745bb8a6216ea46fc51d0bd616fa286c07f184d13c6278850c8b6f13d42db48d98ba214c630585308feb12042efc5590be6177a2eac5d509aa135c23746bf8a7a2f2410a45d58d7e0dd42148421058a0af41c8823b020a04e42ea822311be2f3446c4139828e03d409c47cf8376069a35fc429085a0bdc26c84d709aa110c35f87ce8fe711ec41847df8836121c1f685be8207135c26a8103020211da3e7c2c9058a06f23d2c4f50a2117a615b857109de17a424347718992179c24346818446009c0d4464d885a0b2c164805b01c9175626b84d508e115ee29585ff0a35152e26a84d90899151e27885d68a8b13d42a541e1873e121a082c4d309ae1fcc26a8429084a0784082839f074e1fb4340837b021611c2082c4d309ae1fcc26c87f109aa1fd4264842d05960b2408286d703220f8c13f851f09620abc126824f0bfa18143b8868109da13cc2e9852f08ca05bc1a3834b010e1f7c326805d01c9041626c84d5089a113c26984d70fe61fc42648547090e179c2f485ef09da13bc27985fd0baa148408286810326051401e85450c9a041e104834b08c9041626a84d30fea132408381050fda1f3c1ed82790961151e12782490d0204143e7451f84fe0f8c24384b10bce105e2ff85fc83c3134c0f08771082e147c5e74545885a0b2c164857a8a3f134c26c87f1040e135c3f9824d099200f40db85450a8e13bc27885d50a3e119420c8347069605143ef864d00b21a0220bc4c909a6135c3f981e10ee2093426c87f1040e10b42148417074611943ef85d509de15140db803d05ed15ee04e80e483c32f2c0f042258b7215ea0f0c4d30876136426a844f058a078411287ce83c3134c26b87f30fbe0e8c26c87f1068e132416482bd0492121c2f48901126213bc2ea846503c207bc3d24c37840e119261ac1510926234a619c0f5030d30c60b68c2f8a5e13cc30284b0985b01dc17d4c2b92460c9449a4bfb84c22f760798bdc8be30d742d0c00b0b42173427144f98be213e22a0c54117f60ba2614c3b506b51afe1118470881b134c20684308d770fa40b8427d84fa09d413886be84fb1aec13e86e0984f0af421081888f6715fc174473b8ade0ada391c73b016602c4391473b8e7602bc3d9456d8ada0ada3aec2610431171e27a85c687db13bc2f442978ee20a5c3ae409f83320fb404f81708b8713cc2e1841a8adb15b4304c60b0c11144e2f985128ac717fc2b14c25843e0adc2b185ff0add308e0b2859f0a471784291486390c6218416648ed91d623b41664c218336052c21482cc8acb17ac2b24225833e0a141124c1f880e0f3260ec5cd0aa1306e17d8bbb977607120a5c19b029506160cb829f030930662c8859e982f16e42fb4c158182304e607858098232e842c74c0b84fe302a607c5e10a09130626583f70981137e2bf84df0b1e0bea606c4cb0981302e26683e3056e05bc2b785ff0a5515ce15b85d70bb215ca604c59f0beb17842fa45b18c1616c2603c5d10b37182c2cd455797762efa296cc050385073629684f10aae0732602cbc10a9914562e6851497f32fe417345858b721612601c2ff1776071a2aac07503c6071a275c4eb0aa930062a984e78016139627384e497ff0bfc5dd8bae97672ecc1734bfd8a820bac5fdc4eb0b0d140e2f9850297ab2f540d84bf98b0a16e429f4bf7804e004a5fac35d17e72fbc1754bf187020bac5cd8bef8afe17cc2ce45918bc216425f6c23104312fae118838117b92fa610b8bdb06b5168e2dc85a297cf17342d04be5860211325f1c03b035d2f860f281c297bf03d40094bdd86ba08645edc5a30b72157a5ecc03303d606c25e6c23117992486499832512412f5e26a84d3177a12825eac53909be156410c4bd3804e04525e8c5590be600dc29c81ae979f136426b842d08520bdc2214bcd845e22b227ec5f109f92f2e26b84d506ea11ba5e4c5cd0ab92f1e17e8bc5801616445e1c5e109c12f065d081ac977f01f417e4b9980fa2e625dec2c1057a099a5ddc553177316e42ca4bb780f60bfa5dac32505fe0bac5d9cbab0b1d2ec603f8012975f01e40e34bad8aa6071a5d5c5f30afd153e2f0854e975300ec5d24ba783ca2e745d2c1b1174715345d0c5f30a712e7e19282ea973b01e40f281c6973703c41ae4b99864a0bfa5cbc03b0361) (ReplayFast.packedGroup 6 0x2f5c0418927084a0b04165807f02e20b2415e826d03de017645f892d04ca109421083d100ba12e4495451d8f52123c3d7405d89a6017406a845b1001146e27b888f111221ec1658c27084a0b04040817109b2135426982bd089a0c1424f889704da040c25c889489ef136426a84f7089d143e24784950ff513de5eb850f00fe21ec17c842508420b0415e826d07a2225c27b826507761ff2287c1c900d2136426a84d3089a0c3c28784a1093e09541d785118aae0712287c2c9057a07bc21282c1057a09b4165817109b21354226830f039201a428685950b72154c09681c48a1b0be4212842107a22efc17d850901330264285c45d08b6017204cc4d901aa115c3d586c7092a0262284c8c7077624d2282c8c704ca24d227bc88f064a221222cc4d909a61d1c3a284590e4913d6078835a89e71c8c32844ef81d205d401884ed8182002c5e18504895b134461b4485841a03821f0c405098d0e6e2058390872708c413081b106872e8c0e0424d89a2118a122c27f095d045e20782a7098d044608b800f022107d620d85bb030107862db85368317009c0d3416f832a022c1f0816e81cb064413d808902dd038e07b837506cd025620d88df0281015e04a802300ae01fc1224095812a007c212842d0a960c7c02b80830489025602e84d309aa10b416482cb01ca199c1a58209032a015c05684c908520af417b881b020e176c0f785c50f9a143c61c82ef01b1016e2a081ae80af134c26a842d05920b2c02b80e30315016628885790b15015e26984d50316015c04a803d09aa134c26b883b00b601643cc8695049a064c1d381450a4217142a481b6812b017426a84d3040e08243cc805b0ccd015e26984d5012a1a5426b84d90886015c0c5c667085a108416482bd03e902560c5813f003e018404a8bde83170d0c0c5801f00c20254009418b89aa134c21082bd0596062c0f0875a812b10b416482cb01c20254480434389aa134c21082bd0596062c3ad818f00ba206c1a3803d09b2135c264844300ae199c104834301b2143c2e285db020d0d0e26a84d305920af405781ed0f99078607b81e083eb0cec0fa84d509a6208c02e87cd08b6135426988230f9a02cc44742ab8bb60aa62e2850e84f308241a580d6848b004c26a84d30596108415e80f701ea061c3ad81e189aa134c26b883b0852108416282bd072608f4419810508f6048c456416d8b8a14ba081c1030e061b8c0ad86aa8207040c39c814f101904b6096826504be245a099c15b11a504be27a8536825b234c13088b6821315cc232410382a205343aa40d589a6035436540ff920e22cc07dc2650389035626a84d30f9a1f1c61a87b081330544469405d89a613641658099084a0b0402e81710e0d017602e8099085a109418f854a81a7180427780d281a30764227405d85f2136426980d1106a134c26c82bd0842017408c82cb030e1d641f9814f09aa20e413f83e303220b040b6852909ee16d41de848d092604b2068c4d509a6136441c827f07c6064426480d11861034e2d4836e81a3134c26c82bd0842017408c82cb030e1d641608177029a203c069882b01a2123413640d389a6136415e842100ba046416581870eb2035434981750212034c04185d51125034e069801281ab134c26c82bd0842017408c82cb030e1d64214811d10620d7c1c940d389a6136415e842100ba046416581870eb20534407817708520b04135848d0796034441580ff0d2604741c9883081a3135426984d9107209fc1f181910132135c41b84c9085a0b2c164839f095a17f4276851b0b7a106c2a5830110420d0c19f8665103203943268059007a1e5c349824d0289017626c84d309aa20e413f805d09da17f41f184c90961033e13f83e3032205ba02ec4d309b2064426b88370a36017434983a7049e050202ec05d058a22a415e823d020a2f2c284405d8132134c26b84d9085a0b2c164805d0cca039402b80590885017626984d709b220dc02e8831073616f429984d510720f8c0c880990992033c1548245020a04bc0a3875907f2106c0c080d501a22102067c5e709a6136426b883700ba20c41cd80cf0ade135441c827f0322132416082bd056e121423d8105025e1d641458267101d033e15784d309ae136441b84c9090d017626984d900ba1f4c2f384d7106e13240998105048a042c0f0882a80bb15bc299851b09aa134c26c883904fe064404c84d7106e132421682cb0592092407d86930206104c1cd83a310622064067813102661d640828291056e060405680e10cca017406940cf8baa22a202ec4d909a610a416282ab040a033c3cb818100ba1d64098814a81a7134c26c84d7106e040c1d18819073620c4209851b01f61a4c124856f0a66135441c827f03220264264885d026204cc3ac810505220adc0c0820501a61e5c02e88408207134c26c84d7106e09243b840fb849206441d381408133135426984d91072135c41b808701f61a4c0c983a7049e09e427982790046026400980f5020622a213cc4d309b209e43ac80fb0d260b1415e8119023608f4082450989a6135c26c88370852108445683930fe511562f5851c84f311540118279002513ce38383e3179a15ec0a044778ae20ada22ac2cb0a1909e621082cb057a30ca096c26b101d04ae28e85eb0a1503f627985ac81f7021c07e80fb0046)) (q (ReplayFast.packedGroup 6 0x257a2f5c32505f500260048ba48bc706940d381c9043616a22b8c25f0ae116fe07985be8bc3105c39d45d9980207122ebcc1105f5175605980d88b9b08cc07582188abb07242ae45cb8446069a105c28504160b322e4c0270349171e436886b0599171646188c10599170660081c2834706cc0d145bf8462085229ec21b034d11e623c853c87db0fb424345bd839206922ddc037035d15e60768385046a15e22dcc3810ad116de0128bb08a6f03bc29b45758aea165a2dac25f09c916ce00c896e8b5b0064015847a81572f2421640a78156003405342a38946128415183e08b530714271c4e3042d1666077825f17d916561d7830f177d162e205825509490dce07b837306cd16261d7837d06d10f1e1e083c70861137e19284df173d15fe60c835a891700bc17444438916110a15ec2bd0aa515ee2d083588af300dc0934577846a00dc0d8457589d6070a2b9c02f12b90b9619282e48ae308c4272456f83c600cc0d8456b974a070a2b4c03b05d1159e0a3801f00c915860f181c28abb06cc0d2455789ce157c10a41a38436068a2a5c03905d1152600c895a88ef07fc23b45398056139a27fc029019a005c23d84ff012114be079807d0a5d14de12f8217038a14d610d81c9035114ce16582e886730ce426b452f876e097c17f82190a42165a28fc3b71735134e266851e825b00e4096411789a6045a295c1911815091626682448a53134461d4487899e121a25ec4cb097912fe26584be8957133425540db832a036a06bc19501ad11962688464828b064c0a24141832605020a1c193028512c626684b08953133425444af899a12ba293c5c50b1114962e2853489bb15ac26e45218ad6158228cc56b0a3113ee2b584fa8a3b16e429345178b72145a280c5b90a01146e2f585b28a1b17ac2d4450b8bd615a2284c5ff0b31141e2e6852489ff178427f441b8b82106a274c5bf0835136e2de841a856f15d415b400b89b6002a26ec4e90015135e26e800a82fb063c0be417f831e05fa06cc19501b106060c78180868f0d1c25643e189a60f82242c19d090909e60ca8278820f134408344d583321aea070c19d01c1061e0cb8186898f134c263448b89ae122a0c4c1970311131626984c4896f135425b409f850e027a282c21909c6071227bc2b70836171c2bb44ef856e15e42bb44e58432071c271cc1d0ab9138603f80dd0149136617f8c1906b907de0798bea83e307c415c81f6899301cc277405b8076016a25dc0f306b1124e1a5841b0b8217642eb810688bf126c60b8594885b138c0054421802a004a181c0cd017d0b2e5d5855885930ee41ad42c187720d7215ec5b90a0d04b61c382ea816f0ee45cd405797ae0b0415e826900ae146c210842d015a0cec16481ed09b2135c269812d0f4e1eac3d687b10606015c28d845f006606c429c85f30a9a02dc491832b126902de16082bd04da0b2c0568c27016e1414132832b117502de28d82c9057a02b40f68721016e071a23dc4e1001511e62e685e288bf23d419588fc88530bac212cbab0a990776175845f03ba1602162c03b17f22e5a0eec5e10b9505c65e282fe820b06c406ac00b09ca14fa04cc03b0131034603e8bfe812f0e0c01c846280af2f5c02b405d80720e1c231405785920af40f782c104da015c17c805d09b2135c26a84d308521084162823b025a05c40ee8321084a035461c809711fa22cc47884b900f203bc408810508f608cc402889f072203e4009801508c600bc4248021003a0342231c2eb08b3002c2bf85f309b9109626c84d509a61ec43d7848f17ca1ea204bc2bd058a08ec26c84d501aa0794487823117ca025a0eec2bd058a08ec269842501aa077447e84b90a162002212c4d909ae134c3d387b10f5a1eac3cf830388f2115c49941dd857a0b1411d84d9099203540f281dd121e08c408287d90faa12ec1a08463180e0cb20b8c907124605c401d8302867317cc3d9430391a624e448b80ef04622f520b8c93503ca241a099c4b908c103fe2f985c881ab24cc0f2890481332ff40d840858392021204bc4d5020a1f5c24787da80af0264212842107a20b0415e826d012e24b449382c9057a07bc02b892a812f0354212842107a20b0415e826d09a610b4164833501fe025c0f789210f521ec425c850881ff0b0415e826d0592141413281ef119e015e25c805681ab01f426c84d5089a113c18781c90386154c2dc859518560bea04cc1db05820af413684d909aa026403e844d089e0c3c04f81c90a1a16542dc8553038a14140f280fe8133249c0f288f8812f135426987fd1002123c3ff408580fa306a02ecbd700b9015e26980570f8e124c3d8405d89b2135422784f7015a136426a805d06060ce202ec52905820af413682cb09ee02b461382c903e61354212805d010205c404280d50132025c22c87bb0f7204cc3d3409989aa24d4282851c812f035426c809908ae1f12042c51b09ed017616082bd04da0b2427b80ad03e614844938085012e0172294c4d909aa109421083d1060a1132290c4d909aa113c27b806909b213540e4844d061e14a42908c2c8a5313dc1948327123914862ca85b90aa6070c28dc1e903c623f2099c491026513de28d8083085a13dc21083348a3713dc28d84d909aa2224181c3030899146e216842105f20cd219cc42d08420ce227bc4f70a36) (ReplayFast.packedGroup 6 0x66433486a7049e0e9c2438199033a065c30d85e70bda105c2a3821d0d52111408386a48223036c1c9819d033219ac36f83a7049e044430e814f02d21b6424385e70bda105c2a381070dba1114338821d87aa12a20b4c19703321a6c1f9819d0c3a19ac12783a7099e06341a283d30fbd053e0cb819902221a6c1f9819d0c3a0e4c33580db0dbe093c1d384cf031a0ec40a786d9068a1f7a0a7c3930762065c0cc81110d360fcc0ce861d0cd6036c36f83a7099e06340a785e70bde105c2e1834b0dba1114224867104fa12c20a7c3930cd6036c36f824f074e121a088c3930cd6036c36f824f074e133c0ce8197031a053c1eb862d022219c40b483bb07660874397844509261cca10ec3450116136c284831282d3065c0ce862d01ca1ffc1c98199090e17b42a381070e66111422380a70e5e1c6c046887482230e4c33580db0dbe093c1d384d281b703943ff83930586065c0cc82bf058e0aec0cd80db043a19ac125814f07ae206408181690ce2123c13f84a90c0215941238111044623b2123c19708d61c9c123821e84970e4c10e87ff032e06640cd88190206119c0cc819d0c3a19ac0cd8671091e0f5425486030a8e041c36e843f087a143c357421d8ffe0e4c0ce81970332066c0a8815b0c3619a440c8103092a05a435482750956180c2a381070d4a10fc21e850f0d2d05a60cd819908cd036e07287ff0726108c0ce819703320aec06d867502d205ac26884c502060a3423486230412041c10e85dd0ba6105c220827504de092c380446989a20e4c33a819d032e06340a682730c6a082408385dd0ba613bc20b82470e5211a40b6871f096111060c68199095613bc3808247049711a4366421d832e06641c987ff1032040c351828b0cea063412c849104c611a436682470e76158c10e416981b603943ff816882d7065c0cc86fd029a1d3a0b4c19703320e4c21182bb098a040c33a819d033610fc21e806702d212dc023804d0ca905a60cb81990d6a053438a40db81ca1ffc1c981970332206408180db0c0a201a06dc1970e6206641c980e50ffe206408183ff09961cd40ce864f03361a2436d818d04120d2c08385db0bba0aa40b4877308821fdc02483a501b605ac2e14169808e092c06d816909dd18160ce864f03361a2421f843d0ee6143e0338047096f215c42a84b910a105be1c986ff101105b61c9819703321d52072c821126e0e4c4888263057e109c25b8423033a065c0cc82bb098a040c24786db0c9e202c13f83e30962180c302854702da041c40380e502de1e6c224850e9043108c15d84c709491bfe0cb81990dfd0e4e1c987ff1191206e18882fc9033108c15d84c487270e4c46441ed858e0aec0f64753841209321c9c39311691cde25c84808727234439b88c5119a22c445c81e507251d46040831d06151cde0e48681115d1c0e0e486808c2303ac27344f78376017a15bc1bb034909e61c0870282f30ca40f4857482ef184425f414182ee0d2c10484f7056e05ac1548c3d04f205d40a04177841205e40bb82b7187a050239ac1970e62066414c81030dc3108c15d84c688cf11a423381108dbf065c0cc8735029e1b7a338c19703321b82335c1970332066c335814f0ce11bfe37f814d0ea11c7e0a683e30ea519d60cb8199033619d40a6866c8923065c0cc849509221d52247c1970332123c370c6e10e6d143e0cb81990a1e1c7a408c1e50ae1158603a8560901f03cc2f8480d80f21372402c03b09b90af615e81c685830b041dc8c2290030c2c1a6830c8fff12cc25147ab8ab6167c10b835b04360dac08a420b869a082c1b487ab06cd1ff600e8bb08ff70d6c60484988fe70e145ee47db833a065c06247cd8f9a01a403c806f10be06740cc831d0fb313a405147d791720bbc42247d580fa01d444347d38046028a3e6c07d00f222f2274c02309d105fe1ff829902fd1f2e05582188eb706740cd81b3008e019c41f44e985860afc16382bb004e218a242c02503aa06a21ecc2ef0eb50d4602f806506a21212095c12b01b102be0578295030106261a283d909d106160c2829f03120e3c2038368859303c416441cf83a6073c16647c789f2014a3e2c38306b1103e3e2840f06520cac5a9440f96be0c9c5ab42a7854e103c0c447c5946228ac1928a2c8f73033402947b387960da23d8c5a506b11ebe03a84dc8f5b00bc01d89828a33049c17585190b0d1eae1d48409881210c23d4c3cb0615061e14f8407030d1e9e11780eb01aa06ba105c3e707d60d9a02bc05704150f1e02b83c68863015c21842cd80ae0b323cfc03505cd1e761d7832106191d563aa87528dc3053c37041c18aba0702308c61104991c7e3768743029a1fe238dc6990e3e054438d40dd81ba01823b8c22f006e2f521c9c03b07251d6e1c3823500b51d56405814d0e011d1613084e481a30eec13280d089c30074270473980ea02fa390cbab05cd0af615e80c08e0708c404c46e397722efa365c07d18051b1e0798be88aeb01f42ba453d836614f22bac57505f51aee0ba80c08d2b07ac01981ac8d27007c0094667882e136a332c07d05f513fe03584fe8ca301bc28244fb89f6161a308c5470c211936040831d0611182e03781c2883701bc1308504855f065420d84e909e2115406c82af028917fe07c83648bfb1164173457181de15c22f9c02d006e))) (q (q (ReplayFast.packedGroup 6 0x27523a9cb7b150e1bdc59b474f950e1ca459b474384661fca39dc01b138903ee03c80fa8e6b06ec0884159806e0564273473383aa1a02398c3b7176d02a618e81d5015212121d8c3b109351cbe13089f886bb1214088821b03662f4410a4159870a145c2d1857902b20d72394c07904be1bfa28ac0f513fd049e1c28233085a203c28a8bc9024e056c2e6472781ea295a38fc0d517b11876259861d0ffd14f62598474837f06fc10c44bb870a12ec117853c8e370f3406d471580de26a229cc0190a711c060ba81648aff148409042c1876e15fc16046ff806e08bc3e54121843204840b246fd83d2071a37bc037045e1442376c07d04c21f2a288c2610a211b7e16487fb0b3e1334094852302c513860ea84e08dbb079406845c380fa0bfa135c03304c201d42e142598576109c15f826b04b11b6e29f81ae8db308bc1198b468d2f01cc01881750d2e10b2366c0f514ed1afe07a8a728d7b03d454b46b581ea294a357c0f51529102603a84088a6f01cc01881750a6e10b2354c0f514b11a9e07a8a808b7703d453e453d8b3a16945d085210b7614f42df446d803611b2351c0f514e91a6e07a8a548d2f1454093468981ea299a311c0190c4519d62a7867183920fb2311c02b001e039c311424b8aa6092a316c42d09ce18b2336c3850202173230acc0d030204be09786148cd701e4327c1e509ce14fc2a9864e8cd303d452841a381ce068a296c2230a5a1a02308c59f0c221692296c1a7039206cc296465583ca193e0e1855d035918d607a8a688c4701e4311424b8abe092a0d1c079034518b65e485530495188e2d6842d0a9e2f24125461d893e131e15084c68c23153c290824a8bdb00dc2f646058a9e16b22f7c70302d917b612f822f174d041601b822f0209068e27381a28bd30ca426445dd80f22e7401b8c00881300cc20445c3980215522e0c0f514dd168611785568427006c4e441a38abe154c29f800f01ce097c1f682130392068c0d7457182ea097c10e44c983d21322234c4690431159603789e48813139c204454b83d217022a2c1650246086229bc50702c9146612f8b9c8a2307945ea42c180f60b02287c0f51495124e07b84928a132a9407c8a4689eb03d452444d381ee2ad2267c261038d0fb603c83ec892303dc24844c581ee03d453044b781ea297a258c03908b20e32255cbb305f5125600d89c6888305d4220449381ea29ea248c0f5149d123e03684dc89170e345f782bc836b06d42a285dc88db01b4273446b8d7e06ba05ec503017911a60b2851d0abd119e01a8c1505cd112e19581eb0991111601c8a5888830e1c093443f80720cac0f48175043910f601d802f130910262a9856083bb07a419581dc87e703d452d43ed84be07121f5c0f5148d0f7e118805a87af03d453543d587020ba21e9c02f05de0b9a1d9c2330fe90ec629085f8872700e41c9424d876e01ec12643a7806e07942e0439387062fcc15e438d8706152a175c38105d502860cc819d01410d960b3816286970e0c01c8bf4862f00e4308410197b60d62054c101015109c618b8270868b0bbc245431b861a2004204410d8336066408641d783ae07441664313876e13d2160c3b705f90af607687c4855709945ce429987ca0fac1854055822604fc02a428d871a0d92145c2eb04fb1e741ae420b87961ea4105830c84ef0edc03d8bc684eb01f40e2427384c60ee45ee4271863610c212cc3cf01b5093e0768039070620343d8424d8b420d6a125c0790a6d091e07987aa848b13442494109832a042210ec0750579080e01b87a683ff00e428c418d80f215c20c4c079102105be07882c0829b08240a6410383fe040a0b6c07d0a2105ae07a869281bb007406e4169807606b20a8c3e30489053e19581eb013105361a580d705561d4a0a0c38705d1044601281d50349040e22d824c81cb0f8c25840db81ca04440a7814d01b609ec13b827f0f361f44405846d0896200c16c87f881b704440cb814d0e6206641c980e50ffe2064081829901b605bc0cd8689049e0e9c0ce864f099e06340a0879b040617a20a0c111029a06341c981970e620674327814f03361a2406d816f099e093c0cc80e50ffe20640818299074e050440383ff088e11240b687f907c612c41a28666829b053c06d811102de0e4c33a83a7049e0534269816c829b0e4c088818d01b605bc0a782730cea093c0ce8197029a18d40cc80e50ffe2064081828d02a205ac22284470e86029c045826510e90546267810984120d2c084414f81b604440b784cf01ca1ffc1c9819d032e06340cc819b0db6188c33686a3074e093c40c810307fe053c138827504de1af438086cd089611b437686f707da06220a7c151032e066408886a3072603943ff881902060ffc36d828b01b605bc0cd866d049e0e9c0ce8623099e06340b482030412053c35e816b02da112425586ed082e0d141ef84da82d3133c0c685e882a3065c0cc839301ca1ffc088881902061b6c351828b01b605bc0cd866d049e0e9c267818d04b212442f4814f8332067431186db0726080c10486bd088e05aa088c0e50ffe0e4c211819703320aec088814f092a05a20a7c393022205440cb819b0332056c33480db0d4e093c1d384cf033a186c07287ff0846063415d814f0d3a0d141e984870bde170c1f88169898a040a0a7c1970336) (ReplayFast.packedGroup 6 0x32604180c885e309941308a9e85670acc5bc83bb159d0ace1db83b515ad0ab617182f082ef106415982ad082a115c0bb43a38102004a1a9c20d03b105861db8160841f0d4c107439f810205aa1c9c25f09c60fb21c2c0f109cd06b60f281ac86db12cc3ff84a1080a0f941e643518b3201e4055401f803e051c1a8435d81e6005c204434b8352069410d81b308d50c6e1c083de860701cc074870085832c8c55383bb162d0a6614c82c085cb298c5908387161904ce07f8132841f083c07042c187520c6a145c07110350a0e035871e84f7303c18141bf837e03b401e827b0006005400d8157006e26f40f2852d137d09f604089b6845b03b4116427b837e03b413d8069016a2fda13dc203042a06cc10d818a837f06fc01e8aa0837f08bc07681be84df161c2d2828a849f03c416041dd806a0772122c1950489042626881088253133409441038682040a124c1e5147d08ae0f184e48423078c3b8415f8506099a0acc4b3093d049e01388e6807b03cc127803d01e6049c00d801912e6250c0ab8980824f00f4079879b024e08ac4c04157845e0d7201ec157037600840d3815905be088c01e80f304222cda0acc223023203cc3a7415780f200f40ab801505be03cc241824882af03cc3cd8aed024f0e14079803702b2049c2af85cd02ae057c289859d1735092659c8b11132e08bc12f85bc82af03cc01b857902ae049a115c02b00f2049a10ac0370b4107ee11181e18376062a0bfc32505ca2e7c167800705f5033e2598452816b033c05a817f0a1d0736118856e819f05fc05a84f502fe02d40e683eb019e003c073869b020208c41c0836b0b7e1ad20bfc21502fe0782054c00f002202a20bfc17f016a003c07383d700761a9c2dd83810cd60b7c16b81fa83c302d40bf81e0843f0e04533421582fe02d41f941f7806628020f0c0f514f1068e09f813a82ff05fc0078215070207dc0d186110a3d068e0d181e1016a17020fbc22b034705fc10a800f01ce00ec11881f702020b7c0d141f782fe08540f080b5096e0edc12f81f683c30924067826f043e05fc10a8381016a003c07380110c220d645cd82df075e0784186861d06661452137c21f016a1afa124c21f045702d4354421f82fe085401d838101ce01e436f859904fa0b542ac8bab0b7108560bf80b50d461a2400780e70d5e097c28841fb80760d645f782e883c30e0401a807304f905fe05a81e1016a097c0fd85990ab6153c5ce817e83ff03d452e41fb81ea2a220f0c0f514d905fe07a8a84816b02d40fd82150c6902d610a827b03f602d456080e7043d02d610a81fb155e033c17c827b042a07ec564803907061234073823504fa08ac29f85e50aee12041248393069607fc1b683f1077a02d40f0817e84931174562421f80fa08b210ac0e704f60e0c0fd84bb04562aec2af85e50466173423f8215049209bc10f85630bce121c1d1839f091512ee13d80e7045e06fe115822d0a7e157c0df8b9684f707ec55f81fb019e003c0738ad5070a08cc5508ad3096611d4558836b097507ee073824f03f508b613d8039070608b42bd427d81ce004426e84630b4a09f20fdc0cf03f60dac16f800f01ce177c57d852116ae19ac59345df81ce1ca43a98b39070a08cc2dfc4b308e907ee0fd80e716b60e141ac85a50a42123c57d8b590e66278a290c037164d07ee07381fb0907097c33641fb81ce07ec59c447588ea11bc10d8483042a177c23f4211845e097c33682191622265c2ad81bb0a9e19c40d241fb84be17b43368b7c819f07ec31180cf0e4d04061c0810106b216742d28ba10a4208442df462383f6033c56581fb019e2ab4326800f01ce08ac29f855f0c462af2326c1fb019e2b5a31ac27b157d188e117821504220862288c03b03ca0702108c21b0422069c24bc1b317c504061c0810117d907061a1821b042e15642ad8ba10a9e07040d64343834e06a40d981c9068606b21c6c9c30c9a2bf20fdc0cf03f60e3434d84f50a1e039c01d82310a2219a21c6c1fb019e0e0c11585e5071a2b2455782350e6e2b121c6c1fb0456157c06780e704c2173410c822f15750af626584cd092d08ae2c285a3071a0b4c15e41fb819e2afc0e680e715621bdc56841cd81ea2932067c0cf0456188c00d81fb0c6a1ccc0e646238c4608ac06786350d9a003c073803b0cd61af236fc38102021662311c22b019e03d4545422b8456039c127c24f04f70b7c16b848a849f01e4127822d85a612c2115c0cf001e2d745898b810c46088c3e7899883f703d44da41cd81ea2a6a067c7430456033c13280790772039c116800f01ce0fcc1eb803b0cd616ea067c26500f20ee40738383007202dc2cf85a50a46153c2fa848f02c62ebc07d849903f609ec0e680ce845b006c16f86de84571d0c115822d001e1aa430880b707021a8a116c743045600ec11683b904c607dc344422d80f20ee400780e70c220d6c16f862c845701e413183b901ce0e0c01c8b9b17f6203c2cf822b045a006c291854f0bea058c5d780fb093207ec295448f8036123a2dec505037616f23a9c0e701ea1d3a3a1c26501ce1d0c5ab80f514f22c9c1dc85dd173a154c2d182df06b51d0e07a826501ce1d4c3ce87430006006c3b987548f3b2a14536818915111d0e1dc80e70e861e6e3948b388ee71bdc1178b0d0e0614123aacaed0e66)) (q (ReplayFast.packedGroup 6 0xfc15b408d833a066408e408b814206f4044801b01f62184044801b002a0b0c15f82c7057603ec090837a81130e9c15f82c70576049c0458087011a01ac018808f01d205d423d80890a460764061826701b60ebc181802706f6047c11c40c3837a0282047c0a1024e06f41d3808d0062022c03582c3057e0b1c15d85c50186023c1d783f081870e9c1c188b8811f0aec15f82c3058e171440788b4811b022c0508127074e0b0c15f82c70576023443c8083060201bc3d488b906420cec04b85c4811b028409383a7011a020c0de888b007a2202046c0a1024e06740cb82c705761ea4046888b03de030a046c3a7007a02341c18908811b049c18583af011601b41d380e904d217c2045c0a1024e022c42f826d074e0b0c15f82c7057601e4046885901060c043d488690642025c2e3408d84da01041f883af0891022e093808109d2026a044c08b033a065c0cc808d0d3a0224318408d833a065c0cc808f011a186a0d2c43308dd049e050803f019e00fc4738127060a06921afc021056d0c1621a84508603020c3ed408b833a065c0cc871d0d32022c315427b89ce2eb2136c0fb074e03a442f4269874e00dc01c88f2824302d42e340a784f611ea050c0a10602029c07d8870821b009c12540fb833a066407d40a7814e02841d380eb0f9a006c464825f0dfe23fa053c9110143043407b82bf057609a4180826d01420f3c053885f01020e4c45740fb81021f4a053c19d0332029c43a80810fb1029e1d380db033a066407d81c9014e04845d781db060a157c2e68872860b0ebc1d3819d032e147418188590106030a090c3a701d6036c3e683af0aa6154428e8bc90606048442c84e70237020c21040fb874e03ac06d87cd075e066c07d85050aa6154428e8bc902ca048408d812309ce1a0c34382db06be1a12050c3010f9a0e9c0ce8199122a219c45a8081014e028407481c908e2212a136c0f7057e0aec134826d074e03ac3e683cf060a006c37f88b0860b021c15f82c707be0c140ec43df879e036c3e683af074e114c25383df0d0223aa1efc0eb093217dc2fc851d0afe11b21ebc25f087d0f3e12f826111a10e9e1d3804101ee02d445240a3806a139a050c01d0142028a1d3c041114e0c1444d40a1818a02821c9c02501350cee07680e911810cd60208899070e2332136c30511b509665cb803b0a8108e605a890a814706740cc801d014507ce3b2878301721c620e1c26d0aa9026e0ce81990142026c05141bd857e0aec1e583de831b078c0c6411d807e029a020c11d01f201020cfc3250955047607a811c823f02d412f88c0823b10ac211819703360e4409b40ab8156085a086c42304b101160cb819b008a19fc33981230d19011602287dd023a1caa022c11f02361cf201fc1c9038601a4022803f11de227407589030466141412f88b0808b070c00880418586065c15d819b047604d201fc1c3039200fc45088ab04620bfc43b807f1132216c07781f2807f070c008800d021a0b0c15d8239008200fc11a8912807f01040e1800d033606740de819f00be212c03481c9007e22d407483a7121901060e181bd033e086c0e4822f01d600340cd819d00be01a410a803f0726211201fc19d0336010431b803f0ced01060ce819b008a010430b42ff8ac209b65d1856e838706f40ea8423085e0cd43ed87d5058e0aec0f781c9033a066413682ff0386246c47d888d10de0c9c0f1833a83870bfc16382bb03de06740cc83f3038621fc42c81e506771b04045864083870b1c15d81ef033a06640cd81e903861b0433e86410a9a022c5d58ba110ca21a40b4875b05da1e7a136c423085e0cd4492826d01ce2fda17fc3e5110605e448d426d833a065c0cd891911ee221c19581eb081219f4320872507ae00fc08d884d02d6228a0f9c25f0ca107b61d7825502d9068621182bf084e0aec0d041bd858e0afc0ec80c5033a066421d80a300fe0c040f6806903920b0c19b826d0dc20ebc0de83cf094209540f9833b07e62eec17f43f3864a0ca444143cf8966106219bc19d03360f3a0f9c919110e108c217833708560b1c15d82f7109a0bbc0f983f288770b1c15f802303b109b61638423058609b4370861d037a127c20cc44708850f3e030843b00bd0c06211842707a209b20d0c2670e35031615f842f084e0aec04d831f0602106415f82c70136109c217831f03920c3c161819d032e0aec0d0801101ce02d418680c5079e0f2c427888b09fe171a1e7c423084e03dc1e744718c0a03ea224c86710b6217c12f853683430afc163809b03b20684182c027044604320d0c305057e0b1c04d81d903421064224844388560b0c2178442809b013430c4305884e10bc04d831f057e0aec009830507bd0fce0ce819707e50c0618083de88870bdc221446b887211c220cc09b058e0afc0ec8021033a066c27b409b83aa026a136c0db057e0aec1364415980203ea10ac0eb04290dee2158199084e066c086810f04460dea19dc42f08460cec21582f7033a065c48d8851111a0bbc1f9c72307e618fc05c862e87e706740cb84f28137026c18e88e287e30afc15d83de8137109c21782f9063e026c0ea830f033a065c16382bb03de030c0e488e502f221f21f2c3e5111a21fc0f283250ae90f9619381790aea078c47d43df84ce036a1ebc003000215aa1dec3af01c5) (ReplayFast.packedGroup 6 0x105c254878307fa1c62083c17707fa18ec083878082ef1c5c294870a828b051435887750c761e043be878307c60e74122414582ee05143ca876502061c620bbc7110ec2040c3c44145831e0e4c1c485fb073a14c4386875f015e18e2087c4b308de10dc259846f0912113415f853d04a20dec0a28315011e0f2408787ff0572057a0a2c4b30a7a11bc12881d9089a0afc246818703020cf41a78177054a063c0a2877f0e261ddc3c3879107fa076a0a2c14507ea0fe43874145832a0e943c187950ef61d940f982e3028906563b587110ec21df419d8788831f063c0ca862882ef060419e8187096614f4237825103b2113415f848d0942015c04f828f02ee0a5c1d38209099a08ec23e86ad0ed20e643b5423b87561e320bbc77f0f261ddc3c387910f1e05dc1fd81db873a0e220c0c18703b612cc226837b0a7a11bc12881d909120afc246808f07de1014250809f00ae0a3c1d3831f010e0274063823b0efe1c4c3b1878f081e0604081423b841204a435c847d0d5908263cc847d0edd076e259844d06f614f42378251057e05643ff861d0542107c19b41878966113408b84a102b20cd42ff818683b30a8c14d823a80af0a7402b41b5810e0c7a0c9c6cf08fa1baa0c0c23301d611d20bdc397072617ec304853102f616c425e81b503b2063c091818107120e2c0c983230f79076626686ab0eb2076c3a341b5899a1f9436b81db0fe1035e10481b481730e4c09486030de21b1431086a10dca13c405c81fd0692035a0dec28504a2023414481bd03b21d2441388250fce1bd40c784cd01ca081c120827f0bc106f61d88241076612f437d87c1105a20ac13f81930a1606440de43b38c1a183c20b850b03261b0c0a887be87631fb439687a302fa1f820ecc28504a20234144822303b2021c04e83b10da204a43f543b182460904319869f0e9a1d2c104852a874f0ec43c3876b0e22048c1d343b1875612f43068613082e14941c987910ede1c640f987830246050a1d5c7930f321e143cb86b9072e13340edc34103b50e9e3c687110ec205f43be43a5872e0e221ccc39d03b50e4e1ed84a8871313341ed84db082e12a2165c19507320b2a1bdc41d07ce187219dc12302050a961528056866f031418f41b5848206ac0da433582b20f9c60f432f87ce1004047410f82b21ffc261810e857f12cc0d2844e847311f411c82be864f0bbc2b4431d87621732183c3cb060d04ce14681e902661532185c1c906bd02a604080250152004a182c02f05de0c942fe43018032006c4ae830113650c0e1118bd286031cd452c42fd80760b7217bc1e30ac200cc60242dd835a2e8c12941af846206ba166c387046a053a006c14700190afe23e82be85970d2426d42c78da21bd423e86fa801b0034030417d852a05f2023c1fd008e175214bc3f507ee1e12147c29705260a3c3b3404d858e013432942c78096011c34542c381d2177215fc293098108e611c8388828300e40a042bb810603ea15bc147026905860c8818f02c10ad61c0835885630014001822f0b69052e16e82df049d044e111837508e6052c08942af84c216a205ec06b0052033405e84d6827b05cc1be813c81a7034c257429988060d340474291810203ea146c0750df90a06193879e84e304b416585cc84db0dc414642698656096e212879e84a70794305423d804e172a11cc51b0c1d08de113849684170f2c1b3409781da025a0e7c3f7039d064e12081ab046d02560c983dd012906d61a3804b036905f61ff80b908ba1852081c10301720a540be41458682116c0818c07065d050e14883fd030101260248243074a050a095c2af05620ad4095814483eb199403e8bc483df0dd449840e584fe03920edc19107c6199c0a841d787fa07d20a5c2530756052a0e7c47d097906f62688476834303cc0788ac6833b0c940f286ca824b08d41c381248337006400d893c83330ecc2e6417d91b20602097c25b07fe097c130817d025e12f20cbc3c3061505a6188824e82c7154c28e8162826f03cc10b412795b62b7c1da8ae8824301f403789d6823f03d40a38136823b2ff40b4410f8502023201fc03f053103ee01f820a81b700fc13840c5807e075a061c03f039d015e01f8056814300fc1e3409b807e1032047c03f0861023601f82cc811700d422c879e8113079413d406784c209ea022c3b505f901065dc85ea807f00fc06280670b92022401f831d008221a404581b3008a247a033c04111c101161d380e904d223cc23682350db50106044803f063a0e9c04580e90f9a03140ce819b0072023426e84d70b0e2e84020835f008a0bb403381b311d2235c11a8be2808b0e9c01c814111d101063e6808b011200fc18e808d085e10ac17b83a7007203a426b8ba109ba161c0208423033a065c1ca804505de211c42a8577046a0e1c09681db0d2e0c840638842808b0e9c02082c3057608f4022408d807e031400a801b0032218415b883e8117022401f831d1172023419a8089007e0c7442f801b0f9a0e9c0ce819b1162022c17680670366080c45a408d90be006c45c87d7066a022e1d380390f9a0ce407588b48113022401f8427085e0c7c0cc819b0046026c008807f021e022c1ba81a081170e9c49488c91122214c00c85e9125d022601f8427085e0c7c00e8336807f022400a801b0032022c0468861107e)))) (q (q (q (ReplayFast.packedGroup 6 0x38c02c81ee83b7076c02d41f380fa04160f2810483b72a745558aa1154e2a7c01d81e500fa0c9411882c503620b3c2eb41d9807600bc4b141d786ea011a02cc37d00b10746231858902e1073e1e083728387117c2e14137843604da050c4b9014106f65e2828a836b0df40f78aa8834b0df409c419587020d1204fc32b03d6027a02dc05b154607841118ada832708c42ab84e7043614fc0d381b3035d016e56e8ac115b62acc4b38acd1546016c17781950635016e56d805b03de2b6202dcab315b62b74566837d15462b04118819305de016c0cac1b30479064e0fd8966832307a413d418f806a0baa030c33100c105f6118841a822b0d9408a40a183ca05f2047c08f01420e3c1b4418781e613620c2c01b003224ea0c1c319062a023a0c0c26101d608420bec2350aee11e4240417b80ea01e45024177803225da0b1c1e51752094a0b0c37d0f650126118825f0091057e01a832b08520a320abc23104c2070a0a0c173056d007600e83a2825b01d40f18bc109ad040619481e90d950196017803b12dd0186199808e802302d40ab8aa5016a2aac2848aa1154e2a74008853f03ca15da008c0b50a122a9c5558a9d059a28141c3800f01ce00442c28517025a05041a2810106420bb44b0813f061a0194030836306c20efc1e2843901be0eb40474157816a055c07b8b1c82af02d407b8b1b15e206240a8c0b515fd05361328132828b01cc01886ba8287281c03d8a20826307a401885708257153c146412980fa133a092c36d008d047601c8440822f03bc1a8410581d60412087c0330505041e074872882070fdc11c40bd802e02f2080c037024903f607684b081cb03c413b40e181e2093206cc07b02c1035e07586f681a703dc13640c98526073a063c0f3020103160778468817303ac0ab40b380f203bc12f8163175d02c6077825f04f502be09a8394815b0794505409f8076047204ec4b506a5026e53f823115310256548823114f5023611a8b6e80b30ebc5da40578036273a024c0750455011e02384b30349011e29e82bf050a12cc2378251091a1134244837b012a10e4024843703b2011c25184a101ca045c15283e1011e0274144833d01360e6c1ca83550232027c02b805907ba023408380ad06de169c2d585310a8e12b43ab87ef028602c433140ad88260e743a0881702061eda046c3dd0322023413f81510482034c2fd8413073a14c4324872b015e1e8204dc4b308de11341bd8489008e039404783150172128a046c4cd04fe054430186070a8e13bc25681fd040a191202cc0b302a217ec30185310a8e12b405640578192038437486270e0a1b2406b86d4809b102c263404780b2011c0ac840b0c39011e02c84b308de14f412882bf050a1134244837b012a015c04e81d9086e10e4024848d065e100424e809f067a0e441ca835506c60464026808d020e02cc1ee809b026203141b785af0b561e942a384ad0cc61f240238690818b0e841ce868e8137031c04d40b3902a20a43f5865f01ae1efa04dc19107ba0314103809b0bb603f41b7839d0f6e02cc32c40c58eae205c33187c910720a54058839d0996075a046c11907c605442fd86010c0614c42868547011a12b4056836f08260e7432b87b5015e1cfa056c81d0e961fa4062865c811b0a7c0af404d8232043c098829f030a023405681f9009a1bcc38287070dce189437c866f07f60e7402583db0255013623285d10bb6174c30482a9082e01341c98129020d013630f804d01b104a638486d505260fec22b84be821f031c06480e1020e189c38280b30d910386254839308221be437786c302061a7a064c5fb0c0614c42a384ad0de61b4c3528625018b02c40a14059896611341bd8059062a107c30e80b992620f3202cc4b308de14f412882bf050a1134244837b012a015c04e805903b210dc21c8049091a023c1f780c901c210141e4809f063e021c06281d10512043c0de817b0171043e09484cd058e0e4c1ed80b90c06105c0c98547068e0b2c31240e189661134237848906f6023c0ac84c302be0afa064c117080e056204ec34f041a0274070808f011a0c7c0c180c880b314f4259846f04a20afc02b81d9086e1134244837b012a10e40248107021e023c1f78058821f12cc226846f09120dec04a853d057e10e4024843704a2076402b8107067a107c18a861d030e1274063810f105e1f243f787571072048c23e817c821f081c0a284650bb6149c08780b388b602cc1118a14820f204c3f187bb0cb6035c40f4059896611bc21b844d09120dec04a84390092041c40b8663105e20a43e4839d067e012c10280b3055a016406c4107896614f4237825103b210dc226848906f6025421c8049020e051632c86610c96191c17181ab08b62cd2083c2070136176c29385d10b360d04083810f8f7e1f0c3db839700960ab2083c34108b602cc196814d05f206d2072c4a3080a128204dc34108c902561a6829901360562024c4b308de1224226853d057e0a14128848d021e10dc0ec837b028a12840ac8057013e0cbc200833d069e0e5408c810702620a7c04681f9009203943c587990ef61dbc35b867b09960e74121878307f60252072c39301ca1aca024c6010c0611542a384650ef219e431e80490ed905162468117054a102c0478395067a0d3c08c809f020f051420881070ba6) (ReplayFast.packedGroup 6 0x2a9c177802f01e620342c383d5164100f601e82f903b601f403d897712e20a5c4b7407b80320c9401780df00f6095a076c32500e701f42fe82cf03e900f60398289007a25dc0bb8a61154a0bbc03c80e906720e1c58e403d851204ac0768971007a256a076c12b00f203b400c82ef033904ae5238a9f037e2a72039c073162a25d40ed8245005e006417780f106720e0458c4073843e0a640bd824312ee284c0bb8aa505de0cac0f4879f08ce01cc2c081530255090e14c8241048625c44a5896104be0cac10a828d05ae096a121c2ef003205ec2fe833906560e0450c404383d20cac10a825f051a15345d585030085087e10f8977154a090c12bc0ef15fd090e0418013002a2bfc03c802f08f6153c28c8af0843f087c120c0f10485087e0418013002a087c4b8896100ca02c40f2896e843f020c0098015005e087c1c0824100f22aaa120c47b0a9e090454f8aeb00220aac583424188f6153c57b85191555087e177802f067201e40378023136d08060768aff01d629820d6c01101ae2c7a0cec0fd043e0ce2064c07d064a2374575803b03ca067414981ad05562f845da846104ae097412082010ada03220e1c265038502fe60980be80870b9c0218738853b00d401c89fc853700d401d8a0a853300d4017894a814f005c053429784be0edc0ce406181060184186429580de26da149c1e5172d0a3e1c380a0851300bc01c895a850b03a420a414d86560532141c03b0889063e195818e85032fbc15a427f938a1ff44b94073865601cc2fe427d810601840c1830881ab00cc06a81cc84ef09840e0418b81e6062a0dec01b0379070601981c084a70984129418b806607340c580d484df2c640c48b1684db04245b041a5844e0692129c22f006e07c2043c08700662ee40ad425185b2039204ac6d9012a29c2126cb8b03122e1a004c1e50011091e00d89c0825303a429c400980fa0984094800909c9044e07b8112848b01f403c805a84730f2c18642378972066211ac01900362512110c01b13a10856077825f032108261308190840b00644bc41c183c607020f8c50503920d2a0eec01912e1073e00c818d12f506de00c894a83170054002800104620d2c0e482fe82e3006400d894082d7006400d894882bb006400d893e826304c40ed415b8a7e154c32a414f840606cc0d3821b042904f6204812d8aba04b209cc2210315044e0138112823b03a408e410f81ea0ada06cc0f101b10426013852c816301e405840df80320c12045c0ef03b501ee03d80f10115034e07b8692813f0df40f7408f8392095404f400d839e034c047816b01be0bcc00640db807617ac0cf84df0b1e0bb41be8ba101b5008e03f8022809b127c02684a281bb00b44a940db8ace08dc09c409f8ffe1654067409d864a1cc2045c4dd0b2e1cc2043c329185902062c28280809301cc01981e30092081413d815b02e101b60b3854f048d01260f180490a0603040a981550d9501262a6858f00921552025c227027901260ae85c28023012402580110521012e024804b00220aea02bc01b04f9012e008804b140a012455083cb06d20df454f8aab0462053c553404b80960204077805680970204025803b01de01b427385530a32097c01d84e70aa6022a025c73b0102012c11a40818102006c4e1408180920f2c57d801106d20d9c1d4837d007601b40f889c3141a078c580820903ba0cac225809f029e057c0e5846314b6090412e815d02120e3c32181830139012e0198a0e8093012c552804b021e012404080db01ba2c2c01d8177010d043e0258aa50102012c585803b1392006c043c117163901260258aa50102012c50980ef00922c72040c04b010e2a92025c1b7009602040118a47037e2a7a076c0f301da296a025c1b7136e01bc0258083047200ec00d8a9f01e6201413783811555012e0db8a050096043a121c0f3153d043e0db8aa6809706dc4db801b00d608e401d848d06562a7c07980a308c6043c29f804a847306dc55042298f8e15f2102c0750066078c276419180ea06420dbc355036e021c11482050472090c01e8548848702d43fe423986aa06dc04180230453081400a8355036e020c0438bdf003600f44d84205840a00ec1aa808701e201e408b84e70aa61464590420586aa06dc1028229002a020c5ef4205810e041c52e8087040a08e211dc117031200b44bc423992e600b411ac117162108a60438211807a2972102c1b703d7020c0b54141865607ac1628467044e05020dbc211010e08140db8015016a0e8a0dbc03b00f2097c0db404b8452012a102c08701de081402bc22b0092015a115c01b13490816043821104be00ec03681b7870a154c28c808b8aaa2852025c03b08f6303c40285cf0d2a0cac0f5808b017e012c10281b70a86182406484608423021c0778a0f00922c42107c0ef00f2097c044406d80da01cc4d2414981061a4a043cafb0076052404382f915fe0e343a88321075e2fc4582419786fa05cc08f414995f62bfc01d80f11386123c2d28b05056a0dac0238b0281bb0bd40a480dc81b702040cb8309061a0f2406d419781020ccc03080db032d083607c80fa822b03c41b58357022904ee0b9813a841300ec195842904a502761078451013a1132103c02d12a104b6019812c83fb0f2c07141f981ee0aea047c0f9011d008e0118bde80b3)) (q (ReplayFast.packedGroup 6 0x4bc06040d985de25a2025c5071792012a05bc07d0e29012e5f380f304c60ee405b804b043103461be8272819f0b2408a80b680872c3402180e2819302840ed40ad80de1762053c003161902861db80f3008e0dac127835b061e167c33a80ce80c3011c1bb837904fa0f24030408b80f203bc60083ec8113000c585403f864a00fa01ec0290079019e16785ea80cb03e45e7404985ae0b9a020c233023900f603580a68007000c07b8003007a000c0a88003016a039c58e804904660e1c55280790081012605a84c48083097c0cc827108ba139201ec0b5163500361c382368007000c580800d000600f45908041142a0124579818d03b501260088af280832c8402082bb0ffa272c00d8af30076045c0ed4041964225e4017820515e6045c553400d80062c8c580800d142a2c840ab8af2801b000c006803b15e500360018b231602003458b8b2100821ff44e5801b01161bb41188af28083000c5908b01001a2c5c03e820512f20bbc020800312f20bbc102803d160200341aa808b02322c5c03e8b2304c21bb426e83390bf20dfc08182c1093500360418693001a2c82020ca6305ca03ac19c400d840a2a9c11d8af2800700f40018049001a019402081e900fa0c9417c806703b605d40a284670a060b44064404185f2296c02081da80cf0a7403e832503a2019c14e80a080cb0be44fe8a0d03b617b4505405782aa054c0804049801a000c17c803d00ae01f419282f903b6010457580490282077202bca0d1432282c0c481da8083010c12f804106d1010e17c83af0202097c0ed400d800600f4006804305061ff403e82f900ae03b400d80591399015e0ed806701de296a021c07d05f2010c2a481dd00ae16ca021c2890085015e2f681da801b00f402b800d00ae1ff4001832505f2076c0328b070dba2baa032c2f903b60c94032808901a2079457b4089844202b2032c189007e2be202bc00300fa00f403280430046066a021c2f903b60c9402180ef03a1010e4b8802f00b22c0a01fc4b90776070a001c03d0086000c52f803f003212544ba87fd14220cac57e8131142100fe01f8a11065613240ed403f95fa00fc4ba87fd138e01bc0828aee807f03ac01c82ef03b6091412f81290b5a0ce42af852306fa0da41d785448007010c01e803f0236006c001829101f6015c11589c307ae26c2001c11b000a000c0008089065607a406c80db05e2057c10e843f0246139454f40db955a0f5c58340d994d2291c0a68a66811327f450d8a0d01ae282a01fc043007a00fc14e817b0112036400887b306fa028403381491415028652d8a47042a27f2044c17b05e20284033819101122832050ca5b148e27f4077820880cf03a40758a9e807f00f404180430d260aec01f8a5b160e2a7c17882c315d500fe15d80a105e2020c15d80a100ce0a2425c80db075e00fa06dc31d0936291c2fc80ef101900fe1b4803f06cd02861448a6912fa2ab407582ef00f20ce41c38b2480cf299c06b8af68087010c000801900ce25d424a87fd03b628440bb825f15f9019e01e8015179e006c033801d0456270c4db825f139e02840af81610441019e00a8bcf003207740db8961039e16ca021c04315fa010c0ed8aef0076083a021c0430536036c03380d900222bac54e82151415036e5828aab042a2862033c2f10142019c5068189140903665838aad143600d410a404383d6010a056caf900760362021c04315de2bf40f28975005e02c40ed4067953a282c0a68af6808700f4033804305e202b44b88a9f141a2bac1778269055502b60bd8065011203bc54e8a0502ae2aaa044c209015a09ea021c043160e0044575404380ca0364008896f153a010c505406780460aec0cb808912e22c1c54f8aeb055615345d58067064d022603280d905e2036c07780891555036e26e84e704f617e42a9855f03ca079c0ef82bd038a1d7410b88d51382072c11f8c2481b32be41078aac81430cac0994089897225840da83450b0217d455483bd0935019e04f8b0280830df40af403d808200f458d8af300ce052c55340678076038201ec041162e010401e801d139601bc00d8b1b160203cc579803b02562c82020c0670112028403e832514c22bfc57881e5045e07cc14982c50a7e0b4402040a1962a298457f81ad15e102260338201007a028403e808900fa0c941418073045a0c040f2827914cd03262c785ea8143032457e8a5b15d60e0c0088b0701422c12064c0db05060324116801b01b1036e03a806f01b206fc50587fd1381036652f801d13610326095822d14cd02261168a5a80cf019c01e8aff154a01e40448b15064a2bc401d81e50a32036c058854d05a21c82044c0ef04be01e400e821301122bc204ec38102fd019e033832505f201f412081db013a0edc2c785930b2e2e8407f850709d60364064825f0a5e061c025c04b02c9050606d82d1028105fe1ac859d0b3e2eac2c8817e829300d4195846280cf019c57e81db04de2bba033c241007a00740cb80671386006c582812b006a05245064067807a0904033829b029200f2033c01d032e019c00d811b136e269412f832b051a153416b8720832f01e414a4177865607a410e819702bd022601d808880cf04ac57b801103ca019c592412b89ba161c1c083d505a615ea070caa700f70944070403d807a25e41028b1b1602) (ReplayFast.packedGroup 6 0x2d45e78a7f146601d41168b588127009c05a80868117009c05a804d179e012407981bf01162a6c13b8a028117009c05a804d00e6021e5e7801e80e7013403980b5004e2f3c4c881a1010d01ce026807301520132039c0b5004e2f3c0798049004e01cc13089fb1346290c0b580fe80e707044d6895500de02cc51f404d809a1a040ea8073015e013434081c90116024c4f3831102162b0a049c04d00e602bc0458681039201f413081c50a9a2e8411e81b30446078406382030126251c01681af13ed024e11181e10d02072403e81c50aa62ee4112850100920c44145810b012612440b38bd306d60b8406c82b2811701cc02686810392088c02489f900362dac0f089a1005a022c5704073815e013411181e10d0207240138073017a05c403e80c113762504016809881830ed403e83110516042c5dc8965005a038205ec3b500fa0984079816d038a154c2d1804e80e70134057822303c201240b5807313d6264c188802d01ca2b2a039c049009a088c0f080af004e03cc039807d12da02cc57240af809a02bc4f7823d03661a040e4822303c2266c01682dd170502be02686810392088c0f08235017a02bc4f2898d00de0302057c0b504c2009c02d824b0c22147405740bd84460784024802713e62d8c4ce806f01e602cc5c440af848a033c02d404d815e2d9c02680b9151e009c56f80eb004628f2057c0af024e0134242821b017a2b1c5ac803b002902f61da826101e6085c363855f17720b6405e4127815e009c5b0826101e62dcc2888b86815f01245c980af004e01245b88ae900e701cc12583b705b21b8a085c265077605b2060c02d0132016a057c049171902660788414809b01345ac804d00762d9c5b08015158d0136026809916ed026e0778ade81332dcc4f680270622026413083b5017a05b42c981c9179204dc0d4409980922e0203dc46d04950136013804d170a019c5c7404d8076009c0268015137e012401d801501e603041888597024e2efa026c0f3007627c403d8b868093012409483cb01c601340968b58809b012407b81290f660f2c02680fb00d2082c1b880e305760a4401384b50262042c09c8099044e02bc2528267053e04d4046c09b045e023209cc1e3049104c60d381a9016e06cc0e489ad05fa28fa057c40b054e02ba04cc37d07962e5c04c853b0642153c18381c70b16060a097c0f706ea0c0a094c129009201b45ac804900da04b65698b7b03122dfa094c04900da048e01380da82372db40338b6081b7091406d806715c62e540768b6c81b7036c02d40ed846203b2036c375047a088c21c8472809301b4024811b16a9047601b803309262f3c517411b80760124036811b023304645b2411b80f22b0a08cc1e5022b04245b34087803204f4519406d809201b45ac8681047a07240ea81b30376278c4c5802d05ba2d5a036c06d009200ec00a802700ce2b12040c07d007628cc5b6808702b60b3c040406d809201b405a8027179e2d4c5af8b6100760794340810903aa1592036c049022a02a40368b5900da00ec51989e916de01d400d81a10255045e51989e913222db40f180438656010a08ac04916a628b401d80750207078c13640b7834e02dc0d440dd80660372063c01b0032251a060c06f00362012039c61106250126024806d847a088c259846a803f0d7c0dd839f003d0126024807316ee2dec05a802700da2f3c5b9406d804e02d40368ad2816700b400c864e80db07941db825f0a3201b40594073809201cc04acb8f004e019c5c2808317be0254149853b0a9e146456f406780760c9403e815b0b0a2ee403382e680e7009c05a807301822f3c5c340c181e600ec03e8b95018e0b7c0954073816a03cc013851104be01cc5e7805a80e700ec192807d00e6056c2c28bb905ce0b442f5407b803601bc3274049809228dc03a81028093012451e803b004e03cc5208231069607240ea8a3f02c626b2024c0491722073429f853b0b0a153c5c7807501822f84185899e8093078c01380f300922e5411880c7070201ec16a8258809301d401d832b02b6025c2c2804882072ddc0c58b7e820300cc016895681ff04b41ae40f980f203b612f80ef007607c2075c0ef04be0702070c15b1589036e1268b6081ab00ec01b81f6817700cc05d40cd979e256205fc3b5173102f61da8bbe817700ec103407784c201da05bc1c903660bda047c079050901ee03a80d480ef00e406d405380ea02da028c0f7158500f60dc8138802b052c03d4005800a000c5074005800a000c5858015003b000c5764015800600f400e805100222c2457d8015154101460088b0903c601dc019805115f500765868b1300662bec079820904c215542a98bb90b46014c00e8b0880a703cc1da8bbf05b630a2028c0f308f609ec2048591011d013e16c8c28802b00540f183b704be0ac4059855503fe01b201ec003161d00760798b1304d602d400d8019138a00744b9400b86fa089c01a800b09f211ec60780cd007a0b8c0298051035604fc09d80ba807b089c0358017001613e4066803d017a06ac0b981a3009d010e035803507a6033405f400580062bb40018005162600445848afb00862c3a002cb1102ae2bea000c00500020a041ea40db870e14cc2e640c186560f4a04bc03501e601d426b85030f5e173c2c3832b03d206440c7809708c2))) (q (q (ReplayFast.packedGroup 6 0x6012804706d6017c000816900b5000600e806100aa00045a5401d803a01843408055039200d403d405f804a011c1b589db00c6017c02d4063813a277a02fc9db004a018402a809713a5017601281fb02b9015e01480170f71013607980488097012c01c8572807f01cc593400180ea00d4000401f804e007a012cb4915ea2ae4012805b0152277400d8b37007e01540f4803501622cb201fc03f004a016c5a78083009a29cc106809f16890136012805b01522774037801b007e2d3c59b822d01d201745a283210471009603e8057130e00940408b36804b015c4c38019009a0c3c18889dd004a01fc08881d5014a06cc0658b37064a0bbc017822907a5015e0268057061e0c4427089dc80af2cdc192802100fa0bec2c684fd03760d7c39a81c913ba006c04880cb00be018c17680130072051c539404d809a261c02b873513b9015e026898700aa0c441858178809b015419481e900fa2cdc17780df08ce015c55c403f809a2d1404d805516a200fc02d8083004e0194539808b166e006401c8ab901d20254596403f966e2d4455c803f169d01365a880a300b62cdc05f83250b1e2eac59683d301e601344c340a381360154041802717be29cc05a8693130e2cdc00c82ef01fa01e455c409f813e02d42db8bcf13ba00840378987166e00bc000409f81e22ae204dcb51166e0cac04d8133169d026e1328ab88117034c4c3405b95de2cfc0458b3d03f6016c598400b81e2002a049c09302e6043c08f822701a1024e0b781a50189022e577806d167d016e02d8aef167e2d0c4c180190f5a1a040e48b2904c203cc2ec87330241016e59f808b00b6075c59e405b930600643d68b2901e6203402d408b8b0e260c0458b3d032a2d02045c58713060bbc3d6809f05d101a60f48b3480ab2874514806900aa2532034c09b0125015600c8069144603cc05a8a1f01160654177857d0b06001427c8be70126009c11e8223056a06cc1b58054813707ec002409580f20122038c0710379024e5138009142d01a6513806d000901360f0835f04360724026405981ee0234513805903fa288202cc08d144e28940348059143d01a6046806901f6050a045c02f011500460048010808707a4021408f83ae2c3a046c0090009022e0148a1e800304ac16b82df0001021e04380ef01e62ad2043caaf01e22caa040c32505de00bc255407b80ea152a018c035006229b2035c9d9144601ac051407783b22ac2039c00900a62bea033c0050032006c13f40538012000a028c15905421ffa026c07d055d012e01d85f28093098400fc0ab0a6a1762009c311033d002e025842c8013013439a80090016019c5ac8027009a002c07b8013179e019c004804906be2dc45b089e9158e0724188810a8027002401d800b00ce009c00f80530025007e01d800b00ce00240268049003e29fc1af8b7113d22b1c0e4801b011d007e00f804c80270204009400980121cd402640098092002c028807300ce2e045b98b7f046200245bd40738016019c09180518152009c026800b01ee2f3c03380730016009c0284073809a01241af81c9011a0bfc51f8a0301ae290a028c0f7010d0136005804d022601445ac800b009a044c028804916e22db453f828f16dd0136026800b004601440338b5900160134011802700ce019408d8051809a002c0288023022601cc05c8a8680e7002c02680510046044c03b40518016019c028807b00e62a1c0838ad280f7002c033805100ef0124013808d01f225ac1778ae915ce01dc52940678d02038c09781d309a90146026802700160194024805100e62b4c5c0899516e62dfc077802d04621bb2028c04d004e002c03280da809b0134005804900ce2d64024800b00ce013402840678d02038c0f7812f050e100426a83e901520f42028c02701022d840548116809b002c07b8049004e013434080e303de04bc143840109aa0fa41d183d0809b009c026807d00a22b4c0758a3680a3009c0288a0901da2902028c06701d62b8a026c051009a02a451c40518176009c0268a09135a03bc03d404d8092009c0758ae902ae2b9a009c1031459002e009804d004e002c08e808b179e014403c81188117004c0058027009a04740458a2e8017002c009804d0092009c049808317be2f3c0fd80e717262a3c56f807904a5024e00581fb002601240498a3d172606045474093803e0132005c013009a009c005811d16aa263c0458a2f01062f7c53d8b67047a06cc1ec8b68811701d40f181148017004c0268049004e002c0418bdf01162de454180d716e9022e026802701062f7c02480950d0208f411181c9036602a4063803b0116079416e872f0685022e4fa808b1519002e00980dd001628d403a81e302122dda005c013009a009c0058681047a088c0e481b30152037405b89ab05ba28ea005c04d0152004c06e8a3d0026031c024802700ea053c4cf82ef0136078c03a80a304d60ce429f89f91526002c0d84073803600644a1401380e608f402680130376024a04cc027179d024e1118485016a009c5e7823d03661a040e48223016e253c4d3802d05ba28c2009c073047a06ec0398223009a121405a8027179e03cc34081c90446012405b81850026024c0168101019a05f449d401380d2004a049c193148a26bc13080ac811701bc0a74073809a01cc0458093004e) (ReplayFast.packedGroup 5 0x1c5858073161e00140648b12800b002c003801700e60014585401b8022005e0038aec8023001c0088b0880272714003c013000e00244ea4007807e005c00480250036003c004800700b6005c0128311076a09842f7401b8012001c02d80a11561005e005804a802700240234007807e0be4003800900262604558800b00aa01d40148b33004e092c1c2801701522752009c08300862bb2008c007001225cc016800b00e600240088b1304c22c2c0798b110462008c5ea4007800e004c02a8075007e002c59980f315da00840dd85e304be2ac2009c08d000f001c009805a800f001c0048b08803306ec11e8024802701940108aec800f020c03d4005801200140318aa112e6084403c802d0032001a005c08100da002c01f801300362bb45898b11138a08c4037874500470794053400b80da00fc005802300090076004805c8037075c03f8003011d00360418042801700ec005800d00122a840338030801b014c005c00b0006007401d800b0066003400d806f0072004c024401b80de00e417c8013010a003c02a805f06fa006c26b81490a262adc0208b4a801b0be44ed800d010a00ac02a400d84c200344ef402b87ae26e200ec033001602a4001400b80660074019803b001600aa024c01b009100ae4ea801b00560984037801309ce157c2e68b3880570be459d808500b22ac400d80690161002e019803b001600ac041807b130100ce01d806d0066016c576808915622754048802b002e022a048c98104be27540098b3904660c2c328408b80fa004c273810c811301b40238033801201b4033800900da2c2403e803b0066029a036c05300da0092024c027009100ee01d80250012299201dc03b00db01b4001408580b607e4007401380260206036807f80120092009c0ef00062a82005c01301aa0152003c0070015019e003806680f7001c3494065800e2f3a031c0070ff9017e00387b28087001c5fb4033820a01ca018c10700e5004e0198030801f2be4012800f169a010c02d80131675010e0038af9167602a44f08b4d0086026402a401380fa0bbc017801313c22be43998024801f07ec4c44007816a03dc031806509a62bc4073800f04be01e42f1824b000e017c18b81bb00322612032c0090111018e595800915fd017e585804b80122cca003c0f5000e0fac0048a48800f001c01dca6d00122972003c05f0076001c00780e7009629ac14181bb04be178a02fc003001e039c0048a6b060201e43164047966e1ccc576401d81522bb2000c355010e000402e824680030d540128001156e007455b8aaf012e018402a401d9372049402d81db04aa0c4419280850d01)) (q (ReplayFast.packedGroup 3 0xbc00a401380120062006c009004a1ccc00e400180060004054801d000a00240128013001a015403a8035004e08f402681b30376274c4bf8b2f05de015c27d81948027002c00489d900de1a0411e81c903762cac21e8261010e1762000c0030012009400780a9003a00140058009010e02a40008ab51656009c030806b04950046004897e800f01f42a98bb90b46013c0224003800600160038aed000e2c3c0058007000a2c4c00882f900e60324585400580160044003807316160014009806f04c20ed400b8037005a29744b980931541005e0058007000a004c0088b0b076a01cc0798070800b002c00b801b05f2) (ReplayFast.packedGroup 2 0xc000800b001a002402d8025002600143998681007a27640e480c30622001c007810b1569001e005812503da0142002c00b0012016c03e800501e6001c09280a104aa01dc00f400781e6002402d800f04c2001c3818274800b00240088aaf000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17441 : (runProg 6 (evenMask 217) (s17441,get4 s17441 0) p17441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h21 h34 h50 h67 h74 h77 h85 h89 h98 h115 h116 h118
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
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
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have u119 := (R u116 (R u115 (R u113 Z2602 113) 115) 116)
  have u123 := (R u116 (R u115 (R u113 Z2603 113) 115) 116)
  have u99 := (R u116 (R u115 (R u113 Z2604 113) 115) 116)
  have u83 := (R u116 (R u115 (R u113 Z2605 113) 115) 116)
  have good : Claims4 f s17441 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5731,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u32 Z1212 32),(R Z7059 u99 99),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u112 Z2428 112),Z3876⟩,⟨⟨(R u65 Z227 65),(R Z6126 u89 89),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1546 96),(R (R Z7351 u89 89) u123 123),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R Z3025 u51 51) u57 57),Z5001⟩,⟨⟨(R u74 Z491 74),(R (R Z6440 u58 58) u83 83),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1899,(R (R (R Z7518 u18 18) u89 89) u119 119),Z1899,Z1899⟩,Z3378,Z5185⟩,⟨⟨Z749,(R (R Z6809 u83 83) u99 99),Z749,Z749⟩,⟨Z2203,(R (R Z7795 u58 58) u99 99),Z2203,Z2203⟩,Z3645,Z5393⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5834,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u74 Z1347 74),(R Z7099 u83 83),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u112 Z2475 112),Z4762⟩,⟨⟨Z294,(R Z6250 u89 89),Z294,Z294⟩,⟨(R u96 Z1602 96),(R (R (R Z7402 u18 18) u77 77) u99 99),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R (R Z3153 u117 117) u121 121),Z5067⟩,⟨⟨Z529,(R (R Z6596 u99 99) u123 123),Z529,Z529⟩,⟨Z1977,(R (R (R Z7562 u18 18) u119 119) u123 123),Z1977,Z1977⟩,Z3437,Z5224⟩,⟨⟨Z921,Z6868,Z921,Z921⟩,(R u48 Z2255 48),Z3703,Z5522⟩⟩,⟨⟨⟨Z153,Z5956,Z153,Z153⟩,⟨(R u32 Z1418 32),(R (R Z7170 u58 58) u123 123),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u116 Z2674 116),Z4818⟩,⟨⟨Z326,(R Z6322 u77 77),Z326,Z326⟩,⟨(R u96 Z1651 96),(R (R Z7436 u77 77) u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z3236,Z5107⟩,⟨⟨(R Z588 u10 10),(R Z6720 u89 89),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u48 Z2038 48),(R (R Z7610 u83 83) u123 123),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3506,Z5275⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R Z6946 u18 18) u83 83),(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,Z2327,Z3761,Z5571⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z6046 u18 18),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u21 Z1484 21),(R Z7313 u18 18),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R (R Z2813 u51 51) u53 53),Z4892⟩,⟨⟨Z403,(R (R Z6366 u18 18) u99 99),Z403,Z403⟩,⟨(R u34 (R Z1734 u33 33) 34),(R Z7473 u77 77),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,Z3321,Z5146⟩,⟨⟨Z640,(R (R Z6779 u18 18) u77 77),Z640,Z640⟩,⟨Z2116,(R (R Z7709 u58 58) u89 89),Z2116,Z2116⟩,Z3561,Z5333⟩,⟨⟨Z1155,(R Z6970 u83 83),Z1155,Z1155⟩,(R u48 Z2363 48),Z3854,Z5680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5744,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u32 Z1221 32),(R (R Z7079 u58 58) u77 77),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2432 112),Z3880⟩,⟨⟨Z261,Z6140,Z261,Z261⟩,⟨Z1572,(R (R Z7368 u99 99) u123 123),Z1572,Z1572⟩,(R u116 Z3092 116),Z5007⟩,⟨⟨(R u74 Z500 74),(R (R Z6498 u89 89) u99 99),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z7531 u18 18) u99 99),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,Z3393,Z5192⟩,⟨⟨(R Z774 u77 77),(R Z6817 u83 83),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z2212,(R Z7814 u119 119),Z2212,Z2212⟩,Z3658,Z5399⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5848,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1362,(R (R Z7105 u83 83) u123 123),Z1362,Z1362⟩,(R u112 Z2482 112),Z4768⟩,⟨⟨Z298,(R Z6284 u58 58),Z298,Z298⟩,⟨(R u32 Z1628 32),(R (R (R Z7408 u18 18) u58 58) u77 77),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R (R Z3179 u54 54) u58 58),Z5071⟩,⟨⟨Z539,(R Z6618 u58 58),Z539,Z539⟩,⟨Z1993,(R (R Z7580 u83 83) u89 89),Z1993,Z1993⟩,Z3451,Z5242⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z6893,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,(R u112 Z2269 112),Z3710,Z5537⟩⟩,⟨⟨⟨Z159,(R Z5980 u83 83),Z159,Z159⟩,⟨(R u32 Z1426 32),(R (R Z7294 u77 77) u83 83),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u118 Z2776 118),Z4839⟩,⟨⟨(R Z352 u67 67),(R (R Z6338 u58 58) u77 77),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1656 96),(R (R (R Z7442 u77 77) u89 89) u123 123),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z3264,Z5113⟩,⟨⟨(R u74 Z606 74),Z6730,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u48 Z2048 48),(R (R (R Z7627 u58 58) u83 83) u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3514,Z5292⟩,⟨⟨Z1095,(R Z6952 u18 18),Z1095,Z1095⟩,Z2335,Z3820,Z5582⟩⟩,⟨⟨⟨Z194,(R Z6066 u99 99),Z194,Z194⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7319 u18 18),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z2985,Z4904⟩,⟨⟨(R u1 Z417 1),(R (R Z6394 u18 18) u123 123),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R Z7487 u58 58) u77 77),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,Z3327,Z5155⟩,⟨⟨Z679,(R Z6786 u77 77),Z679,Z679⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z7716 u89 89) u123 123),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3575,Z5353⟩,⟨⟨(R u21 Z1164 21),(R (R Z6989 u58 58) u89 89),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u112 Z2378 112),Z3860,Z5689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5751,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1255,(R Z7087 u18 18),Z1255,Z1255⟩,(R u48 Z2456 48),Z3884⟩,⟨⟨Z270,(R Z6158 u58 58),Z270,Z270⟩,⟨(R u32 Z1578 32),(R Z7381 u123 123),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z3109,Z5052⟩,⟨⟨(R u74 Z508 74),(R (R Z6522 u58 58) u89 89),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u34 Z1931 34),(R (R (R Z7537 u18 18) u99 99) u123 123),(R u34 Z1931 34),(R u34 Z1931 34)⟩,Z3399,Z5201⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6836 u58 58) u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z2236 u99 99) u123 123),(R (R Z7830 u58 58) u123 123),(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,Z3665,Z5406⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5859,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1375,(R (R Z7124 u89 89) u119 119),Z1375,Z1375⟩,(R u112 Z2487 112),Z4775⟩,⟨⟨Z309,(R (R Z6298 u77 77) u83 83),Z309,Z309⟩,⟨(R u32 Z1638 32),(R (R (R Z7414 u77 77) u83 83) u99 99),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R (R Z3184 u54 54) u58 58),Z5080⟩,⟨⟨Z545,(R (R Z6692 u58 58) u119 119),Z545,Z545⟩,⟨Z2007,(R (R Z7597 u83 83) u99 99),Z2007,Z2007⟩,Z3460,Z5263⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R Z6918 u18 18),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,Z2305,Z3716,Z5541⟩⟩,⟨⟨⟨Z163,(R Z6014 u119 119),Z163,Z163⟩,⟨(R u96 Z1452 96),(R (R Z7303 u77 77) u119 119),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u118 (R (R Z2783 u114 114) u117 117) 118),Z4860⟩,⟨⟨Z357,(R Z6346 u77 77),Z357,Z357⟩,⟨(R u34 Z1725 34),(R (R (R Z7457 u77 77) u99 99) u119 119),(R u34 Z1725 34),(R u34 Z1725 34)⟩,(R u48 (R u32 Z3284 32) 48),Z5131⟩,⟨⟨Z628,(R Z6739 u99 99),Z628,Z628⟩,⟨(R u112 Z2074 112),(R (R Z7631 u58 58) u83 83),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3522,Z5304⟩,⟨⟨(R u118 Z1137 118),(R Z6958 u18 18),(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R Z2345 u77 77),Z3826,Z5603⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6090 u58 58),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1521 32),(R Z7325 u83 83),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R (R Z2994 u114 114) u121 121),Z4926⟩,⟨⟨(R u1 Z424 1),(R (R Z6408 u83 83) u89 89),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1843 u52 52),(R (R Z7494 u18 18) u83 83),(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z3335,Z5166⟩,⟨⟨(R Z721 u77 77),(R (R Z6795 u18 18) u89 89),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u74 Z2166 74),(R (R Z7731 u58 58) u89 89),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3616,Z5362⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),(R Z7013 u58 58),(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,(R u48 Z2404 48),Z3866,Z5704⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z5785,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R (R Z1280 u17 17) u57 57),(R (R Z7093 u18 18) u123 123),(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,(R u48 Z2469 48),Z4744⟩,⟨⟨Z282,(R Z6234 u77 77),Z282,Z282⟩,⟨(R u32 Z1582 32),(R (R Z7395 u58 58) u123 123),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R Z3130 u53 53) u57 57),Z5058⟩,⟨⟨Z512,(R Z6570 u99 99),Z512,Z512⟩,⟨(R u118 Z1958 118),(R (R Z7544 u18 18) u123 123),(R u118 Z1958 118),(R u118 Z1958 118)⟩,Z3430,Z5206⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6855 u99 99),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u48 Z2247 48),Z3672,Z5417⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5871,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z7149 u58 58),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u116 (R u115 Z2663 115) 116),Z4789⟩,⟨⟨Z320,(R (R Z6314 u77 77) u99 99),Z320,Z320⟩,⟨(R u96 Z1645 96),(R (R (R Z7420 u58 58) u77 77) u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z3222,Z5087⟩,⟨⟨(R Z562 u67 67),(R Z6712 u123 123),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R Z2027 u119 119),(R (R (R Z7603 u83 83) u99 99) u123 123),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3500,Z5267⟩,⟨⟨(R u116 Z1030 116),(R (R Z6933 u77 77) u83 83),(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z2314,Z3756,Z5561⟩⟩,⟨⟨⟨Z185,Z6030,Z185,Z185⟩,⟨Z1476,(R (R Z7307 u18 18) u83 83),Z1476,Z1476⟩,Z2796,Z4866⟩,⟨⟨Z378,(R (R Z6352 u18 18) u83 83),Z378,Z378⟩,⟨(R u50 (R u34 Z1729 34) 50),(R Z7461 u77 77),(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,(R u112 (R u96 Z3310 96) 112),Z5139⟩,⟨⟨Z633,Z6747,Z633,Z633⟩,⟨(R (R Z2107 u33 33) u57 57),(R (R (R Z7702 u58 58) u89 89) u99 99),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,Z3555,Z5309⟩,⟨⟨(R Z1142 u85 85),(R Z6964 u83 83),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u48 Z2359 48),Z3830,Z5659⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),(R Z6110 u77 77),(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1532 32),(R (R Z7344 u89 89) u99 99),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z3006,Z4948⟩,⟨⟨(R u65 Z447 65),(R Z6420 u83 83),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1871,(R (R Z7500 u18 18) u83 83),Z1871,Z1871⟩,Z3351,Z5174⟩,⟨⟨Z740,(R (R Z6802 u18 18) u119 119),Z740,Z740⟩,⟨(R u74 Z2181 74),(R Z7781 u99 99),(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3620,Z5378⟩,⟨⟨Z1201,Z7021,Z1201,Z1201⟩,(R u48 Z2408 48),Z3872,Z5720⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5733,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1215 32),(R Z7065 u58 58),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2429 112),Z3877⟩,⟨⟨(R u65 Z233 65),(R Z6134 u99 99),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1547 96),(R Z7363 u99 99),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z3052,Z5003⟩,⟨⟨(R u74 Z492 74),(R (R Z6442 u83 83) u123 123),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1901,(R (R (R Z7519 u18 18) u58 58) u89 89),Z1901,Z1901⟩,Z3384,Z5186⟩,⟨⟨Z770,(R Z6810 u83 83),Z770,Z770⟩,⟨Z2204,(R Z7799 u119 119),Z2204,Z2204⟩,Z3647,Z5395⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5837,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u74 Z1353 74),(R Z7100 u83 83),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u112 Z2476 112),Z4763⟩,⟨⟨Z295,Z6262,Z295,Z295⟩,⟨(R u96 Z1605 96),(R (R Z7403 u18 18) u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R Z3156 u117 117) u121 121),Z5068⟩,⟨⟨Z531,(R Z6600 u99 99),Z531,Z531⟩,⟨Z1984,(R (R Z7563 u18 18) u119 119),Z1984,Z1984⟩,Z3445,Z5225⟩,⟨⟨(R Z930 u81 81),(R Z6882 u58 58),(R Z930 u81 81),(R Z930 u81 81)⟩,(R u48 Z2259 48),Z3704,Z5525⟩⟩,⟨⟨⟨Z154,Z5958,Z154,Z154⟩,⟨(R u32 Z1419 32),(R Z7171 u58 58),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u116 (R Z2680 u114 114) 116),Z4821⟩,⟨⟨(R Z347 u67 67),(R Z6324 u77 77),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1653 96),(R (R Z7437 u77 77) u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z3253,Z5108⟩,⟨⟨Z590,(R Z6722 u99 99),Z590,Z590⟩,⟨(R u48 Z2039 48),(R Z7611 u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3508,Z5280⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R Z6948 u18 18) u89 89),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,Z2329,Z3762,Z5575⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z6048 u18 18),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1485,(R (R Z7316 u18 18) u119 119),Z1485,Z1485⟩,(R Z2865 u52 52),Z4899⟩,⟨⟨Z404,(R Z6370 u18 18),Z404,Z404⟩,⟨Z1770,(R (R (R Z7483 u58 58) u77 77) u119 119),Z1770,Z1770⟩,Z3323,Z5147⟩,⟨⟨Z643,(R (R Z6780 u77 77) u83 83),Z643,Z643⟩,⟨Z2122,(R Z7711 u89 89),Z2122,Z2122⟩,Z3564,Z5334⟩,⟨⟨(R u21 Z1160 21),(R (R Z6983 u89 89) u99 99),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u48 Z2364 48),Z3855,Z5685⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5745,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u96 Z1229 96),(R (R Z7082 u18 18) u83 83),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2433 112),Z3881⟩,⟨⟨Z262,Z6142,Z262,Z262⟩,⟨(R u32 Z1575 32),(R Z7369 u99 99),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R Z3101 u123 123),Z5014⟩,⟨⟨(R u74 Z501 74),(R Z6506 u89 89),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z7532 u18 18) u99 99),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,Z3394,Z5194⟩,⟨⟨Z775,(R (R Z6830 u89 89) u99 99),Z775,Z775⟩,⟨Z2214,(R (R Z7815 u58 58) u123 123),Z2214,Z2214⟩,Z3660,Z5401⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5849,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1363,(R (R Z7119 u89 89) u99 99),Z1363,Z1363⟩,(R u112 Z2483 112),Z4769⟩,⟨⟨Z299,(R Z6286 u123 123),Z299,Z299⟩,⟨(R u32 Z1629 32),(R (R (R Z7409 u18 18) u77 77) u123 123),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R (R Z3180 u54 54) u58 58),Z5072⟩,⟨⟨Z541,(R Z6624 u123 123),Z541,Z541⟩,⟨Z1996,(R (R Z7581 u83 83) u89 89),Z1996,Z1996⟩,Z3452,Z5248⟩,⟨⟨Z941,Z6894,Z941,Z941⟩,(R u112 Z2287 112),Z3712,Z5538⟩⟩,⟨⟨⟨Z160,(R Z5986 u89 89),Z160,Z160⟩,⟨(R u32 Z1430 32),(R (R Z7296 u77 77) u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u118 Z2780 118),Z4847⟩,⟨⟨Z353,(R (R Z6340 u58 58) u77 77),Z353,Z353⟩,⟨(R u96 Z1657 96),(R (R Z7443 u77 77) u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u48 (R u32 Z3274 32) 48),Z5114⟩,⟨⟨Z616,(R Z6734 u18 18),Z616,Z616⟩,⟨(R u48 Z2050 48),(R (R (R Z7628 u83 83) u119 119) u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3515,Z5294⟩,⟨⟨(R u21 Z1103 21),(R (R Z6955 u18 18) u119 119),(R u21 Z1103 21),(R u21 Z1103 21)⟩,Z2338,Z3821,Z5583⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6074,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1515 u77 77) u89 89),(R (R Z7321 u83 83) u89 89),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,Z2988,Z4910⟩,⟨⟨(R u1 Z420 1),(R Z6398 u18 18),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1791 u33 33) u51 51),(R (R (R Z7490 u18 18) u83 83) u89 89),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,Z3328,Z5156⟩,⟨⟨Z680,(R (R Z6790 u58 58) u77 77),Z680,Z680⟩,⟨Z2136,(R Z7717 u89 89),Z2136,Z2136⟩,Z3613,Z5356⟩,⟨⟨Z1167,(R Z6991 u89 89),Z1167,Z1167⟩,(R u112 Z2385 112),Z3861,Z5691⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z5766,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R Z1275 u17 17),(R Z7088 u18 18),(R Z1275 u17 17),(R Z1275 u17 17)⟩,(R u48 Z2457 48),Z3885⟩,⟨⟨Z272,(R Z6160 u58 58),Z272,Z272⟩,⟨(R u32 Z1579 32),Z7382,(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z3115,Z5053⟩,⟨⟨(R u74 Z509 74),(R (R Z6526 u89 89) u123 123),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R Z1948 u54 54),(R (R Z7538 u18 18) u99 99),(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z3424,Z5202⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6838 u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z2238 u123 123),(R Z7831 u58 58),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3666,Z5407⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5862,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1376,(R (R Z7125 u58 58) u89 89),Z1376,Z1376⟩,(R u116 (R u115 Z2659 115) 116),Z4777⟩,⟨⟨Z310,(R (R Z6300 u77 77) u83 83),Z310,Z310⟩,⟨(R u32 Z1639 32),(R (R Z7415 u77 77) u83 83),(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R u118 Z3189 118),Z5081⟩,⟨⟨Z548,(R (R Z6696 u119 119) u123 123),Z548,Z548⟩,⟨Z2018,(R (R Z7598 u83 83) u99 99),Z2018,Z2018⟩,Z3462,Z5264⟩,⟨⟨Z989,(R Z6919 u83 83),Z989,Z989⟩,Z2311,Z3719,Z5543⟩⟩,⟨⟨⟨Z164,(R Z6018 u58 58),Z164,Z164⟩,⟨(R u96 Z1458 96),(R (R Z7304 u58 58) u77 77),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z4861⟩,⟨⟨Z359,(R Z6348 u77 77),Z359,Z359⟩,⟨(R u50 (R u34 Z1726 34) 50),(R (R (R Z7458 u58 58) u77 77) u99 99),(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,(R u112 (R u96 Z3300 96) 112),Z5134⟩,⟨⟨Z630,Z6741,Z630,Z630⟩,⟨(R u112 Z2076 112),(R (R Z7697 u89 89) u99 99),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3524,Z5305⟩,⟨⟨(R u118 Z1139 118),(R (R Z6960 u83 83) u89 89),(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R u48 Z2350 48),Z3827,Z5649⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z6094 u123 123),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1522 32),(R (R Z7329 u58 58) u83 83),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R (R Z2996 u114 114) u121 121),Z4927⟩,⟨⟨(R u1 Z426 1),(R (R Z6414 u83 83) u99 99),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u116 Z1863 116),(R (R (R Z7497 u18 18) u83 83) u119 119),(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z3337,Z5168⟩,⟨⟨Z724,(R (R Z6797 u18 18) u99 99),Z724,Z724⟩,⟨(R u74 Z2169 74),(R (R Z7773 u58 58) u99 99),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3617,Z5368⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z7015,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,(R u48 Z2405 48),Z3868,Z5706⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z5788,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1307,(R Z7094 u18 18),Z1307,Z1307⟩,(R u48 Z2471 48),Z4751⟩,⟨⟨Z283,(R Z6238 u18 18),Z283,Z283⟩,⟨(R u96 Z1599 96),(R Z7396 u58 58),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R (R Z3131 u53 53) u57 57),Z5062⟩,⟨⟨Z518,(R (R Z6586 u99 99) u119 119),Z518,Z518⟩,⟨Z1959,(R (R Z7548 u18 18) u119 119),Z1959,Z1959⟩,Z3433,Z5211⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6856,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u48 Z2248 48),Z3680,Z5459⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5872,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),(R Z7154 u119 119),(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,(R u116 (R u115 Z2664 115) 116),Z4791⟩,⟨⟨Z321,(R (R Z6316 u77 77) u99 99),Z321,Z321⟩,⟨(R u96 Z1646 96),(R (R (R Z7421 u77 77) u83 83) u123 123),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z3223,Z5091⟩,⟨⟨(R Z563 u67 67),Z6713,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R (R Z2028 u99 99) u119 119),(R (R Z7604 u83 83) u99 99),(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,Z3501,Z5269⟩,⟨⟨(R u116 Z1031 116),(R (R Z6935 u77 77) u89 89),(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z2315,Z3758,Z5564⟩⟩,⟨⟨⟨Z186,Z6038,Z186,Z186⟩,⟨(R u21 Z1477 21),(R (R Z7309 u18 18) u89 89),(R u21 Z1477 21),(R u21 Z1477 21)⟩,Z2797,Z4881⟩,⟨⟨Z379,(R (R Z6358 u18 18) u89 89),Z379,Z379⟩,⟨(R u34 Z1730 34),(R (R Z7465 u58 58) u77 77),(R u34 Z1730 34),(R u34 Z1730 34)⟩,Z3317,Z5143⟩,⟨⟨Z634,(R Z6765 u18 18),Z634,Z634⟩,⟨(R (R Z2108 u33 33) u57 57),(R (R (R Z7703 u89 89) u99 99) u123 123),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,Z3557,Z5312⟩,⟨⟨Z1148,(R (R Z6967 u83 83) u119 119),Z1148,Z1148⟩,(R u48 Z2360 48),Z3831,Z5661⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z6112 u77 77),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1533 32),(R Z7346 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z3009,Z4950⟩,⟨⟨(R u74 Z486 74),(R (R Z6434 u83 83) u119 119),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R (R Z7513 u18 18) u89 89) u99 99),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z3359,Z5177⟩,⟨⟨Z744,(R (R Z6804 u18 18) u123 123),Z744,Z744⟩,⟨(R Z2183 u98 98),(R (R (R Z7791 u58 58) u99 99) u119 119),(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3639,Z5380⟩,⟨⟨(R u32 Z1203 32),(R Z7035 u58 58),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2409 48),Z3873,Z5723⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5742,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u32 Z1218 32),(R (R Z7068 u18 18) u77 77),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2430 112),Z3878⟩,⟨⟨(R (R Z244 u77 77) u85 85),(R Z6136 u99 99),(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u96 Z1556 96),(R (R Z7366 u99 99) u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R Z3075 u58 58),Z5005⟩,⟨⟨(R u74 Z497 74),(R (R Z6444 u83 83) u123 123),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1906,(R (R (R Z7520 u18 18) u89 89) u123 123),Z1906,Z1906⟩,Z3385,Z5188⟩,⟨⟨(R Z771 u77 77),(R Z6811 u83 83),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z2205,(R Z7800 u58 58),Z2205,Z2205⟩,Z3649,Z5396⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5839,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1355 u89 89),(R (R Z7103 u83 83) u119 119),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u112 Z2479 112),Z4764⟩,⟨⟨Z296,Z6266,Z296,Z296⟩,⟨(R u96 Z1607 96),(R (R Z7404 u18 18) u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R Z3157 u117 117) u121 121),Z5069⟩,⟨⟨Z536,(R Z6614 u119 119),Z536,Z536⟩,⟨Z1989,(R (R Z7566 u18 18) u123 123),Z1989,Z1989⟩,Z3446,Z5227⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z6887 u18 18),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,(R u48 Z2260 48),Z3706,Z5531⟩⟩,⟨⟨⟨Z155,(R Z5970 u77 77),Z155,Z155⟩,⟨(R u32 Z1420 32),(R Z7172 u123 123),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u118 Z2774 118),Z4822⟩,⟨⟨(R Z348 u67 67),(R (R Z6334 u77 77) u119 119),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1654 96),(R (R (R Z7440 u77 77) u89 89) u119 119),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R Z3260 u123 123),Z5109⟩,⟨⟨(R Z591 u10 10),Z6723,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u48 Z2045 48),(R (R Z7615 u58 58) u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3510,Z5288⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R Z6950 u18 18) u99 99),(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,Z2332,Z3763,Z5577⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z6050 u83 83),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u21 Z1486 21),(R (R Z7317 u18 18) u58 58),(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R (R Z2866 u52 52) u54 54),Z4900⟩,⟨⟨Z405,(R (R Z6386 u18 18) u119 119),Z405,Z405⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z7485 u77 77) u119 119),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z3325,Z5151⟩,⟨⟨Z644,(R (R Z6782 u77 77) u89 89),Z644,Z644⟩,⟨(R (R Z2133 u97 97) u121 121),(R (R Z7714 u89 89) u119 119),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3566,Z5338⟩,⟨⟨(R u21 Z1161 21),(R Z6984 u89 89),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u112 Z2375 112),Z3856,Z5686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5746,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1241 96),(R (R Z7084 u18 18) u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2435 112),Z3882⟩,⟨⟨Z263,(R Z6154 u119 119),Z263,Z263⟩,⟨(R u32 Z1576 32),(R Z7379 u119 119),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z3105,Z5015⟩,⟨⟨(R u74 Z506 74),(R (R Z6518 u89 89) u119 119),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R (R Z7535 u18 18) u99 99) u119 119),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z3395,Z5198⟩,⟨⟨Z777,(R Z6831 u89 89),Z777,Z777⟩,⟨Z2219,(R Z7816 u58 58),Z2219,Z2219⟩,Z3661,Z5402⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5852,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1372,(R Z7120 u89 89),Z1372,Z1372⟩,(R u112 Z2484 112),Z4773⟩,⟨⟨Z300,(R Z6288 u123 123),Z300,Z300⟩,⟨(R u32 Z1630 32),(R (R Z7410 u18 18) u77 77),(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R Z3181 u58 58),Z5076⟩,⟨⟨Z542,Z6628,Z542,Z542⟩,⟨Z2001,(R (R (R Z7585 u58 58) u83 83) u89 89),Z2001,Z2001⟩,Z3455,Z5251⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R Z6898 u58 58),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,Z2292,Z3713,Z5539⟩⟩,⟨⟨⟨Z161,Z5998,Z161,Z161⟩,⟨(R u32 Z1431 32),(R (R Z7298 u77 77) u99 99),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u118 (R (R Z2781 u114 114) u117 117) 118),Z4848⟩,⟨⟨Z354,(R (R Z6342 u77 77) u123 123),Z354,Z354⟩,⟨(R u96 Z1658 96),(R (R Z7453 u77 77) u99 99),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u48 (R u32 Z3280 32) 48),Z5122⟩,⟨⟨Z621,(R Z6735 u83 83),Z621,Z621⟩,⟨(R u112 Z2058 112),(R (R Z7629 u83 83) u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3519,Z5296⟩,⟨⟨(R (R Z1121 u18 18) u54 54),(R (R Z6956 u18 18) u58 58),(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,(R Z2343 u77 77),Z3823,Z5586⟩⟩,⟨⟨⟨(R u1 Z199 1),Z6076,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1516 u77 77) u85 85),(R (R Z7323 u83 83) u99 99),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,Z2991,Z4916⟩,⟨⟨(R u1 Z421 1),(R Z6400 u18 18),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1818,(R (R (R Z7492 u18 18) u83 83) u99 99),Z1818,Z1818⟩,Z3331,Z5160⟩,⟨⟨(R Z694 u10 10),(R Z6792 u77 77),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u34 Z2141 34),(R (R (R Z7727 u58 58) u89 89) u119 119),(R u34 Z2141 34),(R u34 Z2141 34)⟩,Z3614,Z5359⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R Z7006 u58 58) u99 99),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,(R u112 Z2389 112),Z3862,Z5692⟩⟩⟩,⟨⟨⟨⟨Z35,Z5772,Z35,Z35⟩,⟨(R (R Z1278 u17 17) u57 57),(R (R Z7091 u18 18) u119 119),(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,(R u48 Z2460 48),Z3886⟩,⟨⟨Z276,(R Z6164 u123 123),Z276,Z276⟩,⟨(R u32 Z1580 32),(R (R Z7393 u119 119) u123 123),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z3121,Z5056⟩,⟨⟨(R u74 Z510 74),(R Z6530 u89 89),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u118 Z1953 118),(R Z7539 u18 18),(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z3427,Z5203⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6853 u58 58) u99 99),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z2240 u99 99) u123 123),(R (R (R Z7849 u58 58) u119 119) u123 123),(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,Z3668,Z5413⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5865,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1380,(R Z7138 u99 99),Z1380,Z1380⟩,(R u116 (R u115 Z2661 115) 116),Z4779⟩,⟨⟨Z314,(R (R Z6306 u77 77) u89 89),Z314,Z314⟩,⟨(R u32 Z1640 32),(R (R Z7416 u77 77) u83 83),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u118 Z3193 118),Z5083⟩,⟨⟨(R Z559 u67 67),(R Z6700 u119 119),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R (R Z2024 u99 99) u119 119),(R (R (R Z7601 u83 83) u99 99) u119 119),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,Z3465,Z5265⟩,⟨⟨(R Z1014 u52 52),Z6931,(R Z1014 u52 52),(R Z1014 u52 52)⟩,Z2312,Z3733,Z5547⟩⟩,⟨⟨⟨Z165,(R Z6022 u123 123),Z165,Z165⟩,⟨Z1466,(R (R Z7305 u77 77) u123 123),Z1466,Z1466⟩,(R u118 (R Z2786 u114 114) 118),Z4863⟩,⟨⟨Z360,(R (R Z6349 u18 18) u83 83),Z360,Z360⟩,⟨(R u34 Z1727 34),(R (R (R Z7459 u77 77) u99 99) u123 123),(R u34 Z1727 34),(R u34 Z1727 34)⟩,(R u112 (R u96 Z3306 96) 112),Z5136⟩,⟨⟨Z631,(R Z6745 u58 58),Z631,Z631⟩,⟨Z2083,(R (R Z7698 u89 89) u99 99),Z2083,Z2083⟩,Z3525,Z5306⟩,⟨⟨(R u118 Z1140 118),(R (R Z6962 u83 83) u99 99),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R u48 Z2351 48),Z3828,Z5655⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z6098,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1523 32),(R (R Z7330 u83 83) u123 123),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R (R Z2997 u114 114) u121 121),Z4932⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z6416 u83 83) u99 99),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u116 Z1864 116),(R (R (R Z7498 u18 18) u58 58) u83 83),(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z3339,Z5172⟩,⟨⟨Z735,(R Z6798 u18 18),Z735,Z735⟩,⟨(R u74 Z2172 74),(R (R Z7778 u99 99) u119 119),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3618,Z5374⟩,⟨⟨(R (R Z1199 u83 83) u119 119),(R Z7018 u119 119),(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,(R u48 Z2406 48),Z3869,Z5707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5819,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1330 u10 10) u58 58),(R (R Z7096 u83 83) u89 89),(R (R Z1330 u10 10) u58 58),(R (R Z1330 u10 10) u58 58)⟩,(R u112 Z2472 112),Z4757⟩,⟨⟨Z289,(R Z6242 u83 83),Z289,Z289⟩,⟨(R u96 Z1600 96),(R (R (R Z7398 u18 18) u77 77) u83 83),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z3147,Z5064⟩,⟨⟨Z519,(R (R Z6588 u99 99) u119 119),Z519,Z519⟩,⟨(R u118 Z1960 118),(R (R Z7550 u18 18) u123 123),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3434,Z5213⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6862,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u48 Z2253 48),Z3699,Z5505⟩⟩,⟨⟨⟨Z141,(R Z5942 u58 58),Z141,Z141⟩,⟨(R (R Z1409 u89 89) u123 123),(R Z7155 u58 58),(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,(R u116 Z2671 116),Z4795⟩,⟨⟨Z322,(R Z6318 u77 77),Z322,Z322⟩,⟨(R u96 Z1647 96),(R (R Z7422 u77 77) u83 83),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z3234,Z5097⟩,⟨⟨(R Z564 u67 67),(R Z6717 u18 18),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z2030,(R Z7605 u83 83),Z2030,Z2030⟩,Z3503,Z5271⟩,⟨⟨(R Z1036 u83 83),(R (R Z6942 u77 77) u119 119),(R Z1036 u83 83),(R Z1036 u83 83)⟩,Z2319,Z3759,Z5565⟩⟩,⟨⟨⟨Z187,Z6040,Z187,Z187⟩,⟨(R u21 Z1480 21),(R (R Z7311 u18 18) u99 99),(R u21 Z1480 21),(R u21 Z1480 21)⟩,Z2807,Z4885⟩,⟨⟨Z380,(R (R Z6359 u18 18) u89 89),Z380,Z380⟩,⟨(R u50 (R u34 Z1731 34) 50),(R (R Z7466 u77 77) u123 123),(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,Z3319,Z5144⟩,⟨⟨Z637,(R Z6766 u83 83),Z637,Z637⟩,⟨(R (R Z2109 u33 33) u57 57),(R (R Z7704 u89 89) u99 99),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,Z3559,Z5328⟩,⟨⟨(R u21 Z1149 21),(R (R Z6968 u58 58) u83 83),(R u21 Z1149 21),(R u21 Z1149 21)⟩,(R u48 Z2361 48),Z3832,Z5666⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),(R Z6114 u18 18),(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u32 Z1534 32),(R (R Z7349 u89 89) u119 119),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z3018,Z4971⟩,⟨⟨(R u74 Z488 74),(R (R Z6436 u83 83) u119 119),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z7514 u18 18) u89 89),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z3372,Z5183⟩,⟨⟨Z747,(R Z6805 u18 18),Z747,Z747⟩,⟨Z2189,(R (R (R Z7792 u99 99) u119 119) u123 123),Z2189,Z2189⟩,Z3642,Z5390⟩,⟨⟨(R u32 Z1206 32),(R Z7054 u18 18),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u48 Z2410 48),Z3874,Z5727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5743,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u32 Z1219 32),(R (R Z7069 u77 77) u83 83),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2431 112),Z3879⟩,⟨⟨Z247,Z6138,Z247,Z247⟩,⟨(R u96 Z1559 96),(R (R Z7367 u58 58) u99 99),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R (R Z3078 u52 52) u58 58),Z5006⟩,⟨⟨(R u74 Z498 74),(R Z6448 u83 83),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z7521 u18 18) u89 89),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z3388,Z5189⟩,⟨⟨(R Z773 u77 77),(R (R Z6815 u58 58) u83 83),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z2209,(R (R Z7812 u58 58) u119 119),Z2209,Z2209⟩,Z3651,Z5397⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5841,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1360,(R (R Z7104 u58 58) u83 83),Z1360,Z1360⟩,(R u112 Z2480 112),Z4766⟩,⟨⟨Z297,(R Z6282 u58 58),Z297,Z297⟩,⟨(R u96 Z1608 96),(R (R (R Z7407 u18 18) u77 77) u119 119),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z3158,Z5070⟩,⟨⟨Z538,(R Z6616 u119 119),Z538,Z538⟩,⟨Z1990,(R (R (R Z7579 u83 83) u89 89) u99 99),Z1990,Z1990⟩,Z3447,Z5236⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z6890 u89 89),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,(R u48 Z2261 48),Z3707,Z5534⟩⟩,⟨⟨⟨Z158,(R Z5978 u83 83),Z158,Z158⟩,⟨(R u32 Z1425 32),(R (R Z7293 u18 18) u77 77),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u118 Z2775 118),Z4824⟩,⟨⟨(R Z351 u67 67),(R (R Z6336 u77 77) u119 119),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1655 96),(R (R (R Z7441 u58 58) u77 77) u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R Z3262 u119 119) u123 123),Z5111⟩,⟨⟨(R u74 Z593 74),Z6724,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u48 Z2047 48),(R (R Z7616 u83 83) u123 123),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3512,Z5291⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R Z6951 u18 18),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,Z2333,Z3764,Z5580⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z6058 u89 89),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R Z7318 u18 18) u123 123),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,Z2984,Z4903⟩,⟨⟨Z406,(R (R Z6390 u18 18) u58 58),Z406,Z406⟩,⟨(R (R Z1788 u33 33) u51 51),(R (R (R Z7486 u58 58) u77 77) u123 123),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,Z3326,Z5153⟩,⟨⟨Z671,(R Z6785 u77 77),Z671,Z671⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R Z7715 u58 58) u89 89),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3572,Z5339⟩,⟨⟨(R u21 Z1163 21),(R Z6985 u89 89),(R u21 Z1163 21),(R u21 Z1163 21)⟩,(R u112 Z2376 112),Z3859,Z5687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5749,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1247 96),(R (R Z7086 u18 18) u99 99),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2437 112),Z3883⟩,⟨⟨Z267,(R Z6156 u119 119),Z267,Z267⟩,⟨(R u32 Z1577 32),(R Z7380 u58 58),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z3108,Z5019⟩,⟨⟨(R u74 Z507 74),(R (R Z6520 u89 89) u119 119),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1924,(R (R (R Z7536 u18 18) u58 58) u99 99),Z1924,Z1924⟩,Z3397,Z5200⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6832 u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2228,(R (R Z7827 u58 58) u119 119),Z2228,Z2228⟩,Z3663,Z5404⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5858,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1374,(R Z7121 u89 89),Z1374,Z1374⟩,(R u112 Z2485 112),Z4774⟩,⟨⟨Z308,(R (R Z6294 u18 18) u77 77),Z308,Z308⟩,⟨(R u32 Z1636 32),(R (R (R Z7412 u77 77) u83 83) u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R Z3182 u54 54),Z5077⟩,⟨⟨Z544,(R (R Z6690 u58 58) u119 119),Z544,Z544⟩,⟨Z2002,(R (R (R Z7586 u83 83) u89 89) u123 123),Z2002,Z2002⟩,Z3456,Z5259⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R Z6899 u123 123),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,Z2295,Z3715,Z5540⟩⟩,⟨⟨⟨Z162,Z6002,Z162,Z162⟩,⟨(R u32 Z1432 32),(R Z7300 u77 77),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u118 (R (R Z2782 u114 114) u117 117) 118),Z4854⟩,⟨⟨Z356,(R (R Z6344 u77 77) u123 123),Z356,Z356⟩,⟨(R u50 (R u34 Z1724 34) 50),(R (R Z7454 u77 77) u99 99),(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,(R u48 (R u32 Z3283 32) 48),Z5128⟩,⟨⟨Z622,(R Z6737 u89 89),Z622,Z622⟩,⟨(R u112 Z2071 112),(R (R (R Z7630 u58 58) u83 83) u123 123),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3521,Z5303⟩,⟨⟨(R u118 Z1134 118),(R (R Z6957 u18 18) u123 123),(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R Z2344 u77 77),Z3825,Z5597⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R Z6086 u119 119),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1520 32),(R Z7324 u83 83),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R (R Z2993 u114 114) u121 121),Z4917⟩,⟨⟨(R u1 Z423 1),(R (R Z6406 u83 83) u89 89),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u34 Z1822 34),(R (R Z7493 u18 18) u83 83),(R u34 Z1822 34),(R u34 Z1822 34)⟩,Z3333,Z5165⟩,⟨⟨(R Z697 u10 10),(R (R Z6793 u18 18) u83 83),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z2159 u10 10) u58 58),(R (R (R Z7730 u58 58) u89 89) u123 123),(R (R Z2159 u10 10) u58 58),(R (R Z2159 u10 10) u58 58)⟩,Z3615,Z5361⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z7009,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,Z2401,Z3863,Z5703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5784,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1279 u17 17) u57 57),(R (R Z7092 u18 18) u58 58),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,(R u48 Z2465 48),Z4739⟩,⟨⟨Z281,Z6168,Z281,Z281⟩,⟨(R u32 Z1581 32),(R Z7394 u119 119),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R (R Z3127 u53 53) u57 57),Z5057⟩,⟨⟨(R u74 Z511 74),(R Z6532 u89 89),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1954,(R (R Z7542 u18 18) u119 119),Z1954,Z1954⟩,Z3428,Z5204⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6854 u99 99) u123 123),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u48 Z2243 48),Z3670,Z5414⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5870,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1385,(R (R Z7142 u58 58) u99 99),Z1385,Z1385⟩,(R u116 (R u115 Z2662 115) 116),Z4787⟩,⟨⟨Z315,(R (R Z6308 u77 77) u89 89),Z315,Z315⟩,⟨(R u32 Z1642 32),(R (R (R Z7419 u77 77) u83 83) u119 119),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z3207,Z5086⟩,⟨⟨(R Z560 u67 67),(R Z6706 u58 58),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R Z2025 u99 99),(R (R (R Z7602 u58 58) u83 83) u99 99),(R Z2025 u99 99),(R Z2025 u99 99)⟩,Z3467,Z5266⟩,⟨⟨(R (R Z1015 u18 18) u52 52),(R (R Z6932 u18 18) u77 77),(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,Z2313,Z3741,Z5549⟩⟩,⟨⟨⟨Z184,Z6026,Z184,Z184⟩,⟨(R u21 Z1474 21),(R Z7306 u77 77),(R u21 Z1474 21),(R u21 Z1474 21)⟩,Z2795,Z4864⟩,⟨⟨Z377,(R (R Z6350 u18 18) u83 83),Z377,Z377⟩,⟨(R u50 (R u34 Z1728 34) 50),(R (R Z7460 u77 77) u99 99),(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,(R u112 (R u96 Z3309 96) 112),Z5137⟩,⟨⟨Z632,(R Z6746 u123 123),Z632,Z632⟩,⟨Z2084,(R (R (R Z7701 u89 89) u99 99) u119 119),Z2084,Z2084⟩,Z3531,Z5308⟩,⟨⟨(R u118 Z1141 118),(R Z6963 u83 83),(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R u48 Z2352 48),Z3829,Z5658⟩⟩,⟨⟨⟨(R u1 Z207 1),Z6106,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1531 32),(R Z7331 u83 83),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R Z2998 u114 114),Z4940⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z6418 u83 83),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R Z1866 u98 98) u99 99),(R (R (R Z7499 u18 18) u83 83) u123 123),(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩,Z3341,Z5173⟩,⟨⟨Z737,(R Z6799 u18 18),Z737,Z737⟩,⟨(R u74 Z2178 74),(R (R Z7779 u58 58) u99 99),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3619,Z5376⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),(R Z7020 u123 123),(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,(R u48 Z2407 48),Z3871,Z5712⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5833,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R (R Z1333 u10 10) u18 18) u58 58),(R (R Z7098 u83 83) u99 99),(R (R (R Z1333 u10 10) u18 18) u58 58),(R (R (R Z1333 u10 10) u18 18) u58 58)⟩,(R u112 Z2474 112),Z4761⟩,⟨⟨Z293,(R Z6244 u83 83),Z293,Z293⟩,⟨(R u96 Z1601 96),(R (R (R Z7400 u18 18) u77 77) u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R (R Z3152 u117 117) u121 121),Z5066⟩,⟨⟨Z522,(R (R Z6594 u99 99) u123 123),Z522,Z522⟩,⟨(R Z1972 u98 98),(R Z7551 u18 18),(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z3436,Z5217⟩,⟨⟨Z920,(R Z6866 u58 58),Z920,Z920⟩,(R u48 Z2254 48),Z3701,Z5521⟩⟩,⟨⟨⟨Z152,Z5954,Z152,Z152⟩,⟨(R u32 Z1414 32),(R (R Z7167 u58 58) u119 119),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u116 Z2672 116),Z4816⟩,⟨⟨Z323,(R Z6320 u77 77),Z323,Z323⟩,⟨(R u96 Z1650 96),(R (R (R Z7435 u77 77) u89 89) u99 99),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z3235,Z5100⟩,⟨⟨Z565,(R Z6718 u83 83),Z565,Z565⟩,⟨(R u48 Z2035 48),(R (R Z7609 u58 58) u83 83),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3505,Z5273⟩,⟨⟨(R u21 Z1056 21),(R (R Z6943 u58 58) u77 77),(R u21 Z1056 21),(R u21 Z1056 21)⟩,Z2326,Z3760,Z5570⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z6042 u77 77),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u21 Z1483 21),(R Z7312 u18 18),(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R (R Z2810 u51 51) u53 53),Z4887⟩,⟨⟨Z386,(R (R Z6360 u18 18) u89 89),Z386,Z386⟩,⟨(R u50 (R u34 Z1732 34) 50),(R (R Z7471 u58 58) u77 77),(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,Z3320,Z5145⟩,⟨⟨Z638,(R Z6770 u99 99),Z638,Z638⟩,⟨Z2110,(R (R Z7708 u89 89) u119 119),Z2110,Z2110⟩,Z3560,Z5330⟩,⟨⟨(R u21 Z1152 21),(R (R Z6969 u83 83) u123 123),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u48 Z2362 48),Z3852,Z5671⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6118 u83 83),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1535 32),(R (R Z7350 u58 58) u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R Z3023 u51 51) u57 57),Z4992⟩,⟨⟨(R u74 Z489 74),(R (R Z6438 u58 58) u83 83),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z7515 u18 18) u89 89),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z3375,Z5184⟩,⟨⟨Z748,(R (R Z6807 u83 83) u89 89),Z748,Z748⟩,⟨Z2197,(R (R (R Z7794 u58 58) u99 99) u123 123),Z2197,Z2197⟩,Z3644,Z5391⟩,⟨⟨(R u32 Z1210 32),(R Z7055 u83 83),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2411 48),Z3875,Z5730⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17441 ok17441)
