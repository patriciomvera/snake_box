import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s15630 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1044912087283597324) (lf 90117) (lf 90117)) (lf 12819226791) (lf 106390194915959185433296928) (lf 8043681219631762702360)) (node (node (lf 42333143965709) (lf 127551536955412) (lf 42333143965709) (lf 42333143965709)) (lf 12685058205) (lf 140754468700348) (lf 9298140884738121613342)) (node (node (lf 7896026205551489900678) (lf 91267653353510) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 128107132035269) (lf 3309861) (lf 10804936724)) (node (lf 1319065) (lf 14832804037) (lf 3473789) (lf 738665108095533064))) (node (node (node (lf 4630814725) (lf 891790796242960398) (lf 4630814725) (lf 4630814725)) (lf 3691421747) (lf 1621361843598065704) (lf 8043537106642709839900)) (node (node (lf 25839664226315) (lf 82471291535382) (lf 25839664226315) (lf 25839664226315)) (lf 516145) (lf 3195139) (lf 9298140900131284402234)) (node (node (lf 50031738724379) (lf 7919452210) (lf 50031738724379) (lf 50031738724379)) (lf 42336231399437) (lf 3178821) (lf 88521021210650)) (node (lf 161631296618535) (lf 5973286937) (lf 7895918111459421437968) (lf 1044909887320375304))) (node (node (node (lf 13355901063) (lf 1044913186795225102) (lf 13355901063) (lf 13355901063)) (lf 855785096552431766) (lf 1648386740299874350) (lf 8855419025868775440412)) (node (node (lf 82209907429036952849055752) (lf 1044919784133427226) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1459208065542299652) (lf 3178765) (lf 88519813447688)) (node (node (lf 15944730714125) (lf 107760327409732) (lf 15944730714125) (lf 15944730714125)) (lf 114912858267791) (lf 3359055) (lf 91270270631974)) (node (lf 97318121824421) (lf 8389369947) (lf 5829873772398985314328) (lf 639588120282644492))) (node (node (node (lf 110512261177481) (lf 91267384262676) (lf 110512261177481) (lf 110512261177481)) (lf 12416524441) (lf 16644735156) (lf 7527109338470707314718)) (node (node (lf 46732801187861) (lf 1044926379994791974) (lf 46732801187861) (lf 46732801187861)) (lf 963883583378350214) (lf 3424537) (lf 891801246301208588)) (node (node (lf 34636696838159) (lf 127551537070184) (lf 34636696838159) (lf 34636696838159)) (lf 16174948557) (lf 3342701) (lf 10805526602)) (node (lf 1532079) (lf 6376087583) (lf 7895963151853741735960) (lf 7305658327697637818380)))) (node (node (node (node (lf 1204359) (lf 76974002192396) (lf 1204359) (lf 1204359)) (lf 855780697969049742) (lf 1826977) (lf 6715326497336932417564)) (node (node (lf 86321394720901) (lf 693636809342795798) (lf 86321394720901) (lf 86321394720901)) (lf 16980091037) (lf 17181958366) (lf 8043618178033072422952)) (node (node (lf 84628054252200188107210772) (lf 107759387836466) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 7969930299079227113608) (lf 3227943) (lf 10805493780)) (node (lf 1315075283132653572) (lf 48934106488855) (lf 3383707) (lf 675614714251886600))) (node (node (node (lf 11074117765) (lf 78072707956750) (lf 11074117765) (lf 11074117765)) (lf 33538661834773) (lf 136904835670185) (lf 7379508363183486566428)) (node (node (lf 9961593097067841052682) (lf 747682203894595610) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 1564857) (lf 3293443) (lf 10805583892)) (node (node (lf 10404369013426366930954) (lf 127551268519986) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 121509793800333) (lf 3342661) (lf 747687708901818404)) (node (lf 96218610196615) (lf 16711885015) (lf 7379481334988652527632) (lf 74774978379784))) (node (node (node (lf 22541666164741) (lf 78073513754638) (lf 22541666164741) (lf 22541666164741)) (lf 855785096552431766) (lf 140753663492272) (lf 6715371534432717832222)) (node (node (lf 6493974569610265067656) (lf 747687706016137252) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 112713432342661) (lf 3244303) (lf 88519813808136)) (node (node (lf 103914386186381) (lf 107760327688260) (lf 103914386186381) (lf 103914386186381)) (lf 114363102445710) (lf 3318163) (lf 10805411890)) (node (lf 128104984289447) (lf 8389369885) (lf 7895909108658213191704) (lf 882782497342128140))) (node (node (node (lf 7379454317793297612932) (lf 4966465556) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12819325083) (lf 2039929) (lf 8043618172535514284062)) (node (node (lf 30238650343447) (lf 91267652796454) (lf 30238650343447) (lf 30238650343447)) (lf 1646665) (lf 3277083) (lf 738678859104550926)) (node (lf 105014032031887) (lf 8855378520966094717072) (lf 3457393) (lf 10805526646)) (node (lf 11879686309) (lf 17114587355) (lf 7379517368183718068248) (lf 76970780409868)))) (node (node (node (node (lf 1409359877) (lf 78073513017358) (lf 1409359877) (lf 1409359877)) (lf 11879702697) (lf 1777873) (lf 7895918118056491204636)) (node (node (lf 112711552835717) (lf 882787994900512790) (lf 112711552835717) (lf 112711552835717)) (lf 12819325111) (lf 1056893) (lf 8855355989767643299894)) (node (node (lf 972865490711134344) (lf 108856617779250) (lf 972865490711134344) (lf 972865490711134344)) (lf 50033081294923) (lf 3309875) (lf 88520752775190)) (node (lf 95119098552453) (lf 14564384919) (lf 6862891436130552741904) (lf 7231862342004387381256))) (node (node (node (lf 9597689991) (lf 882783599672721422) (lf 9597689991) (lf 9597689991)) (lf 103366442524836) (lf 136355079848104) (lf 7527109337371195686940)) (node (node (lf 927828394321764486) (lf 882790193923768346) (lf 927828394321764486) (lf 927828394321764486)) (lf 1548449) (lf 3449251) (lf 88519813005320)) (node (node (lf 120409073885339) (lf 8188166194) (lf 120409073885339) (lf 120409073885339)) (lf 120960037978252) (lf 3260743) (lf 90170758610980)) (node (lf 100066833784966) (lf 16711885001) (lf 8043618164838932889616) (lf 74774978576392))) (node (node (node (lf 9740205152083120300036) (lf 82471559544852) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 8120639513) (lf 974899) (lf 8043537107742221467678)) (node (node (lf 10403111059) (lf 90167201644580) (lf 10403111059) (lf 10403111059)) (lf 116561655931012) (lf 3178773) (lf 725162012774154252)) (node (node (lf 990895282853224588) (lf 1044943972583931974) (lf 990895282853224588) (lf 990895282853224588)) (lf 5436448785) (lf 3514795) (lf 891820489163980868)) (node (lf 101716168319113) (lf 14832853149) (lf 7379409281792660979736) (lf 675616917167456268))) (node (node (node (lf 1812045835) (lf 7919255572) (lf 1812045835) (lf 1812045835)) (lf 4094074909) (lf 1153058409375531192) (lf 9371783745845017919518)) (node (node (lf 1252030385236410391) (lf 891803992932794406) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 57729259970569) (lf 3473693) (lf 891801246435426318)) (node (lf 8191210140627843072142) (lf 14631485652) (lf 3424633) (lf 7231754255613330292744)) (node (lf 12684992653) (lf 14967038111) (lf 8043600154838469885976) (lf 76973733199884)))) (node (node (node (node (lf 2483134469) (lf 738668412401909774) (lf 2483134469) (lf 2483134469)) (lf 11879686289) (lf 1908841) (lf 9297870667660967264284)) (node (node (lf 918828892453732493) (lf 82470754467862) (lf 918828892453732493) (lf 918828892453732493)) (lf 12819292319) (lf 2105597) (lf 8043699252721969889338)) (node (node (lf 32437673631771) (lf 108859839004722) (lf 32437673631771) (lf 32437673631771)) (lf 1486237360156401674) (lf 3440961) (lf 88520753332246)) (node (lf 94569275629700) (lf 999917878962077846) (lf 6715326490739862650896) (lf 747672313121783816))) (node (node (node (lf 10134610055) (lf 1044913185855455246) (lf 10134610055) (lf 10134610055)) (lf 65424633258023) (lf 1639378441600868396) (lf 9297996768450533867548)) (node (node (lf 1187857) (lf 84669777723418) (lf 1187857) (lf 1187857)) (lf 9445588753034933305504) (lf 3178761) (lf 747686057956655112)) (node (node (lf 981886983952629915) (lf 8560181070686570725444) (lf 981886983952629915) (lf 981886983952629915)) (lf 43435743043599) (lf 3195211) (lf 882796797234806822)) (node (lf 57727112241189) (lf 67626072629275) (lf 9150485859658302554128) (lf 74774978936840))) (node (node (node (lf 110510650499205) (lf 882795691481792532) (lf 110510650499205) (lf 110510650499205)) (lf 16711622839) (lf 16711852213) (lf 7600878300367170224158)) (node (node (lf 29139004497941) (lf 1044925281691566116) (lf 29139004497941) (lf 29139004497941)) (lf 179226167279687) (lf 3277079) (lf 747686058225090572)) (node (node (lf 52228882915351) (lf 7919747146) (lf 52228882915351) (lf 52228882915351)) (lf 14027448521) (lf 3309929) (lf 108862456578118)) (node (lf 8560118009301034123400) (lf 16980353229) (lf 8855148807692109463576) (lf 738667308058443788))) (node (node (node (lf 5033385995) (lf 107760327360532) (lf 5033385995) (lf 5033385995)) (lf 12685107373) (lf 8523833435) (lf 8043735266125826129950)) (node (node (lf 6715326495144419672198) (lf 91266847686694) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 110514274869385) (lf 3440927) (lf 90170758299668)) (node (lf 270361) (lf 1744981) (lf 3187075) (lf 7231763262812585050120)) (node (lf 1433647) (lf 761945) (lf 8043618169236979400728) (lf 882782500697964556))))) (node (node (node (node (node (lf 17314168836) (lf 76973733675020) (lf 17314168836) (lf 17314168836)) (lf 11745419407) (lf 1827037) (lf 7896134288639582126104)) (node (node (lf 80999653353768227677749252) (lf 7919747092) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 16980091061) (lf 69827243729007) (lf 9371927861033094037534)) (node (node (lf 7896026205551422750854) (lf 891820483057057842) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 119310502109321) (lf 3326245) (lf 107762944606228)) (node (lf 1319057) (lf 1810645) (lf 3506557) (lf 74770146295816))) (node (node (node (lf 9463472261) (lf 78070292037646) (lf 9463472261) (lf 9463472261)) (lf 1378133375436881971) (lf 136905372803273) (lf 6862963500321660567580)) (node (node (lf 25840603766799) (lf 82470754942998) (lf 25840603766799) (lf 25840603766799)) (lf 499769) (lf 3227907) (lf 9371927876426256826426)) (node (node (lf 50031738740763) (lf 8187887666) (lf 50031738740763) (lf 50031738740763)) (lf 59928551710733) (lf 3195205) (lf 882794047985975322)) (node (lf 161631833489447) (lf 8120901657) (lf 8043492064049366286352) (lf 74774038855688))) (node (node (node (lf 13356032135) (lf 1044913187063660558) (lf 13356032135) (lf 13356032135)) (lf 104465954168998) (lf 62129856946281) (lf 9150566931048665137180)) (node (node (lf 79724190736521) (lf 84670315085850) (lf 79724190736521) (lf 79724190736521)) (lf 1459212463588810756) (lf 3244301) (lf 1044923633363648520)) (node (node (lf 85837127537679366701088780) (lf 1044942873609175108) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 122609439662223) (lf 3391829) (lf 107762944606258)) (node (lf 101716168335525) (lf 6241869853) (lf 6715317487938654404632) (lf 639588121087950860))) (node (node (node (lf 6198790635083801870468) (lf 91267652698132) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16711622809) (lf 16913170612) (lf 7600896314765679738910)) (node (node (lf 10182836931263069331460) (lf 91266713272358) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 113263121064070) (lf 3490073) (lf 1044923633632083980)) (node (node (lf 86441664369572614550798358) (lf 7919747180) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 14027432081) (lf 3244399) (lf 127554154348648)) (node (lf 12483674284) (lf 8523603999) (lf 7379472332187444281368) (lf 747674511205515276)))) (node (node (node (node (lf 9798992004) (lf 78068681179150) (lf 9798992004) (lf 9798992004)) (lf 3288670225) (lf 1810649) (lf 6862900449926877265948)) (node (node (lf 95117487743109) (lf 738672810448420886) (lf 95117487743109) (lf 95117487743109)) (lf 4228341791) (lf 140754602934462) (lf 7822320299542938452008)) (node (node (lf 84628054252200188107194376) (lf 107759522054194) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 8560226109437932765320) (lf 3309863) (lf 10805526548)) (node (lf 1315079681179164676) (lf 52232641372183) (lf 7379382255796850196496) (lf 675614719083724808))) (node (node (node (lf 13221601413) (lf 78073244827662) (lf 13221601413) (lf 13221601413)) (lf 29140480991253) (lf 136355549880520) (lf 7379517370382741323804)) (node (node (lf 9961593105864873598986) (lf 747682207786909722) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 1564849) (lf 3318163) (lf 10805583994)) (node (node (lf 10404369013426501148682) (lf 127551536955442) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 120960239378628) (lf 3162439) (lf 90170758414372)) (node (lf 819750800968704134) (lf 14564368585) (lf 7379508356586416799760) (lf 882780298721918984))) (node (node (node (lf 22541666230281) (lf 78073513820174) (lf 22541666230281) (lf 22541666230281)) (lf 104465886920854) (lf 140753663295664) (lf 6862945487022662680606)) (node (node (lf 7674638256168252850316) (lf 747687706284572708) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 117111747289221) (lf 3457297) (lf 88519813840904)) (node (node (lf 121506572230797) (lf 107760327704644) (lf 121506572230797) (lf 121506572230797)) (lf 122059751022734) (lf 3408225) (lf 10805493810)) (node (lf 128104447402121) (lf 14832853205) (lf 8043483061248158040088) (lf 76973061865484))) (node (node (node (lf 7379454317793767399558) (lf 127550328553492) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 104466222637210) (lf 13872528070710259286072) (lf 8855274911780210950174)) (node (node (lf 47830836387863) (lf 882796794349125670) (lf 47830836387863) (lf 47830836387863)) (lf 57729259987013) (lf 3375389) (lf 88520215904270)) (node (lf 122606218043535) (lf 14698602709) (lf 3506545) (lf 17247977590)) (node (lf 11879686285) (lf 14967070879) (lf 7527091320773662916632) (lf 1044912086343630860)))) (node (node (node (node (lf 2483101701) (lf 675618016813301774) (lf 2483101701) (lf 2483101701)) (lf 11879702673) (lf 1777825) (lf 8043492070646436053020)) (node (node (lf 774704907479523460) (lf 82468338548758) (lf 774704907479523460) (lf 774704907479523460)) (lf 12819325103) (lf 1056889) (lf 9371864823832450269238)) (node (node (lf 972878685320454294) (lf 1044943972181000242) (lf 972878685320454294) (lf 972878685320454294)) (lf 1486237360290627659) (lf 3350935) (lf 882794047717539862)) (node (lf 99517145063557) (lf 14967038151) (lf 7379400270195359711248) (lf 738665113867026440))) (node (node (node (lf 10134560903) (lf 882783600209592334) (lf 10134560903) (lf 10134560903)) (lf 1499191) (lf 68727060930637) (lf 8043618171436002656284)) (node (node (lf 927837190414786694) (lf 84667361804314) (lf 927837190414786694) (lf 927837190414786694)) (lf 1515697) (lf 3482023) (lf 725162012505718792)) (node (node (lf 120409073868947) (lf 7919747122) (lf 120409073868947) (lf 120409073868947)) (lf 990906280989720716) (lf 3293511) (lf 1044925284308811812)) (node (lf 100067236438150) (lf 14564270233) (lf 7822320286348798918672) (lf 1044909888260341768))) (node (node (node (lf 9740205152083657170948) (lf 84665750994964) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 12416639157) (lf 1007667) (lf 6862999530218191224862)) (node (node (lf 1237139) (lf 90167872733220) (lf 1237139) (lf 1237139)) (lf 116561924366468) (lf 3195157) (lf 725164211797442572)) (node (node (lf 1302559) (lf 108859839397958) (lf 1302559) (lf 1302559)) (lf 5436416017) (lf 3539297) (lf 107762945015876)) (node (lf 128104447385737) (lf 14832804045) (lf 7600770210677578252312) (lf 6125012663782550487052))) (node (node (node (lf 5033271307) (lf 8187691028) (lf 5033271307) (lf 5033271307)) (lf 4094009373) (lf 8523849851) (lf 8043681222930297585694)) (node (node (lf 1252047979033067543) (lf 891803993067012134) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 114912455614661) (lf 3490077) (lf 88520216494094)) (node (lf 1318945) (lf 14363033746) (lf 3449251) (lf 630578722809937928)) (node (lf 97318390243469) (lf 17114587343) (lf 8855256894083166552088) (lf 76974001635340)))) (node (node (node (node (lf 4630618117) (lf 747675606824828942) (lf 4630618117) (lf 4630618117)) (lf 16174686381) (lf 1621361844068098120) (lf 9371657643955939688476)) (node (node (lf 918828892453707908) (lf 82471291338774) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226783) (lf 2105593) (lf 8043735281518988918842)) (node (node (lf 50029859676187) (lf 127550328750130) (lf 50029859676187) (lf 50029859676187)) (lf 1486237360290619402) (lf 3506497) (lf 88520753365014)) (node (lf 98967322140804) (lf 5973401625) (lf 6862900443329807499280) (lf 882780298319118344))) (node (node (node (lf 11208351879) (lf 78072708153358) (lf 11208351879) (lf 11208351879)) (lf 65424633258007) (lf 1639371844329504812) (lf 9371783744745506291740)) (node (node (lf 9346855575561) (lf 84670314594330) (lf 9346855575561) (lf 9346855575561)) (lf 1613893) (lf 3211529) (lf 88519813251080)) (node (node (lf 981886983818403986) (lf 891820485607211076) (lf 981886983818403986) (lf 981886983818403986)) (lf 61028197556239) (lf 3244363) (lf 891803996489564198)) (node (lf 57727112241161) (lf 14832853147) (lf 9298059812248247402512) (lf 5682236762817187397644))) (node (node (node (lf 110511187370117) (lf 90167872618516) (lf 110511187370117) (lf 110511187370117)) (lf 12416622761) (lf 16980287669) (lf 7822239229252087496734)) (node (node (lf 46731190542357) (lf 90168141725732) (lf 46731190542357) (lf 46731190542357)) (lf 179226167328839) (lf 3293463) (lf 88520081686540)) (node (node (lf 34636696870927) (lf 8188248138) (lf 34636696870927) (lf 34636696870927)) (lf 16174948559) (lf 3342697) (lf 108862456643654)) (node (lf 8560118009301034107016) (lf 14832738461) (lf 6715371531134182948888) (lf 7231862344203410636812))) (node (node (node (lf 1155085) (lf 7919452180) (lf 1155085) (lf 1155085)) (lf 12685107357) (lf 69827243499579) (lf 8855401012569777553438)) (node (node (lf 7895918115861830975622) (lf 91267384557606) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 128107132035271) (lf 3178789) (lf 141298250317844)) (node (lf 270353) (lf 1531274456747122708) (lf 3219847) (lf 8559928836122088685576)) (node (lf 61026049777679) (lf 729169) (lf 7527172385566955733016) (lf 891789699952721932))))) (node (node (node (node (node (lf 1106053) (lf 76973733691404) (lf 1106053) (lf 1106053)) (lf 12819226767) (lf 1827033) (lf 8855401009271242670104)) (node (node (lf 81000834017446539126980612) (lf 8188182548) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 12684992669) (lf 69826975227999) (lf 7379508369780556333096)) (node (node (lf 13745439023113) (lf 107757106135090) (lf 13745439023113) (lf 13745439023113)) (lf 128106595131529) (lf 3162407) (lf 108862456250388)) (node (lf 1351717) (lf 1745093) (lf 3539325) (lf 882780298318872584))) (node (node (node (lf 11074084997) (lf 1044913185855258638) (lf 11074084997) (lf 11074084997)) (lf 1482805) (lf 136905372803241) (lf 8043555121041219354652)) (node (node (lf 43432789811215) (lf 82471560331286) (lf 43432789811215) (lf 43432789811215)) (lf 96718788214909369626001440) (lf 3260675) (lf 8855365009061525962828)) (node (node (lf 10404224882845128286218) (lf 127550597431346) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 59928551661581) (lf 3227973) (lf 88521021685786)) (node (lf 161631833538599) (lf 14564384981) (lf 7379454313390888255504) (lf 74774173073416))) (node (node (node (lf 1122313) (lf 78073245302798) (lf 1122313) (lf 1122313)) (lf 104465954168982) (lf 62129856913457) (lf 9298140883638609985564)) (node (node (lf 97316511015053) (lf 84670583586842) (lf 97316511015053) (lf 97316511015053)) (lf 1459212463857246212) (lf 3326221) (lf 88519813726216)) (node (node (lf 85837127663781805736280076) (lf 1044942873877610564) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 122059751022790) (lf 3424597) (lf 108862456250418)) (node (lf 92919941079177) (lf 6241820701) (lf 6862891440528599253016) (lf 738667307118788620))) (node (node (node (lf 7379382255801213173892) (lf 107756703334420) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 67623924949019) (lf 8523817079) (lf 7822257243650597011486)) (node (node (lf 10182981059645284720644) (lf 91266847490086) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 117661167575174) (lf 3522841) (lf 88520082243596)) (node (node (lf 86441664369572614550798350) (lf 8188248172) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 16174948553) (lf 3285391) (lf 10805526636)) (node (lf 1417261) (lf 14967070935) (lf 7379481339386699038744) (lf 747674512145039372)))) (node (node (node (node (lf 1089541) (lf 882783596853755918) (lf 1089541) (lf 1089541)) (lf 7583703057) (lf 1810641) (lf 7379409283991684235292)) (node (node (lf 112711552868493) (lf 747680004871340054) (lf 112711552868493) (lf 112711552868493)) (lf 8523341883) (lf 140754602934462) (lf 7379508373079091216430)) (node (node (lf 101715094462601) (lf 107760058925106) (lf 101715094462601) (lf 101715094462601)) (lf 8560262138234951729288) (lf 3326247) (lf 725164212468531222)) (node (lf 1315079681447600132) (lf 65426780905495) (lf 7895891089861657165840) (lf 693629112761401352))) (node (node (node (lf 13221798021) (lf 78073513263118) (lf 13221798021) (lf 13221798021)) (lf 12416622757) (lf 136355549880488) (lf 7896026204447548293148)) (node (node (lf 113811198828687) (lf 747682208457998362) (lf 113811198828687) (lf 113811198828687)) (lf 1564833) (lf 3326211) (lf 725156514947497992)) (node (node (lf 102815008792731) (lf 7382859826) (lf 102815008792731) (lf 102815008792731)) (lf 114362968211596) (lf 3211591) (lf 882795697723179044)) (node (lf 100067236446375) (lf 16711885013) (lf 7379517363785671557136) (lf 882780301943144456))) (node (node (node (lf 40133852274697) (lf 82466727706644) (lf 40133852274697) (lf 40133852274697)) (lf 3825639449) (lf 1153054011328954544) (lf 7379454321087469649950)) (node (node (lf 7674638256168252850312) (lf 882795691481907236) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 116561924391109) (lf 3490065) (lf 725157614727577612)) (node (node (lf 846764701413228684) (lf 107760327770180) (lf 846764701413228684) (lf 846764701413228684)) (lf 122059683840142) (lf 3440993) (lf 17247944754)) (node (lf 97318121808009) (lf 14832853197) (lf 6198817661073102192664) (lf 76974001389580))) (node (node (node (lf 7379454317793767399556) (lf 7248166932) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 4094124061) (lf 13872528070709319761976) (lf 9150422816960100646942)) (node (node (lf 47832447000599) (lf 882796794617561126) (lf 47832447000599) (lf 47832447000599)) (lf 40136939708425) (lf 3391773) (lf 882794047180668942)) (node (lf 7010483411371519295630) (lf 14430150803) (lf 3252619) (lf 630578715964833800)) (node (lf 12684992677) (lf 14967038159) (lf 7600878297068635340824) (lf 76973062111244)))) (node (node (node (node (lf 4630585349) (lf 693632411296284686) (lf 4630585349) (lf 4630585349)) (lf 16174686383) (lf 1712289) (lf 8855148809891132719132)) (node (node (lf 918820095555379332) (lf 1044917583901769750) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819325087) (lf 1056881) (lf 7896134305132256542774)) (node (node (lf 972878685320454280) (lf 108859033698354) (lf 972878685320454280) (lf 972878685320454280)) (lf 12175256455500821782538) (lf 3375425) (lf 1044923634303172630)) (node (lf 99517413499013) (lf 14967038103) (lf 7600761199080276983824) (lf 747672308289945608))) (node (node (node (lf 11208302727) (lf 882783600478027790) (lf 11208302727) (lf 11208302727)) (lf 31339772796951) (lf 68727060930605) (lf 8855274910680699322396)) (node (node (lf 927837191354318991) (lf 1044919782925025306) (lf 927837191354318991) (lf 927837191354318991)) (lf 1515681) (lf 3514795) (lf 725164211529007112)) (node (node (lf 837756402579759250) (lf 8188182578) (lf 837756402579759250) (lf 837756402579759250)) (lf 1695823) (lf 3342663) (lf 90170759004196)) (node (lf 1384489) (lf 16711884953) (lf 7896107262643771342864) (lf 1044909888528777224))) (node (node (node (lf 84122371432581) (lf 84670582833172) (lf 84122371432581) (lf 84122371432581)) (lf 12416639145) (lf 16980582613) (lf 7379508364282998194206)) (node (node (lf 1269907) (lf 90168141168676) (lf 1269907) (lf 1269907)) (lf 1630279) (lf 3277077) (lf 738678858970333196)) (node (node (lf 17044242358287) (lf 127550731649098) (lf 17044242358287) (lf 17044242358287)) (lf 7583965201) (lf 3178857) (lf 107762945048644)) (node (lf 6789194545579406164104) (lf 16980353237) (lf 7895918115857467949080) (lf 693631311784656908))) (node (node (node (lf 1812062219) (lf 107759387836436) (lf 1812062219) (lf 1812062219)) (lf 8389107741) (lf 69827377979483) (lf 8043699237328807100446)) (node (node (lf 118207768879251) (lf 891803993603883046) (lf 118207768879251) (lf 118207768879251)) (lf 119310502125765) (lf 3359007) (lf 88520752545812)) (node (lf 270367) (lf 14631469202) (lf 3506553) (lf 639585915219591176)) (node (lf 103915460010125) (lf 14966972575) (lf 9371765728147973521432) (lf 882782497745174540)))) (node (node (node (node (lf 2483200005) (lf 747675611388231694) (lf 2483200005) (lf 2483200005)) (lf 11879653521) (lf 1621361844068098088) (lf 6862945485923151052828)) (node (node (lf 1171471) (lf 82471559774230) (lf 1171471) (lf 1171471)) (lf 516157) (lf 2105585) (lf 8855419042361449857082)) (node (node (lf 32437539397643) (lf 7248363570) (lf 32437539397643) (lf 32437539397643)) (lf 1679437) (lf 3522881) (lf 738678859909857306)) (node (lf 98967590576260) (lf 8120901717) (lf 7379409277394614468624) (lf 891787497708077064))) (node (node (node (lf 13355835527) (lf 78073513459726) (lf 13355835527) (lf 13355835527)) (lf 34638307581975) (lf 69826572574799) (lf 8043681221830785957916)) (node (node (lf 82208726765350394861289480) (lf 84670583029786) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 46734412161093) (lf 3260681) (lf 882794046778015752)) (node (node (lf 981886983952621714) (lf 891820485741428804) (lf 981886983952621714) (lf 981886983952621714)) (lf 61028197523471) (lf 3293515) (lf 1044926383820439590)) (node (lf 26940786647049) (lf 14967070875) (lf 9371846788543219826704) (lf 639588116256112652))) (node (node (node (lf 110512261111941) (lf 90168141053972) (lf 110512261111941) (lf 110512261111941)) (lf 12416622745) (lf 16913465556) (lf 8855256897381701435422)) (node (node (lf 46732801155093) (lf 882796790993535014) (lf 46732801155093) (lf 46732801155093)) (lf 118211393167559) (lf 3326231) (lf 882794047046451212)) (node (node (lf 52228882915343) (lf 127551268569192) (lf 52228882915343) (lf 52228882915343)) (lf 14027448465) (lf 3178861) (lf 108862456676422)) (node (lf 12550791341) (lf 16980353181) (lf 7379454317788934766616) (lf 738667312890281996))) (node (node (node (lf 15944059559947) (lf 8187887636) (lf 15944059559947) (lf 15944059559947)) (lf 16980091067) (lf 2072701) (lf 8855419026968287068190)) (node (node (lf 7896026205551489900690) (lf 91267653271590) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 128107668906183) (lf 3195173) (lf 91270269943828)) (node (lf 1319071) (lf 12544200349672429617172) (lf 3391869) (lf 639585921259388936)) (node (lf 11879702695) (lf 1056857) (lf 7822320290746845429784) (lf 891789700221157388))))) (node (node (node (node (node (lf 1204357) (lf 76974002126860) (lf 1204357) (lf 1204357)) (lf 105015105872015) (lf 1827025) (lf 6641539521041959993372)) (node (node (lf 81000834017453136196747268) (lf 8188248084) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 16980091053) (lf 115457138711704186097745982) (lf 7896026211044618059816)) (node (node (lf 31337759301641) (lf 1044942872669356082) (lf 31337759301641) (lf 31337759301641)) (lf 8560262142083443769540) (lf 3211559) (lf 10805133332)) (node (lf 29140078370853) (lf 1761367) (lf 3359103) (lf 74774978134024))) (node (node (node (lf 13221568645) (lf 78072573739022) (lf 13221568645) (lf 13221568645)) (lf 31339638579221) (lf 132506789159081) (lf 7379481341585722294300)) (node (node (lf 25840603750411) (lf 738675009471676442) (lf 25840603750411) (lf 25840603750411)) (lf 1564861) (lf 3285391) (lf 88519813898248)) (node (node (lf 10404368998033204142090) (lf 127550731649074) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 114912724033677) (lf 3293509) (lf 88521021767706)) (node (lf 100617059377319) (lf 14564384969) (lf 7527028265980833103888) (lf 74774709944328))) (node (node (node (lf 13745036271621) (lf 78073513738254) (lf 13745036271621) (lf 13745036271621)) (lf 101167352037526) (lf 111225898279995991730552880) (lf 9371927859933582409756)) (node (node (lf 114908697059465) (lf 747687701452734500) (lf 114908697059465) (lf 114908697059465)) (lf 117111747322053) (lf 3211535) (lf 88519813742600)) (node (node (lf 85837127663781805736230924) (lf 107760059252804) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 999913480378695822) (lf 3539285) (lf 10805133362)) (node (lf 128104447402149) (lf 6241755165) (lf 7379400274593406222360) (lf 76969169551372))) (node (node (node (lf 7379454313395251101828) (lf 108856349179924) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12685107355) (lf 8121147447) (lf 7896044219945569435678)) (node (node (lf 1237015) (lf 91267384360998) (lf 1237015) (lf 1237015)) (lf 117661570228358) (lf 3244315) (lf 88520215658510)) (node (node (lf 87421577519247) (lf 8188248174) (lf 87421577519247) (lf 87421577519247)) (lf 14027399313) (lf 3342703) (lf 10805526638)) (node (lf 59926403915789) (lf 14967070927) (lf 7379508360984463310872) (lf 882782497342373900)))) (node (node (node (node (lf 872488965) (lf 78070291791886) (lf 872488965) (lf 872488965)) (lf 11879702701) (lf 1810593) (lf 7822131141761518780444)) (node (node (lf 95118293049477) (lf 747680009703178262) (lf 95118293049477) (lf 95118293049477)) (lf 8523341855) (lf 1056895) (lf 8043618184630142189620)) (node (node (lf 828750302635278472) (lf 107760327360562) (lf 828750302635278472) (lf 828750302635278472)) (lf 8560262142083443769480) (lf 3277107) (lf 738678859641421846)) (node (lf 99517413531813) (lf 14564384967) (lf 5829873768000938803216) (lf 738665109035188232))) (node (node (node (lf 882795696314450053) (lf 7305793436785970806798) (lf 882795696314450053) (lf 882795696314450053)) (lf 12685058213) (lf 131957033337000) (lf 7379535384781250838556)) (node (node (lf 783713206245908614) (lf 747682208726433818) (lf 783713206245908614) (lf 783713206245908614)) (lf 1548465) (lf 3350935) (lf 725157614459142152)) (node (node (lf 102814874558611) (lf 7919730738) (lf 102814874558611) (lf 102814874558611)) (lf 120960239378572) (lf 3227975) (lf 891802896977936420)) (node (lf 95668787273862) (lf 14564368537) (lf 7896026197850478526480) (lf 74774173270024))) (node (node (node (lf 9740205143287027277828) (lf 82471291109396) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 3825541145) (lf 1007735) (lf 7895963155152276619294)) (node (node (lf 7674638256168252833928) (lf 1044925280483164196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 112163609419908) (lf 3522833) (lf 88520081440780)) (node (node (lf 990895282853224602) (lf 1044943972181033030) (lf 990895282853224602) (lf 990895282853224602)) (lf 7583965263) (lf 3490145) (lf 17247977522)) (node (lf 128104984289445) (lf 16980353243) (lf 6862900447727854010392) (lf 675616913275142156))) (node (node (node (lf 1006739467) (lf 7382384660) (lf 1006739467) (lf 1006739467)) (lf 8389107771) (lf 16712016057) (lf 9297996769550045495326)) (node (node (lf 47832447049751) (lf 891803990651093030) (lf 47832447049751) (lf 47832447049751)) (lf 57729259986953) (lf 3440925) (lf 1157532865903755278)) (node (lf 8191210140627843104918) (lf 14698586259) (lf 3375481) (lf 630578717978099720)) (node (lf 11611185293) (lf 17114587351) (lf 7896026202248525037592) (lf 76973196328972)))) (node (node (node (node (lf 1409392645) (lf 738668412133474318) (lf 1409392645) (lf 1409392645)) (lf 11879686313) (lf 9445732885817342951584) (lf 9150296715071022415900)) (node (node (lf 918828891648401540) (lf 82470620250134) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819292335) (lf 2105599) (lf 8855401025763917086774)) (node (node (lf 17044376608779) (lf 108859570569266) (lf 17044376608779) (lf 17044376608779)) (lf 1486230763086635018) (lf 3408193) (lf 1157552657650221078)) (node (lf 98967590600869) (lf 14430036119) (lf 8043483056850111528976) (lf 7305658325498614562824))) (node (node (node (lf 13355786375) (lf 8560181040999756775438) (lf 13355786375) (lf 13355786375)) (lf 30239992635415) (lf 1639378441600868428) (lf 9150422815860589019164)) (node (node (lf 927837191354310790) (lf 84669643505690) (lf 927837191354310790) (lf 927837191354310790)) (lf 1450145) (lf 3547567) (lf 738678858701897736)) (node (node (lf 981871590655615122) (lf 8188248114) (lf 981871590655615122) (lf 981871590655615122)) (lf 61028197556295) (lf 3162443) (lf 91270270042150)) (node (lf 22542605918217) (lf 1794139) (lf 8043681215233716191248) (lf 74774978871304))) (node (node (node (lf 92918464454789) (lf 90163309215764) (lf 92918464454789) (lf 92918464454789)) (lf 12416639129) (lf 16980582581) (lf 8043591150937750011934)) (node (node (lf 15944596496389) (lf 882795694837497892) (lf 15944596496389) (lf 15944596496389)) (lf 179225630408775) (lf 3326229) (lf 1157515273583230988)) (node (node (lf 34636696870935) (lf 127551268520010) (lf 34636696870935) (lf 34636696870935)) (lf 14027448525) (lf 3211625) (lf 108862456283206)) (node (lf 8560118009301034123428) (lf 14832803997) (lf 8043492068447412797464) (lf 693631316348059660))) (node (node (node (lf 5033287691) (lf 107760058925076) (lf 5033287691) (lf 5033287691)) (lf 12685107381) (lf 69827377979451) (lf 7896134291938117009438)) (node (node (lf 118209782210711) (lf 891803993872318502) (lf 118209782210711) (lf 118209782210711)) (lf 128106595147973) (lf 3408159) (lf 88521021014036)) (node (lf 270365) (lf 14631485586) (lf 3539321) (lf 639585917232857096)) (node (lf 846773498580074636) (lf 778329) (lf 7379535382582227583000) (lf 882782500026875916)))) (node (node (node (node (lf 4630683653) (lf 882783596854001678) (lf 4630683653) (lf 4630683653)) (lf 16174686377) (lf 1621357445551554600) (lf 7379454319987958022172)) (node (node (lf 17043571204107) (lf 882787997719232534) (lf 17043571204107) (lf 17043571204107)) (lf 516153) (lf 3162371) (lf 9150566947541339553850)) (node (node (lf 50029725442059) (lf 7382581298) (lf 50029725442059) (lf 50029725442059)) (lf 59928551710789) (lf 3547567) (lf 747686059164614682)) (node (lf 1368103) (lf 5973385241) (lf 7600770206279531741200) (lf 74771757154312))) (node (node (node (lf 11208417415) (lf 1044913186258354190) (lf 11208417415) (lf 11208417415)) (lf 65424633159703) (lf 1648379043718479918) (lf 8043699236229295472668)) (node (node (lf 82209907429036952849072140) (lf 84670314790938) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11953868503918762827780) (lf 3293449) (lf 891801246032773128)) (node (node (lf 1286173) (lf 107759522103364) (lf 1286173) (lf 1286173)) (lf 100949364644900102929465358) (lf 3342667) (lf 91270270599206)) (node (lf 57727112224777) (lf 122060556427418) (lf 8043708236831480463376) (lf 639588117866725388))) (node (node (node (lf 110511187435657) (lf 91262820859924) (lf 110511187435657) (lf 110511187435657)) (lf 16711622837) (lf 16913465524) (lf 7379535385880762466334)) (node (node (lf 46731190509573) (lf 91264431570982) (lf 46731190509573) (lf 46731190509573)) (lf 117661570236615) (lf 3408153) (lf 1157532865769537548)) (node (node (lf 52231030431771) (lf 127551537004648) (lf 52231030431771) (lf 52231030431771)) (lf 14027432137) (lf 3244397) (lf 10805428298)) (node (lf 1433773) (lf 8523604059) (lf 7527028270378879615000) (lf 747674507313201164))) (node (node (node (lf 15944059559941) (lf 127551268519956) (lf 15944059559941) (lf 15944059559941)) (lf 12685058221) (lf 14020102025499227422780) (lf 9150566932148176764958)) (node (node (lf 7896026202252887867526) (lf 91267653287974) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 128106595147913) (lf 3227941) (lf 141298384551956)) (node (lf 1319069) (lf 1777877) (lf 3416479) (lf 639585922064695304)) (node (lf 11879702671) (lf 729121) (lf 7896107267041817853976) (lf 76974001831948))))))
set_option maxRecDepth 524288 in
private def p15630 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9fc10782b8947b0c8c18f87e69477086c2254a39844a066a51bc35b05c514560e381ae890f14542434a3584b60762519c22d033528c60e982ff085d28be1c382e494170c145054a2d876e0dda3c8c01509451e062518a1d0a76157a154c2a9002a004442c42a98f22007c3c0424b86ea0dc4003838705a20ba416c424784960aa41234a2b803e215a055c123015528a61c282d0944f2814162455f85d2157a510ca2106e928961c28a2386e6288600382d2943f03140494a1d940a0b0250dc011094928661ad844a887311f421c4a178886107a50ac043140d261e17382e5066a0ba44c383169427009c17c82d094230bcc1714a0f85ee0b8a506c35d068915b60db856c9417009c1684a09876e0c6a503c2f705c925ee4bd8316940b14840014a03802e12aa500c3b7063127fe17782d893fb06d40cc497f867225fc18b49fb820a00444fcc0f3135612924fbc1670d4527d612a824493a708b40e1819a93730d8c06649ad8afa11fa4bac32905a515ee00884aa8af30c7c00a82c0810b02ec0424573844a11822afc55f05c515b600981888acb00b4169455f866a0c5a2abc02d0339155606889748aa70fa44b682d88a970be401b80648a930c8c18b451386720b6a265c179099512361cf848c88db124c236414582ee05120a1c1770285051e0bb8146890f123c24340bd82f602f2235c49308d503060bd80c0817f05ec05f410b82f2042a084c179021111fe248847e892f144c24b44dd8a26137226bc51309ad131628984c489b7152426d44bf8a9212fa2a2c5730a8913a62b284e889ab159426a451b8ada157a261c56d098512ee2bd8556895b15ec25d44a18af21552200c5530801127e2a58400854b146c1524003893e000a24bc4ad00050fa6250800282c705d40b1416582ea0592047c08f07d10c3624b830c8937126c4dc44998932274a065c18301951a0e01682d08a9f05ec341449d805226b2067c183019d03260c180c8819b060c066414d82fe05320b8c17d02e105be0be816e889712742254449893a112208ac181022904460c08110822706040894471893611c2245c4970915122624b848889031264240451d854a10042a7851c8a3f0a9428f851c93e7059c05849f18186025a4f7c0c301610d3606180ae86930d34203834893db0244005406d80ea01b24f5c96d09f927a6101803b016d279e101874e894b129400149e5840600ec0d949c393860b5a02ec03300b9278e1c682da933b00d44ce49e18376068a4ccc0271331022e04581f68ac715b42b149df8a0e148a4eec07907720c6a4edc1a50953000c254850a93b300e406881670205275e0688167027927561c6898f85b614b6001852d0af612823b5c48308811d3e01c8167016d1d363a6876b08a21d3a3a6c44f08a61d32239c4730d41132617582c080db05540558003131e1322035c06d000a01aa246c17701b6093c08543e9850a0542186c3e909190c2e18584110619274e144848093a30d7c1e68416888f125422340cb86ce032a0a8c17f02a126fe01389be939f100c203832e934b0e9c1f68359082d1a8e01c80ae8aa305ec04083c7028d049600189a50249132e12883a30802132c084450d8a1a068a266c55109991a0e1068355017d19c601186fa8c8f0e5c07d463b804e0be416744f38aa213ca30dc6710c8e18ec091861a8ce31a0c338811b0d452736163833292d7034c4b546838242046434146df806e002a270c57309c1146628c82a48b1311b436f82a489c71544271454d8076002a265c4e10ae61532259c4b3099513d62c484f49397100423684b10a9926fe18282ce8aff26fc0c544cf840606ba25bc4b7099d13b616089bf0311137e276857f09bd15a625985689393008c0fb49c78052002a4e2c2d913870b0c4e0c5210a5515f62bf857c934f269c0d149bf8a02149e2a4852689cb12dc272405d80ba002a4dec077062d26ee0b381369343141425cc5790971143628689a105b11bee06a800a8dbf12c428c414f82fe053a36ec0d50269161e36e86df0571113624e844c8ae31bec37c82b88a2f145c15245158a2a0a922a7c4b70aa512c625885708a8715fc2a144b5896a153c20045158a2a16242c349b9876211c24dbc291052626d602181b289cf15b427346d78dae1b5415c46ff88521172087c181021d05b60be816c8a631bf437f82b889b305f40c085cc894f1364253853105b126ce1c28374936315b426449af8afe13b216fc2f705bd26b60f780928a8316242a0455d8af215724d5c56509b126a601183328a671524299499193220c6a251c4a30005269e27d8504934b263c27344ab800612a625584a8934725f416b44af895e14324d0c4af0a69131e2bd84c6933f0e5c0208102933b009c005453b8ada14ea281c4af0a05266e0a08017010d25c60018971031913462bc84d0825301c40a08128933300cc005499783f606924cac02b00151a9622186a489f715e427d44c18af21302287c5650a1d264e18c8991800614ec4c7c56d0945263606180310165262e28381a0931300840c4498792f60b0229ec5490a79261601e800a93070cdc4c0c31b12ff0b6c4bec96d0a7125ee29b85218af214824bcc38505a525de11f81a292eb00e400549738316000c4b8c4fb0af2127a4b7c031001525b62bd852c92d70e5c1bb45078af6141a4b4c33705b5) (q (ReplayFast.packedGroup 6 0x45c04f8029056a0ac4139800d0586148c29484ad09ae014c072820b04e2061c2f180910bf60f1c1a8814514d602fa070c2b5056209ca06ec00d000a001c014802301ba06040bf85c7047a03844fe46298972000a11ec2b50562060411e418d800613ec0c1817f143a063418e860183ca026206ec6bd0e5a03742fe8713000612e402981b5036e1ce40d8823313f60e1c1728751071a1d4a2fec18102fe171c15a817d056203ec1b585e78bfa09ce070823d8462179a06ec18102fa17440bf85c7026e180408d87228143177405080bd8e8611443a940a1800a001c345802900461a14006817d030218a4025868d01b6036416185230a0e02f435980f904660374050823d034a1ae205ec68b000a001c01480230d0a1a3406c800d0c52012c05e86b901ba08f60c1817d047a1734357423d856a05f4158823c817b1a3400280070d1600a4011868501b2003406d82c30a52140c0c682730a46141c314820b0096093c15a817d0562037405080bd047b027c1188654817b1a9c0b980bd099a0a9411e81a48143060c0be81f9014202bc357468d801a0014003868b0052008c314804b0d0a0ad40bf82b10d1a1aea06ec18302fe125c0018a1d0a5213ec18e82c3013203740f2818c8c531a1415a817d02fe0ac415b81810afe183430f81d50dc6069c07c862b01d208c40bf862904561c42371c17f02fa183434282b503060ac4057862701461bac346c231045618a2342c2b5030605f40bf82b703021adc082804b0e1e03e4342860d0c3e07540d380af152e189a342c18102fa1adc082870f01f2012c15a8183056e036437186850caa07540d380af0d1a2a5e05186e88dc70ad415882308d9b148427d82c301ba062a345c6db08a21b922bfc0db01b215fa2eec007000a0ad40c1817d02fe0adc0c0802d004e00ac36786ad0bba164c30685c7020a012c368861f01f207540d386a30d9a189a2eec02700561ab434581b50bb91a2e013802b0d5a1b3c0168007000a0ad40c1817d05620adc0c0868b020a036436880f9046216ac32a868503aa069c351868d0d9b028c366468b805600b434545dd80560ab415b82b5056200b436b84150bba06fc371844b085d1a2e36782ad056e0ad415886d7030208c436d822b0bcd177636782b5056206042ee4587856a05fc15882b7055a06042c3802d00561b5c0ea86cf0d5a1b640db861f0bbb177406c82310d09161e0038005056a05f40bf82b1056e0ab40c085870e721af4014872d03aa1c0c0db861f0c9a177408b810501b61c8c389868b026e0dac07d425b84b6094c0d84a95826a0f440a845a185fe00dc171458d8b4203a42c64a5b8672263a4dac20d06aa111a48ac25108d50eae1d583a505c907d6201840d069507ce0f981f50571081e0218207015e0a644da45278a4e15623a6c1b1052e094c3a640cb806a0094065825d0335032e03180cb14b524460ef81969043208448a833b067a244248ac91f06722452549c3cf09012a461ae80ce951f00140c981ae904320a4410833710452a361d883ad0d0527461f289d092f70c8416042c5864225ec1624a8b87b60542544c19d04b60662543c2f105812a160f7802914ba096c0ce4a8380860b8a540c025038a29fa489c91305da241a1e9c3d3082d29fe0cc827f033529f602182e686630d5c1a5432d866210341964a7b83da12740148281033929e617682c094ef04140294a7585f21082539c3730dde0dda527c1cb149d27461d389d094e30cec18d4a6f8a4a14ec4de413184f604c40a74279842e09e415c4a43838e10c231dc03b0b99180e0c18181006a00940e280628bab060c0be85cd840602ba299c5330dd601dc3a34533830605fc0ef8533093a1b6c03987468a6707940c1817d016a0cd439582b5030605f415b80af0d4600f4018803b0e221d1435d81d50e6e13f60db853309fa15b2299c17d030225b428382db034603b407785cc8653060c0be81810c06163405285d485f314cc2ac4219805600dc17c863b05a20b94171832906ae0e941f684168117086404542858186008c4f88095050a053a51fc3a908e10ffe1fc83fd07fe11dc1468a4289bf0a1c24043b5876a044a080c4df021103f607e8009020128161e683d306e91d363a68a3e93a31d344e849a58e9a269220bc74d082d0ae63a682b893fb281416146998d421a0231cc11b0c7115fe2bf82c28ceb107c4fe843a8c230cbc015832a8b93184407485c88b87182407585c28c7f18fc33a81190d3129b6061806494d712cc2784687805a0662324c38d047e14322edc6490d0e03ac2ed46a18d42046432249f1804627c2534c53d0a01299e01082c094cb010c0d84a6380621bea530c339134626f252fc04305c929760f78029033126b64d6849e94b700d401281c500d1296601281c5033113b601084ec947306d451c4a57848a06c252ac1b90345294e0fd81a080b30164067465d826a022405745f38be603ac32e408580de0212528c1c5149f00d40d74a4d85d60b04525c9c105ad292612c84708ddf0f2c1df4215842a112a376c6ed0dde105a296c52d05ad291e10980ce948b0cdc18b471784a6091238ac7170e2a0ae2262c4c50a7d290e23f857d0a2d28c618f82c5063228661bc83b706e9021e0a080870986128a10dc1d305fe28c40cc82e304362862520c37906e527f60f289fc947f) (ReplayFast.packedGroup 6 0x5f40bf861305160d44137846d0c8609441d1849102fe060c2cb817d0c260a8c2048173082a0adc15687650916186c1f1847708321134320820d0886121a23bc17f0922060c2cb817308ea1904106858888eb105415b844a88db0d4420982b508e20a8c3b2817f0306165c0be861308da190421984350c7e189423986cb009a012c31e84290c4111ce0c18415081e0604239847508520c144d4806288eb060c15882b7030201ac03281d3139111ce01880330de6055438d446d82fe060c2cb8181061a108c310806b00961b2a212c409055a122a151c409055a122c15143fb830605f42cd820d0cd50fde0be817f0cda046c31b42a182fa05fc15043c782fa05fc0c085c50236173a1bdc54f028204221acc11907921a021a8c17d02fe06042eb81190b950c3620a82b7084a1132151c17d02fe186c20782b109020c341518472861b05f40bf847b08ee1a62151c17d02fe11d4150c6390cdd0a7e0698009000e072c0d880690862095c1da40f781ee0fc40b7429d80ea125a139c2e506b20b9a11ec3cd065d081600a8a7883ff0cec4c841bd8a7e0c6a0d2c00713750636012896e830f08140ff82b882cb00ac4ba416388ba097c2314161804625ba0a2c2b502fa0ab40c08041048603e20a1c17d03021a5c33d80e90c09045e0be81810ba603b433b4107807202c2080c2e900c9037622786c8813f027c0528077014f1bcc22986ea813f027c204818302fa05fc20a80dd068a02d4058800500120254052817d02fe01cc03c86d3014e04d206ec09f030605f401e80af0baa029403980790d160ad40c1817d02fe0adc0c0849d013202540f281dd000e008c01581350d6a0754391871f0e3a1c940db831f0b4e177c02684ec81230bb4048409f830605f404f80b1066a02bc0fc831d081210541db85d5068a029406e80bf030601e40be85d501620cd418e83b7062614e428381010e82114c39b4101830605f405781f902fe06940d08101000e03540498533046e1c32080c18302fe12740058023020e08dc08041078d6606dc38741018d7606dc39540dd80e61b6405f86d1062614e436d8507046e069205fc17d0302034c323409f8812103c04f83be814f060c0bf81dd01261a2a04fc09f0d1601cc052c76108a61d1a04fc03b007a00240bf817d026a001401881830126079401c831d076e127429981dd016a0cd404f87570e5e1cec35f856d14d20c4a051c4530ec1027e15a82b703aa027c2298740813f114c38d873509fa1b2a048c18302fa05fc0c0800d000a001c2ee868b0052008c04885930b16167404f80db01b216cc2d5845908b616e42dd8251074609d41e480a306d604dc2db811b028a1c8c35a871d09de15fc25881bf08d9028e0c1817d0b3a06042c5817f0b260ad415882b7055a03ec2da80eb0e1e1acc389857f036a06fc2188714813f060c0be80910b3a06042c5817f0b261a2c01180290bba001c002800d056a0ac415b82ad0d621aa43818571013e02941b580a30b660f141cf80a701ba02fc0b183e3061a16f205fc18302fa16740c0858b02fe164c0b98117017e063412781bd04e20424070c4e10a31037627b84f9135e13840a382a30211029e14e829f0202051a052c18302fa16740bf8593026e16dc08d86f68147001415a868b05620ab415b80290ae2008c358800d0122177438180a3036e14c40de818302fa16740c0858b020e001c04f86a902fe164c0b9836b0b660f14052818d04e2051c27982a502c20382052c17f030602442c98005000e027c1b585b3078a0ab40be859d022e050c27584f501ba0c342de83e3051e0592051c18302fa16740c0858b01d216b415882b5056e0ab42b885a5017e07540d380af0b52029c373409f830605f42ce81810b1603ec2da80eb0de9024600280070d1600a40118091014a027c358804b056a05f40bf82b70302183430f81d50146069c07c862b01d21bd2051c17f02fa18340c180af0146189a04fc68b0046024435880a500960ac415a8029056e0ab42b885dd0e06001c002800d02fa027c32681d5017e060c0be80dd01c3173437340dd80ee1c1a04fc70305620ad415b82ad0ae2060c0be817f082a103c05f809f022e1b9c37b80af026a037427681e50656026206ec18302fe0c740ee8098817f060c0bf8003143a13ec18e86010311029634580910bba1c0c0c0817f0b8e05f42e880a5022e04642fb8005017e00340c181dd01320c7450e40bf830205f42e88183015e1794051c0a30dcd02960c0817f0b8e0ac434582b500520adc15680910ae2008c35885dd000a003405f83c5014902fe0c0817d0ba21c0c15a82b1056e0ab416185230a4212b40018053013e06dc37385d50a610296048818102fe171c0a184f1096613bc2a284eb09ea1bdc0be85d1000e00341bd83f707f602940b282a1017d02960be817f026e1c1c1db81810ba2027c0528990814309d423f40918d16008c2ee8005082610240c1817d082a103c0c080a10ba2037404f80910b0e17343764091830205f405085d102fe171c2ee868b01ba045c04f8029000e001415a82b101221c7437481370bfa179c387817d02fe04dc0c085d1056a0ab41b585ff01de17a42ea82408123028434580230052003404880e1058614a426b80e504561aea070c18102fe03842e34091830205f405085d102fe171c2ee868b01ba))) (q (ReplayFast.packedGroup 6 0x7c3e543e1919a0074432406d867a07ec03643df804228aa1eac01d0456062a1e4c1b7134e062a1cdc2ed07350f1e00f885a8787007443b43c186f2263c1c38370876b0cf44c743b3846e29521d1c1b304aa06ba049c0c301250e8603a852c873f06e450b439b949608121bec1af036609540ed437b88a2114c46d4359919e06ec46342f985ae0be450b42a3854610ea1aac35106a71144229884a86a320b4227882a8217030c004800702150cce17682d6828f0c7c29082048217051c033c10b00cd0c4e201840d0689044e089806281b70bac52580da8537030c14d83eb01610c36009801d0f090a6e00480c3131a02c414d816e8227043c08983b300cd0b76049809707b6053a163c3e70ddd0afe18f8780854b024c4dc809a80d3002400382ff00d10a3e0bf8183012509b6175826c85030a0413f828f055e0a0413f80cd01250a8e28d84fe85430bb450e41c985560acc0e48a56851f026c1b18092851b0a4415c428b85da0b6213ac1b313ea06ba138c0350ce109be1c782fd14bd09b6176877a84c70c7c189426180f2125a128ca0906ed093e01b82ff05c9093603c8992841b01e42a9420b852209120b9c07714b5057e002865c81970714065415d80421b320adc07712fd0216007808482b308040d74147804629b209cc3af0225048e01d84ce81ef0a6407b412184c60ed208fc3d909bd023e1eb808e82330f7424c410b84c2044a084c28701c30f5424040db85d6299a06cc38506e6030600382d0817f0e3416c40a1906e20fc19b88388103010405f407b83a60662026c01d0ded011e0be817f0272011c39384510e41011e026817f01b2011c091818302fa04842c784750c2a0d541068495030217041518173021618641e0826f08fe160c25a839f0746183c30b8459084a181c30d824d07fd013606c817f02fa0202023c18302fa105415b804d0b36011c1aa844b0cd5011e0be804d01b20f1c0bf860b008e0fdc1d180e1078605cc212861b07be12d42ba84651229011e070817d009a03640bf80db00f6011c040c3df028d01ee0be804d02fe03641e38413056a0e7c1cd83a10cca199c32f84250c3601ec23880a107f605f433580db0306166c2048415083210a4325804b018213342b58447087a198c16e834480f705f40c1859b02fe182c20a840f00f602044e686608143105415b80a081b705f40c1859b082a0adc1aa83530cd6197c050c4230899011e06c817d02fe013430583c30306166c1e38173082a0adc25a849f0802160c4d78543096e1394023866b089a0c34211864b0cbe082c1278332808f03640be817f009a182c08f83c30306166c1e382a3041a05f40c1859b02fe182c050866f08aa115c3328653049a09c41998046809b103c1588481030605fc06c811b0b2211d431a835502fa109430d848f07c20f1c151817305420f043b28767086a10cc22186230c621d8c02683f704a20e8c4e5404d830605fc2c884730d960134025862f0852187206cc0d9082a0adc06d844b0d39036e0c080d90bf2036c34f80e102fe18cc0c185b102fa19a40b982b1081e042424086a0821308341d1825104ea04240af815d02b20a9426684e306f5042613a83c906aa08341d182510a3a10040ad8157096e153c0a084ca81b7038406c81810bf205fc0c185b102fa19a4151810901b6093c12686890d1e0c34212869d0c360d541f181810bf205fc319817d0cd205cc22c84570d361a841e2839f1359038615186aa81b70364136810901c206042fc817f0c66060c2d8817d0cd20a8c0b982a50a2e138c2be80db0d12012c24681190d35036e06c826d021203840c185b105460c3406d83550d3909b60be866902fe0a3c0a3410982fe0364319817d0cd209c413a868f08ae1a8206dc1810bf205fc319817d0cd205cc152851709c615f408c869b078a0e7c06d851d02b2042208cc4550d420f2423f40e1830616c4105820d0d120c3434e40d98546060c0be817306a20a2c08c826d0b4603641fe83f9073e0e841d186790ce619fc070828d057e147c105820d0ca2109c33e42bf82fa093422c8656851b05f42c2845508d903860be817f06f903660be828b023205fc06c8651028e0d44127818302fa04642d1820b009609b40b98415056e123c14680e1054a050426680c106aa0afa06cc17d051604641a882a3058e0364128824d0cfe195c186867d02fa05fc08c84250c36060c2d1835504da104c15a817308ae11c41ac868108321da423f85810b0615a425a8485136903660be817f01b20df61468147884a186a085c2b1081e120206cc28b0232060c0be85a3082a0adc06c820d057d0366145811902fa036432b83510306168c0b982c704da146427082a5099a0ccc279851f0a8e161408e847708b619e41e2804681b305cc1458119058e09b428c84e106a203640a3810a808f036c085855106fa011c50e4477851609b408c82a302fa0d64236c47f0d01109e20a82b7084e1132199c04d06a6042c0a080c0858f05f424a84930cfa0c3433f414782fa0a2c08c8415056e051c24a82bf889619f20a3c28b02fa04641a881830b46047402384970a52013433980d904da0a8c0b9817f0a3e0a942a384f30aa218fc0a38679057e0b1c3aa4147882a103c1e2814700f60ccc15d837c81c3012c10580e102150a2e20782b102fe0a2c24086448517) (q (ReplayFast.packedGroup 6 0x5fc09a451385d21a0a184c1830302009c1828064828b01cc2a4411b8afa1cdc11d873e820f02042bf4091801e004c0088090820310240c1817d082a157a07ec071140503e6314805081771d74227875a8123060c0bf86cf093a1be2040c587030605fc3a380bb0db6127439580f90dd601dc04087450672024404a831d137a14fc380801d092d024636d802300561aec048874281f3020408340bb81a6161c0c1817d01761bac31d8145020d02ee05d85870e8e0edc15a817d055a060418480fc817702040c0817d0b0e03e439b803f01f60e1c0c1863b0dd6162c390874700e6102420a8745068e0ce408d80bb0d76180c3958019131d03e62c3858b0e421d1c2048415033e05143a281070dd60d1c19c811b01761aec080872b003203e208dc18302fa05fc2ca859f023616fa083c409082a0d1408340f98b0e067c0a28745055a01cc15a817d0302125c29a8377070e090c28980f900721baa2c9c6e9003a1b9a2b5c5930ad61cf22c9c1b703761cca2c8c02103150c261c38587010210d43a240918826105416a83090121162e0be817f026d14e629c86b081fb162c07e4539801e1b3a165c2cb06e904060c1817d030200cc012853901f6018c119838703a604022c7c3370845162e121803f01f5162617b82d08b0f114c22887688b0b004400b86ac8b071b0408287068653102420a834702fa15cc194869501d219da2c0c1c7035915fe38884510e3115f611b823f0e95040615a8183056e06040da81d9020214322b9c57d0eae15cc3ac457d86720cf43af411782fa045c32c4573866e0cec3784107830605f4083457185761054207832a8ad706fc0dd87288ad310240c1817d082a00ec2afc3450161154605780b5007a0d12238ca8d08e1153e2388a3f075a0dca2a5c1b1042206ca2a3ca930a4e12022a2c21d019d150e0c784628a7300cc07c453785560912299c1ef03c514c60f481cd0331149e1c18374851b094c146452593c206ec4d0824e8a3b0c04217421586b6085228dc3cd077d05760fe815c89fb102c1cc415d838205720b7c0af02de02ca0d5c03b035505760f484fc80a7007c25c81b702ba014a1d8c00906e600141e9425f88c611741d8825f08e10396082801101c914661c2837287a70f4c168451780e60c8418c43d385a627441ba43a585a20b3c1d283d28a0f0bec51b842a889700d422544e58052139221ac0770869057e003815e841f00d41074419802229da159c4f50831032e15980ca87f7006c1fd4505804e152a02bc05706f90d961b28a3a89ff01d441d44fd832e2a3c0cc44fb83a600940cd444b9502180c0e28a5903d2112a272c19b033a070c0f9417582ea05e4078421f86c2087a225c1590571087e10f844a87ef006c1fb448f80ee01bc3f4447f93160fa2142c40d050911d610e80cc87df0fbc244424f803e11fa090c4a9132d03d608280f280d3048412781d301ea01a20ffc07703fd10de19087d0854711d446f421b843612dc24f821b8436008424782a308a2114c06a821b0042123c46242a381aa10da0c4c2a303111296294853f09c904ae03a81550256129227cc4690ae5083e301820e89ef07bc0ce412183a60bfc090806882131184084845e89db0bec22544938572061c213c26903c507c613381f103c50486090843086db0ab415a8244841f2a0452881c514b206c40cd820f052e096c15c421b843613c215fc4ed0f05086e249836d0012001c15f8015084e215c435821b0f05109e15f80150926002400384f7084e086c276c4530f0d0afe249800909da0afc43444f789260db4228887e89eb1144229896689cb0c7c03c84e489e714540e3819b0e9a0662277c4ef086d124e24984f181aa10dc06a84ef88a2114c4624493803e002424982bf096d13b600482bf093d13361bd84cc89d707b4117819c89d3118c22e825f147d13962af82c0899f12ec271436d86da133c271c871089e21ca267c36d0977114c258c451110d0db625884bb06da133a270c89b09bf113c44e449591d2113c473436d81aa10641b6847d80f210de45d844f11791066499844f12690db6004801f063e261c1b68419000e110c24a82e905c60cd418b85370aba10ec21b81e508fa2a2451f845c899f12c4266c8d30997113c46a44bb896212de490844f124512ce11b89da846b08d42354495800e1252258c45308a2124c06a88c48927124c24fc453093311444ad44958582148c29284bb0a3619d2249c01f091d124622888da891f0c7c03c80090f0112362938a16891706e41ea4487847e21c2242c0d51029049e00a8126884f215c228885a86231144464412785e2287204dc31d00ea001c04d40a983ca109a04dc097013602e409f80a90622049a23fc2f114ed11ee228896488ef06fc1ea447588a223ea239c451103911b6228886088cb114443d42bf80f20afa1a1c3430682105a22dc0d511521144456445780e21efa095c4e902551156205841106560a12223c0d3112d06f603c8339053a06f221ec0d3109910d619c8980886703544294427863a27c2212c495092610720bbc17702f2038a211c9a3062d100614e83390a7e26f21ffc53f14890fe61fd87da87eb006c1fc416f87ea05ba1d9c3b303720ff628284fb07a9021e038808687f7006400b885887f3007c3e243f780e2125a1f1c3e30036005c43a43e38fee) (ReplayFast.packedGroup 6 0x53a1a5c34b003e006c00a876c86970d2c3c2800f0f910d2e00b80110ee10d1e03b8a7086870ddc194c37305ce09cc1f383cb07560272080c27702010c6e1f3835701390c2621884ed0859045e1f68116814b0a440ce819b04aa029216fc2ef08310b2e10d8984858f00b42ab8199044a06d4072841906f2144a09bc13d026e09ec5454205864a0812162c23913c10ae63518209016d0a2e14589c104090ade18f843684d704dc135813a856b0e1c52082c285630c7c53042ad863e2932149c453051f11444a6428d80ee2642144c1b704f308e40eb426b852a05c20d2c1a50aa9095e1af809c84930e4c069896b07d603ea120c277052602520c4c4430311086611f838d01e5041e1c2810684130d742a241fd855e0a9c10481e283e70d640db81bf11c107ae3cd82eb0f39077648981db85de0bc448141d9846e08e442741d787fa068a0c3c909064224720c1c3e705cd040e53e827307ce0272040c0fb02060ebc04041818072059c07d417f83d607f40f1417d87ba0a240a7414386ae0c04167413386e60b1c1bb411b870a011e1b9804707a5045e02383a4820f011c1d84101808e0a32075c04709c903a602384f281bb011c24940d7808e0d0a05ec04703e502ee0238186814f011c4e840a5808e09e2051c0470431027e02389a4813b011c20b4095808e0ae2048c0730589020612b811480970a5c05a404780960c740238081092e14fc052826b01aa162c1db80810631012e1358081008e03542c583b7092e024429f80a7013a028c13580d50b160edc0258081008e125c29f8094813b012c0408747012b0ce418d409184d603542c583b70096025416a8101000a25e2040c17d02fe02f4135404b813e012c3a2809f0096114c3ae404b830202540c18505070e041c0408409056a05f420a82ad017603ac07680dd048216640258a0701220b7a025c081056a0ab41208415056e076422680d7013a012c08b86c681bb29f40c1840902fa105431d834a817702ec04a838701ba002428c40dd812a0e1c503826b0302060c2828409082a15c406e834b14f903761358387012a041c04082b502fa0adc15681810482076406b80e9005a002c09985d701de17c205dc181012a060c282838704d60ad40be82b7007a02bc503863b017615c40ec81dd01ae1a1c07440bb81020ad40c1817d055a18ec120409f828602ec0eb80a504d603542c5809f051e14ec02380dd0de607fc3b340dd830202540c18505013e0c6c18c8335063a037404f810713f608cc08d8181012a060c28282b5056e010c53e81b1141e0dac2b281da828709ac06a8095020e060c0be81810b16027c0a182490a0a00f42c180b1066a0c6c29d828f808e128a124c095020e1c1408286bf03c3009c4b7414384d603542c5809f008e041c0a185690e7627e411b8744828709ac0c1817d007a035405781e10a91037e19c89bc81af035c06f41178d86110c36240d781ae041a074c56b0d861adc0dc86b881bf041c0be81810bb5035e06b80ef01da136206bc10702fa06042f080e90c9d0276083817d030202742f98142813b041c0be8181028603bc07685d8812300f41a5407f866e2772031c00705950136003836f05a5011e04082b5055a091403f8183008e05f404a863b01be02042098409030214141cc8573081210541a581070302045c19480ef0611011e04082b5055a0924147807f00c6002404a817f0306011c04e8409082a0604282834701ae041c0be809102aa013409b83b705621ca4397872b067210d411b830981d617b2158c01d03af1c2c229870081230a3c04a8183008e02742048415030201fc282834701ae041c0be81d7003a1bf438280910e010a3e06b8731003a1c1a026c0d7009a1c720ebc10702fa1ca4397872b01230ce411b865880c7035c0068095056a060c15b818100c60c240eb407f81ae024435b801d0d61011e03f800d0812103c06f828f056207740238571077d0ac6204818302fa10542a840df8b26035e2af807f80fe035c06f801700321be206fc0d70b2a1b5206bc0d70b0a14e206bc0950306060418281d300d501fe04a8081082610240c181810562037c06b8017001e1ac42828399002e003c3588181012a060c2828705020e0db403f838d0e1101fe00b800f0d62180c04082b5055a09240c1817f0c5a01fc2d7436d820e060c0be817f030203bc2e4807f0b19035e06b86e1030202540c185050d5a004436740d78d9e0ac400886ad0c061b6416a81070102104c20482b502fe0ab40c082490dca0e641c6823f0c5a035c2f740df8562037c04a83850d05037e158836d01be0e1404a40df820e020415a817d02fe0ab436780110d5a180c36c86db048208dc30480df0cb50db60838413030605f40bf8415002e003c1b68597061e180c380857f0df9165e04a818303021414358436d81020db2158c2b10032165600e86ce85630ad415882b7055a1b5c00b86f88b0f041450d84d501c501ee012807a8aff08dc304807f0b3115f61dc899282570ee40954095814a09ac0be817f012a02f604f857c812b02f42c3857f001a0254345457f84d602f42bf831f0e92114c3b2458784d602f400d83210aff128c29d831902fa05fc1db857d81aa04da2b8c17d02fe1b72135c2ad056209ac204840f077e011a04ac18302fe15c404a455f830605fc24e454982fa)))) (q (q (ReplayFast.packedGroup 6 0x40e03c8103126102661dc809904ca04ac0ff80791146040e14e821b05f902661dc829d03fe160a047c08f051e243a047c3b9011e099409581ff113d023e0ff890a805f09bc02180d5001601040e481030726072c2af82fb0a0e2a0c19a846f011e0edc017828d07762062017c0410132035402180410392002c13781030726072c2af82fb0a0e2a0c19a835b06620d74237842f011e06d41db836b029200bc280853d04c6211422788468293169c41a409981aa010c0e4800b04de040c1c981cb0abe0bec2838a83066a11bc04783b7051900be2c88989044a07942318119013200ba047c04301aa002c1ba826b005e023c0a48095136e08040f1455f813a157c01745078086141a1ddc44f102d0e96476844f11d50ad615a83bb0749169e22788328b4b114442545a388a611444b045a188a61144452459f88a6167622889008a4f03541dd8526813f027c503459b8fe6113c3f845998f52113c3d34597921a1656227890e83eb010c50a809f941e0e4c0fa8331013d157e06a840302960eec135434186822842183c0110f1d0a162af8285060d164e03c84ee8a630cdc522853105ad163e48e821b1209035e1c980d687af06941eb81508b1b01cc190878080b3059c02c40a992e202a4513458b88ca21a228bc4970a7e0c8428b8a19144d162603b806f0fe904f654a813c8b0f0c742c2ca010495160e252892c8aff00ac08d44f3866e13ca2b9c1b9095312a44bb436f836e0dba22bc4510ff10f0603c807508ad0c36010830c83cf0f0451341898032079c0c4457180e61f5a298c31d05d20b3a28dc385142513e628c84f91365014e176833300a614aa1bec07307fd0d3619b817a84ab00ec09189e5040609541be824505320d340fb450981ee05ac539442385d20c7421144f9870e0edc4c14215807626520e5c1cb149e0bfc2d08215085d036e19b80da89e7270c16b83790a5e0dd429d8a0880af18ec1018123043a015c0054479866e275206bc09d05f6035a1fec44307f90be619b82f887ff125c1ff436f895625cc285850886db0e1403180d9059a0f9428d42f785ee041c1c2836f141e11e416642f3870a14644d9838106d90b8e17182f2865301cc28242e5863e037a06bc03d01ae0b92020c041072e25ac069832889b7086c25782fc831714c427c818a89130de44e242f5804e046a179c1070ad2289417a831b05cd0b8e1c9838f070a0e04179809c81af035c1714431886222ca0a1c38502850f3e1e783be890f086c36f42b185d60ac21eec38512f2030418e82e90b1d068e00f84f281e70ba41c380d880cf068c28584bf09b603ca032c06700c9028605083dd12aa0ce44a843dd867a0cec4a74239847208dc45041d983b2121c1ee40d7871e035a1f9c3f30911038613e80e0813f0e14512809f059915b618082cc8ad7034c4cf42cf800e0b3a2abc03913e50a0e08f84810506155a2b4c38506e1157e1af83068aa31bfc274438189d20f641e784d284af00ac1c2897902ca095c168416587020592179c2f305a20b3400283571421152e069839886df0bdc031421389a60dbc03140b1921e120c48540598aaa1d3c058821300b113fe522897d12d10bf629f84fe82070dcc081837684e709cc17e82e48a9300544ef8a8685fb0bf404e41f7852e0a4415582a703ee078a0e0c1c103860252075c1c1038603ac117809481e7106408282e9145e03ca2a2c025033114e603c80770f7514de22787fa8207010c081418b831627ac4ff4531837e0bbc53a89fe887f01dc21f451388a2200a284c221034510d601e86fa879714644d98387076e10d2128c33902f7125c29f898f070e094209fc31d004225c41e5841303ca0af409f817b01720262120c03b0481141625184970a7613fe2948a3082df0aac0b744fb866e278a279c2eb0a5913b603880170aa513961748a2885eb0bd41c782e482df08740b7437d83660e8c29b837c89b301e427f443188a222fa215c20101290f2e50d84d501c9087e218821f08550eb622f8463075a29221e4c01307910eae1e689cf077d040e1e583ab02050ae60e38a64824f01cc1908126831706fc009818a854300e415c41eb802a0a820edc1db03d5040e021810284930104124409180360242269c38514410606068818089270a4438b447987ce146a23ac0250a61083e012820e86cf09f4549431b879a0c6a030c36700c211d20bdc01f020a05ea01bc037004a002a226c1e70ad911061f380d50a350fe600e801f07f110fe19c852c81df1ef401d87de81db170c07780ed0b810c163418230856b0e941de809c84bb0f941cc840b077d04e601189848157002400a82ed092e154c29482b4811b0cec055834680d726fc505830500f613ec0e9808d00d6097409c443785da0cdc296441785d6285a20ac11908bd104e0088586881f010c0d744098472068a1fec33d14a607ec2848563087d045e17b811687db11e4220408583ce0c8c04243dd83b221321e9c3d909010ec601680e8875f00141f383eb016d09062a581b304b609021d2c37706ea0e4c1c0809c86df0d7c1974143805a162208bc2e505c6050c08b427b81a61462031c385059a018c168417b8c52013a0a8c1a513ae09ec0a84179807226520bbc17902f600440bb804f095a134a1b6c3e5077d0d6653d82dc857f007c00a82be829f0a94066c0cd081a) (q (ReplayFast.packedGroup 6 0x224c3cf8869124608fc1e840b1806e00bc01e82730222137c11f80b1065a049c09c83210bd61a4c082886f090621ca09cc7ef0fe60f443e340b190ca1e6c05883c68217026400a802f0682091c033808b006e042c0c48892821700bc00a80990682091c033808b006e042c09c8899112e22543c482b703fe06ec178848c82730afc09c8925037e1faa09cc23f057e04e451e80d7037e1dba09cc86d0a4a1e8a085c89110ca1f9c3cd8907047e01cc0854037805e00f401b8025031a10d42c7832d08ea112409c8487116e1fb41f18079030e1e0209cc8911212242c483823f147a110c348408b90be237c46e87df003e01cc04587950f22125c29d8529051a238a045c025090e238a033c02f007a0ae401489c703de163c1ac8199057e06d404580670596225c45b809f80f212a2033c89110ca1e6c11f80668117237416588e2802b026400a809f0132005404587f1005e234c01e892100321632045c099002a022c04fc09f1219022e04c801510e224cc469808b11ce226c09c87a7039624a449081f3063e24ba0f9c01d005e00f43c0807905ed072e178824f097e15641cf892e827300bc09c821b125d022e00a8099005e00f410189e507da0e8c49781f5048a022c486410b8af6142c4f040d78a92278200ac36b002a027e0fa82e2802b00bc04c80d70216027c00a803d0396233446887d9063e07ca0e5c099024e06dc22782fd00e61fca04fc02f0216146c04f8099007a16540e5831f089e1fcc0f9c0730f01072e2278930837f086c194410b82160daa0c4c23f10d21e7c48285251235042e06b80990216137c04c80d7099608fc04c802f007a049c0db844f00ce21ca093c44f0f51042e017851b02720354277845500f2042c17f8127112e086c4484127824e086c1ef88d10ae62492093c8cd07c215cc48340d7813200bc06b81bf024e1f7c184879511be026447188c711ca01cc19181cb03ea23840f9818883970264017803d0f0223720dfc099005e06fc0e588df03ea0fb20e5c1bf005e026446f844f039506fe06b8099005e0c1c10381f500560fb4470843511ca231c471879509de06fc130855b09ca285a103c02f0132113c24a81cb807a080c4f283a3121e24c4122808b85960a9c4db82070116078a093c03d03ed035e0178099007a035c0fb849481af00bc28d80990272035422a810b05fe0fb4471821b11b9026622881cb04d6114c017803d024e01a401b829312b62594154821b0132035c4e382fa824f0b8c229819f005e00f41c9812702df0ae401481ef033205bc0ce439388a60094149848712c90d6601281ef01860d6217dc0790ae109ae228826b03ea0bec229895b08a607d4149896501ae164c04c426b8b42072c228826a824f049c149426b88a6168c46d83b3110d072e01781cb0682167a0e5c5a107e6167c017803d03ee07d422881cb08a60a4c06b826b12b6236c1c9807911890fce01783ed0b3d07de10189e5074607dc12243ef805213da1f6c255068300f4101812313ca083c1d18245136e0a6429980b7041202ba17bc0d7117507d6017803d04e60d040fa82f687a3120c1e3c1050be90b9e1f783f305cd0f0e00d851682df05bc51a43bb83ca0b1a0e6c1cd0a89035e06a802f007a035a093c95b12c2202409387b8868300f41a0439392b61ee4443822b027e1e021c0c5a109c100be017838107250e9624c89228727256c2298920871f01bc3ff4381805e0dae227845112450d6e13887fe86a3127c25b434788a620f2007c00f0022005c3b7400f8f06003c3e34307860e1e0c0098856860f0074183434388a20bee17d8021078d0bee1e188d6857f0afc3cd801110c90aa615f87ad002221e2135c30d0551028e22987e4813f0fec1fc826b0f91005604f8021002a1e3a04fc8cd00261e6a017c02f05f6027c1a180a3068e243c00f8872868f0034227890d003e121c4364343813e0bec017851b06630cc422787f30036243a198c90d00361fc204fc2fb005e027c3d4801110e5027e04f82fb005e113c48680150f4d0c263ca800f0fbd0bee01782fb08a6114428d894d003e12ea17dc02f08a6027c160801505250b0622887b882430a4c2cb4041924a27843d1402f85f60d4417d802f00ee010427082b303f6048449b84970581048603b823f02410bf6227889d1262243c26d897685f70bec1a9409f813e0b8a17dc077005e01042d084f503f612ca0a1c31f028509ce2058405071e09ca160c33b0a7e159c1f68346849f06fc12742b588a2251a017c355005e0ad416082e30b2d0b0615a802f05c60a4a15cc0290df50ad603b8099056a24c4227892e856b01dc04c828f88a2114c4b2428d843628c20e4c45111d5050e53782c0822f11cc40d402f805e045c01781c902860e920e4c1c9051a026403b881a851b238c0e4c02f0b3e045e02080430572071c0d782970392091412c830880d300b408b403780d200da02cc03900b10a0e1c2838082df08440b7426f87b20a0a0c1c3e5030509ae01083f484c701cc29c41ff802a2a1a098c3d10261023603b808c83eb035415a4149802a10da06bc52706860e3c06b409f820e027a095c07902070ee44c8402f805e023e047859d11d1023e2298494805f07d401784ef0082023c0a481030b4a20b2081c079089e211404cc21b0a09023e021808f0132040c14e84a508f5) (ReplayFast.packedGroup 6 0x742298810809700bc00e802100962194025802f003a04cc02c8868809700bc1a1802f0266012c02cc33900030034000838512f2108c168404b805e0074232402f86aa01bc025808d121204cc0178059123a0ce44c88173087e0edc1c382e905d60ddc14f8924811b012c0378133005e023402c84970a7e0b941a8405980ea0164247408d82662414487808d0672264424b83b90a7e13bc0a282710fcd01be14780c708a61144017813301e601d403b806f06b613ba079c4970a7e0b944ad40c780960a4a046c0750b12016613884ee809700bc0258059104604cc414811301ee205202cc059022600ba02cc04b02660b5441084ef00ea0164296404b809600bc04680c708a604cc01384ef023601e402e8848811b0d1c025c13300960ce403b80f3011a13ba079c401037a05cc21f831d076e0e1c17482cf06ed012e017813302261144277804b12b100be079830d005e035407d80f386aa00bc0998351067201dc046c0d502f500be0178307011902ae19c82ed02850236277802f026602343bb882300f203cc055882881e7207c0a48828811b00bc09980f3053a14d429f808d067204dc09c8333121d04e614e853f026e1ea2046c08d123d03ce14e804b0a7e247c09b8934811b1e7c0468904815701741a6404b80ea012c07983b4811b0cf4199402f811a0024002802f02360c32017c08d007e04cc09c815102be13bc0178775101e203403c80aa805f08ac3be8813106220ec26c826103d614a409f802e82bf054409c808d026613bc03a800902be02ac12887ae82bf0024128893e827302340998151027213bc0af8079068d059e03c814882bf114c3bf80ab106904e60a88133011a0024277807500960ed41c38453027228b40de4151820e0232017c831005e1f0209cc7b105da2502046c453011904de19c89dc82530ee4094408d811a019e00e8066811b04cc04688110f0e215414e853500ea221419e804b076a0ccc174838701b221e2046c08d06a601dc03a8430811b04cc046877f10920fa424b896d0a7e20f4522814912d20c7441a83871449023624b853f07d2131c25585110a0213bc11583d5036a06bc0d881f90466088c228849f011a259a099c00f024f022406d411381aa2672042c145098a021202bc45300ad0226229807f801e015e228895280ab0c8449d4013801e015406d805506a2133400980d501a601fc2774013899a080c02a83510566004c0b081e1149e015a009c2b3099a01541a880130112164a03fc0790566044c03f844f0a7e21c400e8260822724dc49a88730226227206dc9190133113c48b40578132113c494890d00ae1fc204cc92b0fe6243c02bc32101b5004e02b844f0f4e004c04c84f91219015e3d4801309f21ea404c890e80ab0d44007837b00ae0354277807908a2114c27a80550976254c4b08337003a068c02e829280cf004c3c34057801e015402b806704a90156007845108a6254c1a884f5066e080c52780550f720a4c058896480af00ec12a80570a122792017c2ed005d02de19b876a813f059c09a40898076002c10183a313ca003c03380b70416022202ac1230406003c01d838500aa027c1b681f704ea10a401582a708ba0f4c4bc40c5818a0b72089c01d08f1044619b81448033006400e87cc816f04440b380b6822300ec0d98275053202de01d80b7015e08240d7410d84fa0eb2011c0c30046044a07ac4a701e9042e1178462818f035417a4089840607c401d815f02fe05a41d18094808301043a74081870a161c4bc406780ce059c04489e702ce02041f3863b018e0d1207ec31f06f903ee006811a81ef01e419b805f02f5027e101810701a626640bc80890a3203dc0d940898072080c15081ae80cf059c2aa89e90c760d740448345077a069202ac0d5013e019c10a805481630c7c1cd40ad802e217204fc215007607da02ac20300aa279c0b386a3075e283204cc2ed09e5022e1bb8375070e1222040c3d706e901a61b1831b0aad019e01d86fa80bf01e402ec4970a6a14fc298405b800e0f7202cc0f3131d015606883d702ce04dc0a882cd081a0c4c02c404b867a0e82020ca470aad00f613381e2806f01dc03987bc805f006c4bd400f806e00bc0078397007a034c020805512d60dcc09986ef05c205ac124856b021a017c025824280ab059c2aa818113b2043402a8243052e1a8a020c00f072e297c53e80d3005e00f4005805d00b6103c05680fa806f003c0698397005e00f44b5837303061bbc0b38080802b0504209400f805e00f404c8015068200dc44d893310e22484020890d00d2146c016892902de1e9c00784350fe222ec17d8067125d01060178871003e01043f88073092e14fc294828d125d010601482cb125d00de00a802f068200f404c803700d2146c016816f086a002c0458041113222543c487cf109a222422381bb01fa110c285855913c2119c20e4041805e00b421a800f007a01a402087e912361e7c21881bb00e212a2020c23f005e00b421a800f007a01a4093809f00e612ac1f484a30006142c25684c309a22784020886b116a0c8c16381e51335027e3f587d50376027a045c00f10be223447288df0fbe23843ca88a911c601cc033c2610646110c1f480030ac210ec25684d1077500de01780150682091c01e809900ce022c01b810b04e6044417380b1123e))) (q (q (ReplayFast.packedGroup 6 0xb3411e8411070a006429a824b00de013606a83ab009901be1c280190a6a092c037804500ce003c1b9838705b20b6c17482cd06da2814018882106de01441a9406f808a00041c2806f01160e1c05a408b870a003c06c85190ad2288c06a83cd06be044a037c4bb070a01140588535036e0a240eb806f046e27fc452838704f50066281801901160b0401984af0a0606dc2048809089a2592045c503003200cc05c87730f6e022c3d840b98a061fcc226893081630004058888112c2236414487b4816312bc05880d306e60e1c1608001058a062c46d40b58f5224ac0c588d48163000405887870f260ecc3c540b1895e140c00089e1046e214423b888a8033000417a80d5070a282c00c84970162215445388bd09162302058c07100f21ffa056c8f710c613b43f24023804e0b441818979063a041c12b82a300f202b4011853f062e0c6406f8335076e045c1b883f113dd02b600780ac80470ba4007886304c2298400e81170046232a057c071002e128c29d8a45054500560388014815b114447a40598276016409a40ab815623bc19d88f281570cf419c88f88153071c4888514813f070c12d8196812f0cdc095408b80e60122041c38d047603d2040c74f152227da037c92b05122582034c02913a603ac056406182820182017c1c5089600940cd802f04a6080c0d54065838608b40cb406180e2000c09284c102a6020c05c80ae80b7220c46181411009014603b838e809706e40db87b48093016c27c4047830a00e6009808e80670004266403187ca02741cc80690ad9006600c804a800300042c58031000212ea018c00110da00cc023800f0002219c0188061007207bc03d403990ca0c7c3c182bf01560a2c405838d00722132018c00110ce219418f886b0562202c01880390f06076406b4047800200cc4328331008e003c43340478f8e21b407e886e8067003c03080470002219c028802d02360e140198433087a0b443c18079071a0ba404086490aa61374024821880a30144023406190e20006007800106a101460148979070a017413782d10286126c22e400180a2015c0004051800202a4028806100ca07bc03d8a5d036a114422982a900de01dc23f81fb12cd01be41a8849108e1dfc19b80b080cb02a4000805100c229740da845300ca01dc19c806f003e068c23f81fb12bd01be4a2894b07fa2522032c83510862124037884680c300a40f78a5d07de08bc08d838501aa0b4403082dc80a302a452e83ef045e00040f78451150a0194045805101ba114c27a829309de059c3dc4051817614cc0f780290556087450f80bd012e052c0968050811702a41f7822f00ca29740148979070a017413786ff05a101ae238845c8047030c014814314c6008c0e9803112f20e14137810b0a860b7202ec11b12f20e140b280d5064e044c16840018002036a028c32b06ae02d2000c0a907de08bc028806510420fbc1178065150a04dc0f7807b14ba06d40148001003e017403b801f08fe068c0fd892680bb20941568826800304fc02e808b000201aa045c90912160ff4483405d827e207c414811b00020172032c475150a07bc06e835880a302a41f7822f033e019400f808b00a2208404f82ed066610fc2958147104d027e3d187a50eee0c7c03b83fe80a329740da83ef045e2a140f78029013e0b7405c80cb05da014407c84ad00f2148c2bc88b681971e8c3d2878d063e01e41ff408b857629741f781ef005228d4108821d0196127404b82dd026204b418e83db01aa0ddc195838701160d5c0ad80b504d9019652e81b507de08bc54281ef0052067c03281cf012a04bc093801100d604fe03b8079103e121408d406b88fe01ac0fc8426824f1e6c09381070df504be1f7822f150a00a404f8127002211f4035c497010201ac48741278f361e943c681450235019652e81b507de08bc0f78029146a0874065849d05ba04bc08d890912161e6c48381dd05f1008e01c8022806300a401c8a63018600c422a828500c902a60548126810f0c9404340a986a204fc02380a907c6144c03982b506420ffc2288962815302a400b813f00e60c8c1ff84f4815304fc0a4801f0152114417d831f07fe2012054c0d50a0a01dc229831f100e1f0c19b818d0151052609f804708ad04fe023859b00e60cc409f818707fe24b209fc0470b3604fc0398331147a0ffc45c857d126904fe1988073147a0ffc09f890a828b01e402d40818a7e14d40168080808f00b41c28046828707445194087802e021a094c265025102a61cd877280d7242c05488b0808f003c16882d3008e273c1af823d01a60cbc27e83708073034c01c89c6806701ac03d89bf0066034c4f640558646015209fc0d50a0902b601480ac818b14dc3fe40bd805202f406280948273053c16e40a185b20b6c05082eb13fe1de406887aa826f025405e81cc82270c3c081c405074e0efc2b440fb805a046a07bc45308a22022020c04106c6155a079c44906920da2068c339067624f2065c1e9033208440f140c78782098c218406f85d60be200dc01b06420fdc0f3853f00dd02b605e819881530cdc081409f94ba07bc0e780dc804700c4011408d81a2027a034c41100d100be065802e8027004c0174021804202a2037c3b7062901661f58170805f00bc266404b815a1f72017c02f003a012c405804b005e) (ReplayFast.packedGroup 6 0xa4408681c0805f006c04781c3150a048c0634027819a0b7200dc08f005e006c0348201084d006e00d808f005e009c01b807300ee1f0c22980ee8037023c01780270036011a013c15d0076080c013809f01b900be047815d03de00bc024803b040602040188195032206ac0ac824504b20422024c1ef008f011c01bc03700a220f2023c07300ee1f0c01bc453091e00dc411404586420cdc27f8091070e0de4008400180020162020c00101f500f6000813c806300042a6402b80020d32011c001078500860008546803f00042a7401b8002271a00cc00102c1005600080fe802300041b9400b80020dd2004c0010015001e000837f08c20ea41b94003832207b40ac80948003000c00084cd01aa13bc1a88007001e002400e82b301b600ac1308535000e025c27d89368013138c003c00300660224278802b0006114c25d801d006208ac11b83c908a21ee4159895b00da0cdc03c8353003614b41ff80f7057a0082001c1330006006400f84f1004611440248009000e004c074895d0f66004400a8841053a0cf44ab85350666017c4a140158022002400380e9040600540ce83ef03ca2584400826500c100561018009000e03a401580e7044a0054400853309260902011c0230092114422987b8804700ac17780830026041401e81b505be008c25e84bf097201d403c84d51356143c2ac852b0842107c21289ff05ae0d3c1c580410712089c114822108d603c40ba856f0aee055c2a0851f088a0cfa020c011005604140bb80e501c60f1408e839d096a088c2ba8234807b001c53f800902ba05644e98094803f000c258845300050066001846d0006011c00c83110266007c22d82a3007a010405180790946139c130853f025223f408888fe808301e401584a309ce26c406a81ef06b2045c0aa809b080100f62298798803f005c00f81c88033005c023813301aa006402284cd007a1f4c45582ed002200ac0828007040a0c94291852903d612b426b8419009e06d403e819b044a038a01ec2ed007a012c3f1801100822872025c02b000e01c400a8a390045011609984cd08b607bc176802b000e06640da8023007b01e415140198392000e023813301aa000c42f88a9118e00f43ca801111d20064472403d807a238c06a88a910be007c0258529009a0114470404d91c6074c03d8a5d03ca021c3ef404b90be007c06a88a907ee0a743ef8359022d01162648041863e0a8a01ec01711b9000e0098003041e0102001c0170012001c00980e90056003c02284970a6a012400189070f420bb405f8928800700ac24b85350092000c00981db017e24bc486803d126501261078012808b13c403c84b68083005c15f403d88860bac003852109421574161841708360de40da8469033211740f28438806300c400b82928063005c2cb402b81a60e02013c1ed0079008e20c80110c51006604b82a2802f0e14083800f002e008c06c85190ad2288c16480d301aa0f340238103099a009c1378019075611742148a5c8047008c00b8385006200ac201840707ca018c02384cd04de0cbc2a88a5c80630e9c1c8804506d900ae011802b002e003c1cc8257013a034c4cc8357136603ec1d580410026133408b82a3079602ac3f088f1010a1e5a015c00f0816152c5024023802e0e142b28038802f00040cf8017070a041c00784cd009a034c4cc89b306e615fc1c3839500ba00c41b683bf0046012417483010626058c23182d9046214bc29a82af0056158c25780cf0166114c0fc81a1036e1e9c3d280b70f3d0126007804b002d00c60cf804d00ba0e14069837307220e544d989990002003c293809d00620c041668361043e147423781d5042e0abc024830508c501761c280d306e60e542bf89b309d20464011854706ce0a1c04681fc809b005c007804b070a067c00c8a0b008a0004266801706da13bc1748453060e013402e8921012e24ca02ec649071a06dc106879e809b226404b88928097114c04c4019808a0e14083800f05e60db40038979003215a4220804d00ba0a6c12f811f00932a4c1b381fc80330db4179800712f20d7c1c2800f09d20a0c1d3817d0902006408f830f04fa024c0fe4045870a003c06a8527023626cc1b983e5073210441d38611059900ae13f827703f9008e1b68019079e134a00cc0a707b2084a00bc0170032005c1c28107001e001c06089790046004c013c35f0762274c1878a59023e01aa011c385018203542058102803303ec00940178032003c47b801701a615fc3f282a300e6012447f401780320a8c00c800f11ee0e1400b8007005626cc1b987e5076e0e1c039898311fd005e00c8863002e1e64008800f11ee223c1c2811b05a2035417488af04c214d405f8900802f0064431800f11ee0e1401382f512f20b4447480d5063a0ba445780230fca02b400b8071070e125c2b4853f015e280447c4019801e006448c807f00330e94022801900ce012c01382f512f2035418e84ef00f201bc00e84b110e501be1c283e9092e25b429f858480971e1c02587b904f21ea2033c019070a282c3dc84510f51011600088d50002124200cc001099a01141c2810700ce06dc00c802b0df615fc4bc82d109de034c18e82e900de0e1c2b483b7049a21f44ad8289124501be286855300f208e44914019870a006429a824b009a0dcc1c382d905d2)) (q (ReplayFast.packedGroup 4 0xe0198001811e001c01a8003000200e40ae89d3000a002c04a8269001207bc09c4009811e00e40ae800113a6002c04a8201000e00d40018005001209a402182950082160401f810f029a004c224834b07d225b401b400b800213ac01c400982020292002c08f0072057400089d3001207b404a800703be07bc01a803f0086000c009800d033606b414c803d0082002c1a5845900221124002401194860d94216400d838e063c00f81088013001c0008039011e06640d481e2800f0004004400580360d4401582b280070004018808e8003000c003800080070044002808f0072057400140078022023c01c815d151e08bc21540018072023c00880050152007c0088039004a001c08a808f02ba00140548449032e003c0168029001a004c20a846108be0e0c01080e1054e078c10181a70046027400a8001092e006c0b68535005d00561ca80148023001401c8011032a009a01bc01b005f02841c080ed071a016c01583508037003c1a8801b0189009e01c808f038624441d14011811e019401c400b801609740084023865a032418580f28037003c1a4832d00aa008c417893d1276034435289388027023c009801b011e0574017844b006e07bc01483ef00620a941408026806f023c00d80c70076080c0188515024606440c981e313ca) (ReplayFast.packedGroup 2 0x2e0acc007800501b60d442678003003a00041aa80770055000609080030002001c267833700a600142cc80190b35001e0398044800b003c267800300020d44090845108a6001402b833700a61ee2002c01d000a01dc039845108a6212c00c80f6800b1144229802b12a5)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15630 : (runProg 6 (evenMask 217) (s15630,get4 s15630 0) p15630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h57 h69 h74 h85 h89 h105 h117 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u118 := (R u117 (R u113 (R u85 Z2714 85) 113) 117)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u101 := (R u117 (R u113 (R u85 Z2726 85) 113) 117)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s15630 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z7025 u123 123),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u85 Z1185 85),(R u48 Z2471 48),Z5016⟩,⟨⟨Z262,(R (R Z7282 u74 74) u125 125),Z262,Z262⟩,(R u96 Z1557 96),(R (R Z3208 u118 118) u125 125),Z5305⟩,⟨⟨Z563,(R (R Z7632 u123 123) u125 125),Z563,Z563⟩,Z1856,Z3495,(R (R Z6190 u74 74) u89 89)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u105 Z2167 105),Z3877,(R Z6750 u74 74)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7119 u89 89),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u57 Z1258 57),(R (R Z2652 u50 50) u51 51),Z5083⟩,⟨⟨Z303,(R (R Z7375 u101 101) u123 123),Z303,Z303⟩,(R u32 Z1629 32),Z3319,Z5745⟩,⟨⟨Z628,(R (R (R Z7710 u89 89) u101 101) u123 123),Z628,Z628⟩,Z1931,Z3632,(R Z6306 u89 89)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u48 Z2260 48),Z4778,(R Z6833 u89 89)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7161 u123 123),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1407 u89 89),(R (R Z2813 u51 51) u53 53),Z5183⟩,⟨⟨Z379,(R Z7478 u125 125),Z379,Z379⟩,(R (R Z1735 u33 33) u50 50),Z3372,(R Z5998 u101 101)⟩,⟨⟨Z676,(R (R Z7747 u101 101) u125 125),Z676,Z676⟩,Z2010,Z3680,(R Z6446 u125 125)⟩,⟨Z1016,(R u48 Z2351 48),Z4904,(R Z6897 u119 119)⟩⟩,⟨⟨⟨Z186,(R (R Z7225 u74 74) u123 123),Z186,Z186⟩,(R u96 Z1456 96),(R u122 (R (R Z2996 u114 114) u121 121) 122),Z5259⟩,⟨⟨Z478,(R Z7582 u89 89),Z478,Z478⟩,(R Z1813 u97 97),Z3434,Z6066⟩,⟨⟨Z741,(R (R Z7842 u123 123) u125 125),Z741,Z741⟩,(R u112 Z2070 112),Z3817,(R (R Z6626 u101 101) u125 125)⟩,⟨(R u117 (R u85 Z1083 85) 117),(R u48 Z2405 48),Z4946,Z6962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7036 u123 123) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1199 u119 119),(R u112 Z2476 112),Z5061⟩,⟨⟨Z284,(R Z7296 u89 89),Z284,Z284⟩,(R u96 Z1561 96),(R (R (R Z3258 u119 119) u123 123) u125 125),Z5368⟩,⟨⟨Z588,(R (R Z7692 u89 89) u118 118),Z588,Z588⟩,Z1866,Z3501,(R (R Z6226 u74 74) u123 123)⟩,⟨(R (R Z906 u17 17) u50 50),Z2198,Z3881,(R Z6768 u89 89)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7124 u89 89) u119 119),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1313,Z2674,Z5117⟩,⟨⟨(R Z322 u3 3),(R Z7412 u89 89),(R Z322 u3 3),(R Z322 u3 3)⟩,(R u96 Z1644 96),Z3325,(R Z5887 u74 74)⟩,⟨⟨(R Z643 u9 9),(R (R Z7721 u89 89) u123 123),(R Z643 u9 9),(R Z643 u9 9)⟩,Z1968,Z3641,Z6350⟩,⟨Z968,(R u112 Z2274 112),Z4816,(R (R Z6838 u89 89) u125 125)⟩⟩,⟨⟨⟨Z155,(R (R Z7169 u119 119) u125 125),Z155,Z155⟩,(R Z1411 u123 123),(R (R Z2888 u118 118) u119 119),Z5196⟩,⟨⟨Z400,(R Z7499 u123 123),Z400,Z400⟩,Z1751,Z3385,(R Z6022 u123 123)⟩,⟨⟨Z705,(R (R Z7762 u118 118) u125 125),Z705,Z705⟩,(R (R Z2026 u101 101) u119 119),Z3756,(R (R Z6514 u89 89) u118 118)⟩,⟨Z1022,(R u48 Z2364 48),Z4915,(R Z6907 u74 74)⟩⟩,⟨⟨⟨Z191,(R (R (R Z7240 u74 74) u89 89) u101 101),Z191,Z191⟩,(R u85 Z1506 85),Z3052,Z5263⟩,⟨⟨Z518,(R (R Z7587 u89 89) u125 125),Z518,Z518⟩,Z1818,Z3446,Z6114⟩,⟨Z764,Z2079,Z3829,(R (R Z6710 u123 123) u125 125)⟩,⟨(R u85 Z1122 85),(R u112 Z2430 112),Z4992,(R (R Z6984 u89 89) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z7052 u74 74) u125 125),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u96 Z1232 96),(R u112 Z2481 112),Z5067⟩,⟨⟨Z292,(R Z7343 u89 89),Z292,Z292⟩,(R u96 Z1599 96),(R u48 (R u32 Z3280 32) 48),Z5676⟩,⟨⟨(R Z613 u74 74),(R (R Z7697 u89 89) u101 101),(R Z613 u74 74),(R Z613 u74 74)⟩,Z1873,Z3560,(R Z6250 u89 89)⟩,⟨Z921,(R u105 Z2219 105),Z4757,Z6796⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z7133 u119 119),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1354 u74 74) u89 89),(R (R Z2678 u114 114) u115 115),Z5139⟩,⟨⟨(R Z348 u69 69),(R Z7434 u89 89),(R Z348 u69 69),(R Z348 u69 69)⟩,(R u96 Z1650 96),Z3333,(R Z5962 u74 74)⟩,⟨⟨Z654,(R (R (R Z7726 u89 89) u118 118) u125 125),Z654,Z654⟩,(R (R Z1975 u101 101) u118 118),Z3647,(R Z6370 u101 101)⟩,⟨(R (R Z986 u81 81) u115 115),(R u112 Z2285 112),Z4854,(R (R Z6862 u101 101) u125 125)⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z7187 u74 74) u125 125),(R Z164 u3 3),(R Z164 u3 3)⟩,(R u32 Z1432 32),(R u57 (R u49 Z2908 49) 57),Z5203⟩,⟨⟨(R u65 Z443 65),(R (R Z7517 u89 89) u118 118),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1762 u97 97) u114 114),Z3412,Z6038⟩,⟨⟨(R Z723 u74 74),(R Z7783 u119 119),(R Z723 u74 74),(R Z723 u74 74)⟩,(R u48 Z2045 48),Z3763,Z6534⟩,⟨Z1029,(R u112 Z2378 112),Z4927,(R Z6927 u118 118)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R (R Z7246 u74 74) u89 89) u123 123),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u32 Z1531 32),(R Z3103 u123 123),Z5267⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z7600 u118 118),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,Z1834,Z3455,Z6134⟩,⟨Z775,(R (R u105 (R Z2130 u97 97) 105) u121 121),Z3860,Z6721⟩,⟨(R u85 Z1129 85),(R u112 Z2434 112),Z4997,(R (R Z6990 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z7094 u125 125),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u96 Z1241 96),Z2628,Z5071⟩,⟨⟨(R Z297 u69 69),(R (R Z7349 u89 89) u119 119),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u96 Z1604 96),(R u112 (R u96 Z3306 96) 112),Z5720⟩,⟨⟨Z621,(R (R Z7704 u89 89) u125 125),Z621,Z621⟩,(R (R Z1896 u33 33) u53 53),Z3616,(R Z6286 u123 123)⟩,⟨(R (R Z932 u81 81) u114 114),(R Z2240 u123 123),Z4772,(R Z6817 u125 125)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z7146 u101 101),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1375,(R (R Z2756 u50 50) u53 53),Z5146⟩,⟨⟨Z353,(R (R Z7440 u89 89) u119 119),Z353,Z353⟩,(R u96 Z1658 96),Z3351,Z5978⟩,⟨⟨(R Z668 u69 69),Z7735,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1990,Z3663,Z6410⟩,⟨Z993,Z2315,Z4865,(R (R Z6883 u123 123) u125 125)⟩⟩,⟨⟨⟨Z180,(R Z7205 u74 74),Z180,Z180⟩,(R u96 Z1446 96),(R u122 Z2988 122),Z5250⟩,⟨⟨Z471,(R Z7556 u125 125),Z471,Z471⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3427,Z6050⟩,⟨⟨Z737,(R (R (R Z7813 u101 101) u119 119) u123 123),Z737,Z737⟩,(R u112 Z2061 112),Z3799,(R Z6586 u119 119)⟩,⟨Z1040,(R u112 Z2388 112),Z4933,(R Z6948 u89 89)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z7256 u74 74) u125 125),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u96 Z1547 96),(R u57 Z3117 57),Z5293⟩,⟨⟨Z559,(R (R Z7608 u101 101) u119 119),Z559,Z559⟩,Z1848,Z3463,(R Z6178 u74 74)⟩,⟨(R u48 (R u32 Z796 32) 48),Z2136,Z3866,Z6738⟩,⟨Z1148,(R u48 Z2461 48),Z5007,(R Z6999 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R Z7029 u118 118) u123 123),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,(R u85 Z1186 85),(R u112 Z2472 112),Z5030⟩,⟨⟨Z268,(R (R (R Z7288 u74 74) u119 119) u123 123),Z268,Z268⟩,(R u96 Z1558 96),Z3222,Z5306⟩,⟨⟨Z564,(R Z7688 u89 89),Z564,Z564⟩,Z1859,Z3496,(R Z6194 u74 74)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u122 (R u105 Z2168 105) 122),Z3878,(R (R Z6753 u74 74) u89 89)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7120 u89 89) u101 101),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1275 u9 9) u17 17),Z2671,Z5091⟩,⟨⟨Z308,(R (R Z7388 u118 118) u119 119),Z308,Z308⟩,(R u32 Z1632 32),Z3321,Z5746⟩,⟨⟨Z634,(R (R (R Z7711 u89 89) u101 101) u125 125),Z634,Z634⟩,Z1934,Z3633,Z6310⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u48 Z2261 48),Z4779,(R (R Z6834 u89 89) u118 118)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7162 u125 125),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1408 u89 89) u123 123),Z2841,Z5184⟩,⟨⟨Z380,(R (R Z7484 u119 119) u123 123),Z380,Z380⟩,(R (R Z1736 u33 33) u50 50),Z3375,Z6006⟩,⟨⟨Z693,(R Z7757 u123 123),Z693,Z693⟩,Z2021,Z3708,(R Z6494 u89 89)⟩,⟨Z1017,(R u48 Z2352 48),Z4909,(R Z6900 u125 125)⟩⟩,⟨⟨⟨Z188,(R (R Z7226 u74 74) u125 125),Z188,Z188⟩,(R u96 Z1458 96),(R u122 (R (R Z2997 u114 114) u121 121) 122),Z5260⟩,⟨⟨(R Z480 u9 9),(R (R Z7583 u89 89) u118 118),(R Z480 u9 9),(R Z480 u9 9)⟩,(R (R Z1814 u97 97) u115 115),Z3437,Z6078⟩,⟨⟨Z747,(R (R (R Z7844 u118 118) u119 119) u123 123),Z747,Z747⟩,(R u112 Z2071 112),Z3821,(R Z6670 u125 125)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u48 Z2411 48),Z4956,(R Z6966 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z7042 u74 74) u89 89),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u32 Z1218 32),(R u112 Z2477 112),Z5062⟩,⟨⟨Z285,(R Z7319 u125 125),Z285,Z285⟩,(R u32 Z1575 32),(R (R Z3260 u123 123) u125 125),Z5375⟩,⟨⟨Z591,(R (R Z7693 u89 89) u119 119),Z591,Z591⟩,Z1867,Z3505,(R (R Z6230 u74 74) u125 125)⟩,⟨(R (R Z907 u17 17) u50 50),Z2207,Z4741,(R Z6778 u125 125)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7126 u89 89) u123 123),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1315,(R (R Z2675 u114 114) u115 115),Z5128⟩,⟨⟨(R Z326 u3 3),(R Z7418 u118 118),(R Z326 u3 3),(R Z326 u3 3)⟩,(R u96 Z1645 96),Z3326,(R Z5951 u125 125)⟩,⟨⟨(R Z644 u9 9),(R (R Z7722 u89 89) u125 125),(R Z644 u9 9),(R Z644 u9 9)⟩,(R (R Z1971 u101 101) u118 118),Z3642,(R Z6358 u89 89)⟩,⟨(R Z983 u81 81),(R u112 Z2279 112),Z4828,(R Z6840 u101 101)⟩⟩,⟨⟨⟨Z158,(R (R Z7172 u123 123) u125 125),Z158,Z158⟩,(R (R Z1412 u89 89) u123 123),(R (R Z2890 u118 118) u119 119),Z5197⟩,⟨⟨Z403,(R Z7500 u125 125),Z403,Z403⟩,Z1756,Z3395,(R Z6026 u125 125)⟩,⟨⟨Z706,(R (R Z7765 u119 119) u125 125),Z706,Z706⟩,(R (R Z2027 u101 101) u119 119),Z3759,(R (R Z6526 u89 89) u123 123)⟩,⟨Z1025,(R u112 Z2375 112),Z4916,(R (R Z6912 u74 74) u118 118)⟩⟩,⟨⟨⟨Z192,(R (R Z7242 u74 74) u89 89),Z192,Z192⟩,(R (R Z1515 u89 89) u125 125),(R Z3075 u58 58),Z5264⟩,⟨⟨Z519,(R Z7595 u123 123),Z519,Z519⟩,Z1821,Z3451,(R Z6126 u89 89)⟩,⟨Z768,(R u105 Z2110 105),Z3831,(R (R Z6712 u123 123) u125 125)⟩,⟨(R u85 Z1124 85),(R u112 Z2431 112),Z4993,(R Z6986 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7064 u119 119),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u96 Z1235 96),(R u112 Z2483 112),Z5068⟩,⟨⟨(R Z294 u69 69),(R (R Z7345 u89 89) u101 101),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u96 Z1600 96),(R u48 (R u32 Z3283 32) 48),Z5679⟩,⟨⟨(R Z614 u74 74),(R Z7699 u89 89),(R Z614 u74 74),(R Z614 u74 74)⟩,(R (R Z1892 u33 33) u53 53),Z3613,Z6254⟩,⟨Z923,(R u105 Z2226 105),Z4758,(R Z6805 u125 125)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z7135 u123 123),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1360,Z2748,Z5143⟩,⟨⟨(R Z349 u69 69),(R (R Z7436 u89 89) u101 101),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u96 Z1652 96),Z3335,Z5966⟩,⟨⟨Z663,(R (R (R Z7728 u89 89) u119 119) u123 123),Z663,Z663⟩,(R Z1976 u118 118),Z3649,Z6378⟩,⟨(R (R Z988 u81 81) u115 115),(R u112 Z2286 112),Z4861,(R Z6872 u123 123)⟩⟩,⟨⟨⟨(R Z165 u3 3),(R (R Z7191 u74 74) u89 89),(R Z165 u3 3),(R Z165 u3 3)⟩,(R u96 Z1440 96),(R u57 (R u49 Z2911 49) 57),Z5236⟩,⟨⟨(R u105 (R u65 Z447 65) 105),(R (R Z7520 u89 89) u123 123),(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,(R (R Z1763 u97 97) u114 114),Z3413,Z6042⟩,⟨⟨Z724,(R (R Z7796 u123 123) u125 125),Z724,Z724⟩,(R u48 Z2048 48),Z3764,(R Z6562 u123 123)⟩,⟨Z1031,(R u112 Z2385 112),Z4929,Z6933⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z7247 u74 74) u89 89) u125 125),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u32 Z1533 32),(R u57 Z3106 57),Z5272⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z7601 u119 119),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,Z1845,Z3456,(R Z6166 u125 125)⟩,⟨Z777,(R (R u105 (R Z2133 u97 97) 105) u121 121),Z3861,(R Z6730 u125 125)⟩,⟨Z1133,(R u112 Z2435 112),Z4998,(R (R Z6991 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z7096 u89 89),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u96 Z1242 96),(R (R Z2649 u50 50) u51 51),Z5072⟩,⟨⟨(R Z298 u69 69),(R (R Z7351 u89 89) u123 123),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u96 Z1606 96),(R u112 (R u96 Z3309 96) 112),Z5733⟩,⟨⟨Z622,(R (R Z7706 u89 89) u101 101),Z622,Z622⟩,(R (R Z1897 u33 33) u53 53),Z3618,(R Z6290 u125 125)⟩,⟨(R (R Z933 u81 81) u114 114),(R u48 Z2249 48),Z4773,(R Z6829 u89 89)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7148 u101 101) u119 119),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1376,(R (R Z2757 u50 50) u53 53),Z5147⟩,⟨⟨Z354,(R (R Z7442 u89 89) u123 123),Z354,Z354⟩,Z1712,Z3352,(R Z5986 u89 89)⟩,⟨⟨(R Z669 u69 69),(R Z7736 u118 118),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1993,Z3665,Z6414⟩,⟨Z999,(R u105 Z2328 105),Z4866,Z6886⟩⟩,⟨⟨⟨Z182,(R (R Z7213 u74 74) u123 123),Z182,Z182⟩,(R u96 Z1450 96),(R u122 Z2991 122),Z5251⟩,⟨⟨Z472,(R (R Z7566 u123 123) u125 125),Z472,Z472⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z3428,(R Z6058 u89 89)⟩,⟨⟨Z738,(R (R (R Z7817 u101 101) u123 123) u125 125),Z738,Z738⟩,(R u112 Z2064 112),Z3800,(R Z6594 u123 123)⟩,⟨Z1041,(R u112 Z2389 112),Z4940,Z6949⟩⟩,⟨⟨⟨Z247,(R (R (R Z7270 u74 74) u101 101) u123 123),Z247,Z247⟩,(R u96 Z1548 96),Z3121,Z5299⟩,⟨⟨Z560,(R (R Z7610 u101 101) u123 123),Z560,Z560⟩,Z1850,Z3488,(R Z6180 u74 74)⟩,⟨(R u48 (R u32 Z797 32) 48),(R (R Z2159 u41 41) u58 58),Z3868,Z6742⟩,⟨Z1167,(R u48 Z2465 48),Z5012,(R Z7007 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7032 u119 119) u123 123),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1188 85),(R u112 Z2473 112),Z5043⟩,⟨⟨Z270,(R (R (R Z7289 u74 74) u119 119) u125 125),Z270,Z270⟩,(R u96 Z1559 96),Z3228,Z5342⟩,⟨⟨Z567,(R (R Z7689 u89 89) u101 101),Z567,Z567⟩,Z1860,Z3498,(R Z6198 u74 74)⟩,⟨Z883,(R u122 (R u105 Z2170 105) 122),Z3879,(R Z6754 u74 74)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7122 u89 89),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1307,Z2672,Z5097⟩,⟨⟨Z309,(R (R Z7397 u123 123) u125 125),Z309,Z309⟩,(R u32 Z1642 32),Z3323,Z5792⟩,⟨⟨(R Z639 u9 9),(R (R Z7718 u89 89) u118 118),(R Z639 u9 9),(R Z639 u9 9)⟩,Z1943,Z3635,(R Z6330 u118 118)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u112 Z2269 112),Z4789,(R (R Z6835 u89 89) u119 119)⟩⟩,⟨⟨⟨Z141,(R (R Z7165 u118 118) u123 123),Z141,Z141⟩,(R (R Z1409 u89 89) u123 123),Z2847,Z5185⟩,⟨⟨Z382,(R (R Z7488 u123 123) u125 125),Z382,Z382⟩,(R (R Z1737 u33 33) u50 50),Z3380,(R Z6010 u118 118)⟩,⟨⟨Z695,(R Z7758 u125 125),Z695,Z695⟩,(R (R Z2024 u101 101) u119 119),Z3710,(R Z6498 u89 89)⟩,⟨Z1018,(R u48 Z2361 48),Z4910,(R Z6903 u74 74)⟩⟩,⟨⟨⟨Z189,(R (R Z7238 u74 74) u89 89),Z189,Z189⟩,Z1485,(R u57 Z3000 57),Z5261⟩,⟨⟨(R Z483 u9 9),(R (R Z7584 u89 89) u119 119),(R Z483 u9 9),(R Z483 u9 9)⟩,(R (R Z1815 u97 97) u115 115),Z3439,(R Z6094 u123 123)⟩,⟨⟨Z748,(R (R (R Z7848 u118 118) u123 123) u125 125),Z748,Z748⟩,(R u112 Z2073 112),Z3823,(R (R Z6686 u118 118) u125 125)⟩,⟨Z1095,(R u112 Z2428 112),Z4969,(R Z6970 u125 125)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7043 u74 74),Z35,Z35⟩,(R u32 Z1221 32),(R u112 Z2478 112),Z5063⟩,⟨⟨Z289,(R Z7321 u89 89),Z289,Z289⟩,(R u32 Z1576 32),(R (R Z3262 u119 119) u123 123),Z5511⟩,⟨⟨Z599,(R (R Z7695 u89 89) u123 123),Z599,Z599⟩,Z1868,Z3506,Z6234⟩,⟨(R (R Z908 u17 17) u50 50),Z2209,Z4745,(R Z6782 u89 89)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7127 u89 89) u125 125),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u122 Z1348 122),(R (R Z2676 u114 114) u115 115),Z5132⟩,⟨⟨Z346,(R Z7421 u123 123),Z346,Z346⟩,(R u96 Z1646 96),Z3327,Z5954⟩,⟨⟨Z647,(R (R (R Z7723 u89 89) u118 118) u119 119),Z647,Z647⟩,(R (R Z1973 u101 101) u118 118),Z3644,Z6362⟩,⟨(R (R Z984 u81 81) u115 115),(R u112 Z2280 112),Z4839,(R Z6847 u125 125)⟩⟩,⟨⟨⟨Z159,(R (R Z7177 u74 74) u89 89),Z159,Z159⟩,(R u32 Z1425 32),(R Z2892 u118 118),Z5198⟩,⟨⟨Z404,(R Z7512 u89 89),Z404,Z404⟩,(R (R Z1759 u97 97) u114 114),Z3397,Z6030⟩,⟨⟨(R Z718 u74 74),(R (R Z7768 u123 123) u125 125),(R Z718 u74 74),(R Z718 u74 74)⟩,(R (R Z2029 u101 101) u119 119),Z3760,(R (R Z6528 u89 89) u123 123)⟩,⟨Z1027,(R u112 Z2376 112),Z4921,(R (R Z6916 u74 74) u125 125)⟩⟩,⟨⟨⟨Z193,(R (R (R Z7243 u74 74) u89 89) u118 118),Z193,Z193⟩,(R u32 Z1522 32),(R Z3078 u58 58),Z5265⟩,⟨⟨Z522,(R Z7596 u125 125),Z522,Z522⟩,Z1822,Z3452,Z6130⟩,⟨Z771,(R u105 Z2113 105),Z3854,(R Z6714 u74 74)⟩,⟨(R u85 Z1126 85),(R u112 Z2432 112),Z4994,(R (R Z6987 u89 89) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z7071 u89 89),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u96 Z1236 96),(R u112 Z2485 112),Z5069⟩,⟨⟨(R Z295 u69 69),(R Z7347 u89 89),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u96 Z1601 96),(R u48 (R u32 Z3284 32) 48),Z5681⟩,⟨⟨(R Z617 u74 74),(R (R Z7701 u89 89) u119 119),(R Z617 u74 74),(R Z617 u74 74)⟩,(R Z1893 u33 33),Z3614,Z6270⟩,⟨Z926,(R u105 Z2228 105),Z4760,(R Z6807 u89 89)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7136 u125 125),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1363,Z2749,Z5144⟩,⟨⟨(R Z350 u69 69),(R Z7438 u89 89),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u96 Z1653 96),Z3337,Z5970⟩,⟨⟨(R Z665 u69 69),(R (R (R Z7729 u89 89) u119 119) u125 125),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1977,Z3651,(R Z6398 u125 125)⟩,⟨Z989,(R u112 Z2287 112),Z4862,(R Z6873 u125 125)⟩⟩,⟨⟨⟨Z178,(R (R Z7201 u74 74) u125 125),Z178,Z178⟩,(R u96 Z1444 96),(R u122 Z2984 122),Z5237⟩,⟨⟨(R u105 (R u65 Z450 65) 105),(R (R Z7521 u89 89) u125 125),(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,Z1765,Z3417,Z6046⟩,⟨⟨Z735,(R (R Z7804 u101 101) u119 119),Z735,Z735⟩,(R u48 Z2050 48),Z3793,(R Z6566 u125 125)⟩,⟨Z1036,(R u112 Z2386 112),Z4931,(R Z6935 u89 89)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z7252 u74 74) u118 118),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1535 32),Z3108,Z5280⟩,⟨⟨Z542,(R Z7603 u123 123),Z542,Z542⟩,Z1846,Z3460,(R Z6170 u74 74)⟩,⟨(R u48 (R u32 Z787 32) 48),(R (R u105 (R Z2134 u97 97) 105) u121 121),Z3863,(R Z6731 u74 74)⟩,⟨Z1138,(R u112 Z2436 112),Z5001,(R Z6993 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z7105 u123 123),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u96 Z1244 96),(R (R Z2650 u50 50) u51 51),Z5077⟩,⟨⟨Z300,(R (R Z7352 u89 89) u125 125),Z300,Z300⟩,(R u32 Z1627 32),(R u112 (R u96 Z3310 96) 112),Z5743⟩,⟨⟨Z626,(R (R (R Z7707 u89 89) u101 101) u118 118),Z626,Z626⟩,Z1924,Z3619,Z6294⟩,⟨(R (R Z934 u81 81) u114 114),(R u48 Z2254 48),Z4774,(R Z6830 u89 89)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7151 u101 101) u125 125),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1377,Z2795,Z5152⟩,⟨⟨Z374,(R (R Z7443 u89 89) u125 125),Z374,Z374⟩,Z1723,Z3355,Z5990⟩,⟨⟨(R Z670 u69 69),(R Z7737 u119 119),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1996,Z3668,Z6426⟩,⟨Z1001,(R u105 Z2334 105),Z4867,(R Z6890 u89 89)⟩⟩,⟨⟨⟨Z183,(R (R Z7214 u74 74) u125 125),Z183,Z183⟩,(R u96 Z1451 96),(R u122 (R (R Z2993 u114 114) u121 121) 122),Z5254⟩,⟨⟨Z475,(R Z7578 u89 89),Z475,Z475⟩,Z1796,Z3430,Z6062⟩,⟨⟨Z739,(R (R Z7838 u119 119) u123 123),Z739,Z739⟩,(R u112 Z2065 112),Z3810,(R Z6598 u125 125)⟩,⟨(R u85 Z1070 85),(R u112 Z2390 112),Z4942,(R Z6958 u125 125)⟩⟩,⟨⟨⟨Z249,(R (R (R Z7271 u74 74) u101 101) u125 125),Z249,Z249⟩,(R u96 Z1549 96),Z3158,Z5303⟩,⟨⟨Z561,(R (R Z7626 u118 118) u125 125),Z561,Z561⟩,Z1852,Z3489,(R Z6182 u74 74)⟩,⟨(R u112 (R u96 Z813 96) 112),(R Z2162 u58 58),Z3874,(R Z6744 u119 119)⟩,⟨(R u85 Z1175 85),(R u48 Z2466 48),Z5014,(R Z7008 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7033 u119 119) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1191,(R u112 Z2474 112),Z5060⟩,⟨⟨Z272,(R (R (R Z7292 u74 74) u123 123) u125 125),Z272,Z272⟩,(R u96 Z1560 96),Z3235,Z5357⟩,⟨⟨Z573,(R Z7691 u89 89),Z573,Z573⟩,Z1865,Z3500,(R (R Z6202 u74 74) u101 101)⟩,⟨Z894,Z2189,Z3880,(R (R Z6763 u74 74) u125 125)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7123 u89 89) u118 118),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1310,Z2673,Z5105⟩,⟨⟨Z314,(R Z7410 u125 125),Z314,Z314⟩,(R u96 Z1643 96),Z3324,Z5875⟩,⟨⟨(R Z640 u9 9),(R (R Z7719 u89 89) u119 119),(R Z640 u9 9),(R Z640 u9 9)⟩,Z1963,Z3639,(R Z6342 u123 123)⟩,⟨Z967,(R u112 Z2273 112),Z4790,(R (R Z6837 u89 89) u123 123)⟩⟩,⟨⟨⟨Z152,(R (R Z7166 u118 118) u125 125),Z152,Z152⟩,(R (R Z1410 u89 89) u123 123),Z2865,Z5186⟩,⟨⟨Z386,(R Z7490 u89 89),Z386,Z386⟩,Z1749,Z3384,(R Z6014 u119 119)⟩,⟨⟨Z697,(R (R Z7761 u118 118) u123 123),Z697,Z697⟩,(R Z2025 u101 101),Z3715,(R (R Z6502 u89 89) u101 101)⟩,⟨Z1019,(R u48 Z2363 48),Z4911,(R (R Z6906 u74 74) u89 89)⟩⟩,⟨⟨⟨Z190,(R (R Z7239 u74 74) u89 89),Z190,Z190⟩,(R u85 Z1500 85),(R u57 Z3003 57),Z5262⟩,⟨⟨Z512,(R (R Z7586 u89 89) u123 123),Z512,Z512⟩,(R (R Z1817 u97 97) u115 115),Z3445,(R Z6102 u74 74)⟩,⟨⟨Z761,(R (R (R Z7851 u119 119) u123 123) u125 125),Z761,Z761⟩,(R u112 Z2074 112),Z3825,(R (R Z6698 u119 119) u125 125)⟩,⟨Z1114,(R u112 Z2429 112),Z4981,(R Z6982 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7045 u74 74) u101 101),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u96 Z1229 96),(R u112 Z2480 112),Z5066⟩,⟨⟨Z290,(R Z7331 u125 125),Z290,Z290⟩,(R u32 Z1582 32),(R u48 (R u32 Z3274 32) 48),Z5603⟩,⟨⟨(R Z612 u74 74),(R (R Z7696 u89 89) u125 125),(R Z612 u74 74),(R Z612 u74 74)⟩,Z1869,Z3559,Z6238⟩,⟨Z920,(R u105 Z2217 105),Z4751,(R Z6795 u89 89)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z7128,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u122 Z1351 122),(R (R Z2677 u114 114) u115 115),Z5138⟩,⟨⟨(R Z347 u69 69),(R Z7422 u125 125),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u96 Z1649 96),Z3328,Z5958⟩,⟨⟨Z650,(R (R (R Z7725 u89 89) u118 118) u123 123),Z650,Z650⟩,(R (R Z1974 u101 101) u118 118),Z3645,Z6366⟩,⟨(R (R Z985 u81 81) u115 115),(R u112 Z2281 112),Z4843,(R (R Z6859 u101 101) u119 119)⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z7186 u74 74) u123 123),(R Z163 u3 3),(R Z163 u3 3)⟩,(R u32 Z1430 32),(R u57 (R u49 Z2904 49) 57),Z5202⟩,⟨⟨Z405,(R Z7516 u89 89),Z405,Z405⟩,(R (R Z1761 u97 97) u114 114),Z3399,(R Z6034 u74 74)⟩,⟨⟨(R Z720 u74 74),(R Z7770 u101 101),(R Z720 u74 74),(R Z720 u74 74)⟩,(R u48 Z2038 48),Z3762,(R (R Z6532 u89 89) u125 125)⟩,⟨Z1028,(R u112 Z2377 112),Z4926,(R Z6921 u89 89)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z7244 u74 74) u89 89) u119 119),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u32 Z1523 32),(R u122 Z3093 122),Z5266⟩,⟨⟨Z531,(R Z7597 u101 101),Z531,Z531⟩,Z1828,Z3454,Z6132⟩,⟨Z773,(R u105 Z2116 105),Z3858,(R Z6720 u89 89)⟩,⟨(R u85 Z1127 85),(R u112 Z2433 112),Z4996,(R (R Z6988 u89 89) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z7093 u123 123),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u96 Z1238 96),(R u112 Z2487 112),Z5070⟩,⟨⟨(R Z296 u69 69),(R (R Z7348 u89 89) u118 118),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1603 96),(R u112 (R u96 Z3300 96) 112),Z5694⟩,⟨⟨Z620,(R (R Z7703 u89 89) u123 123),Z620,Z620⟩,(R (R Z1894 u33 33) u53 53),Z3615,Z6272⟩,⟨(R (R Z931 u81 81) u114 114),(R u105 Z2230 105),Z4763,Z6809⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7139,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1374,(R (R Z2755 u50 50) u53 53),Z5145⟩,⟨⟨(R Z352 u69 69),(R (R Z7439 u89 89) u118 118),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u96 Z1655 96),Z3339,Z5974⟩,⟨⟨(R Z666 u69 69),(R (R (R Z7732 u89 89) u123 123) u125 125),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1989,Z3661,(R Z6406 u89 89)⟩,⟨Z992,Z2295,Z4863,(R (R Z6880 u119 119) u125 125)⟩⟩,⟨⟨⟨Z179,(R (R Z7204 u74 74) u89 89),Z179,Z179⟩,(R u96 Z1445 96),(R u122 Z2985 122),Z5242⟩,⟨⟨Z470,(R Z7529 u123 123),Z470,Z470⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z3420,Z6048⟩,⟨⟨Z736,(R (R Z7806 u101 101) u123 123),Z736,Z736⟩,(R u112 Z2058 112),Z3794,(R Z6570 u101 101)⟩,⟨Z1037,(R u112 Z2387 112),Z4932,(R Z6944 u123 123)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z7255 u74 74) u123 123),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u96 Z1546 96),Z3109,Z5286⟩,⟨⟨Z557,(R Z7604 u125 125),Z557,Z557⟩,Z1847,Z3462,(R Z6174 u74 74)⟩,⟨(R u48 (R u32 Z793 32) 48),(R (R u105 (R Z2135 u97 97) 105) u121 121),Z3864,(R Z6737 u89 89)⟩,⟨(R Z1147 u118 118),(R u48 Z2457 48),Z5002,(R Z6996 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z7118 u89 89),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u96 Z1245 96),(R (R Z2651 u50 50) u51 51),Z5078⟩,⟨⟨Z302,(R Z7358 u119 119),Z302,Z302⟩,(R u32 Z1628 32),Z3317,Z5744⟩,⟨⟨Z627,(R (R (R Z7708 u89 89) u101 101) u119 119),Z627,Z627⟩,Z1930,Z3620,Z6298⟩,⟨Z936,(R u48 Z2255 48),Z4776,(R (R Z6831 u89 89) u101 101)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7159 u119 119),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1380,(R (R Z2810 u51 51) u53 53),Z5160⟩,⟨⟨Z377,(R (R Z7466 u101 101) u123 123),Z377,Z377⟩,(R Z1734 u33 33),Z3357,Z5994⟩,⟨⟨Z671,(R (R Z7744 u101 101) u119 119),Z671,Z671⟩,Z2001,Z3670,(R Z6442 u123 123)⟩,⟨Z1005,(R (R Z2345 u101 101) u125 125),Z4878,(R Z6893 u101 101)⟩⟩,⟨⟨⟨Z185,(R (R Z7216 u74 74) u89 89),Z185,Z185⟩,(R u96 Z1452 96),(R u122 (R (R Z2994 u114 114) u121 121) 122),Z5258⟩,⟨⟨Z477,(R (R Z7580 u89 89) u101 101),Z477,Z477⟩,(R (R Z1812 u97 97) u115 115),Z3433,Z6064⟩,⟨⟨Z740,(R (R Z7839 u119 119) u125 125),Z740,Z740⟩,(R u112 Z2067 112),Z3813,(R (R Z6614 u101 101) u119 119)⟩,⟨(R u117 (R u85 Z1072 85) 117),(R u48 Z2404 48),Z4943,(R Z6960 u89 89)⟩⟩,⟨⟨⟨Z258,(R (R Z7281 u74 74) u123 123),Z258,Z258⟩,(R u96 Z1556 96),(R Z3181 u58 58),Z5304⟩,⟨⟨Z562,(R (R Z7629 u119 119) u125 125),Z562,Z562⟩,Z1854,Z3491,(R Z6184 u74 74)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u122 (R u105 Z2165 105) 122),Z3875,(R Z6747 u125 125)⟩,⟨(R u85 Z1177 85),(R u48 Z2467 48),Z5015,(R (R Z7015 u101 101) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15630 ok15630)
