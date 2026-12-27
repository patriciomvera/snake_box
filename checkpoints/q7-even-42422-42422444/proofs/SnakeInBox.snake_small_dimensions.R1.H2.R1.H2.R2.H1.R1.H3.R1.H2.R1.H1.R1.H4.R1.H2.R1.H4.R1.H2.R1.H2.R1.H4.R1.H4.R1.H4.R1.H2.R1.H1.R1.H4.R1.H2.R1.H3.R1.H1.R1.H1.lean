import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s32840 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 1144034165206794330) (lf 1106053) (lf 1106053)) (node (lf 819750800968704134) (lf 9150503887250951602216) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 972888033719779464) (lf 1157552656710696968) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 130307497500845) (lf 8560235080896750436360) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 42334217805837) (lf 9150512881256066826256) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637770711055) (lf 7600959373956556062766) (lf 34637770711055) (lf 34637770711055)) (node (lf 119860996235458) (lf 725164212334313492) (lf 119860996235458) (lf 119860996235458)) (node (lf 13872528070710259286072) (lf 945847186716147726) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1252047979033116695) (lf 7895918118056491204636) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 11584834534455803985946) (lf 8855355991966666555450) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 120410684874907) (lf 1157516374705487908) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293463) (lf 747682208457998362) (lf 3293463) (lf 3293463))) (node (node (lf 8117414157133615890572) (lf 9150404802561591132190) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1614019) (lf 9371909873022863589454) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 108862456643654) (lf 1925351) (lf 1925351)) (node (lf 3391821) (lf 909818392381833254) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208302727) (lf 7379400270195359711248) (lf 11208302727) (lf 11208302727)) (node (lf 92919941079177) (lf 9372062974519473537064) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710789) (lf 738678858970333196) (lf 59928551710789) (lf 59928551710789)) (node (lf 140203907735759) (lf 693631316348059660) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3154255887) (lf 7600770210677578252312) (lf 3154255887) (lf 3154255887)) (node (lf 7583703081) (lf 9150548926545760272430) (lf 7583703081) (lf 7583703081)) (node (lf 8117540287063797563540) (lf 1157554856539291668) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 69827243499579) (lf 108859839004686) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 13745439023113) (lf 7379517370382741323804) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107381) (lf 9150666026733141884986) (lf 12685107381) (lf 12685107381)) (node (lf 14832853205) (lf 90170759004196) (lf 14832853205) (lf 14832853205)) (node (lf 3473695) (lf 1044919784133427226) (lf 3473695) (lf 3473695))) (node (node (lf 999903581619609754) (lf 7822347315643144585246) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 125907571875973) (lf 9150566962934502342742) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257831) (lf 1157555960211685458) (lf 15638257831) (lf 15638257831)) (node (lf 3539297) (lf 909820591405088810) (lf 3539297) (lf 3539297)))) (node (node (node (lf 92919001325703) (lf 7379454313390888255504) (lf 92919001325703) (lf 92919001325703)) (node (lf 129205167038635) (lf 7600977387255553949740) (lf 129205167038635) (lf 129205167038635)) (node (lf 1062970472097464460) (lf 88520082243596) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 111225898279995991998988336) (lf 891789700221157388) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 82209907429036952849072140) (lf 8855256894083166552088) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1482901) (lf 9298239976024551850036) (lf 1482901) (lf 1482901)) (node (lf 118211661586583) (lf 1044923634303172630) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153061708313116862) (lf 765693308701065236) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 50029859676187) (lf 9150566931048665137180) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341879) (lf 9371909869724328706120) (lf 8523341879) (lf 8523341879)) (node (lf 8523604047) (lf 141298385207334) (lf 8523604047) (lf 8523604047)) (node (lf 3309867) (lf 765702104794087460) (lf 3309867) (lf 3309867))) (node (node (lf 160532187643941) (lf 9372026940224896368670) (lf 160532187643941) (lf 160532187643941)) (node (lf 127007486189767) (lf 9372081028500401651824) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803241) (lf 141303217045614) (lf 136905372803241) (lf 136905372803241)) (node (lf 3252619) (lf 107760327770180) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7379454317793767399558) (lf 7896026197850478526480) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130303739125925) (lf 9150666019036560490540) (lf 130303739125925) (lf 130303739125925)) (node (lf 122059683872966) (lf 141300398063630) (lf 122059683872966) (lf 122059683872966)) (node (lf 138555109966004) (lf 82471291109390) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 117110136316053) (lf 8855401009271242670104) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639543) (lf 8855401025763917086774) (lf 8120639543) (lf 8120639543)) (node (lf 16711885013) (lf 1157533966220705818) (lf 16711885013) (lf 16711885013)) (node (lf 3482023) (lf 945838393039405078) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 6862972508620426952734) (lf 1286173) (lf 1286173)) (node (lf 499769) (lf 9298122895628379537484) (lf 499769) (lf 499769)) (node (lf 761937) (lf 891820489163980868) (lf 761937) (lf 761937)) (node (lf 3178821) (lf 1062939679932645412) (lf 3178821) (lf 3178821))) (node (node (lf 1368103) (lf 9371765736944066543656) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 1157507576733286408) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941613) (lf 693629117593239560) (lf 1941613) (lf 1941613)) (lf 3539325)))) (node (node (node (node (lf 9463472261) (lf 1144052856904466556) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652230) (lf 8855364989270316662824) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1663051) (lf 88519813808136) (lf 1663051) (lf 1663051)) (node (lf 8855504637150434525356) (lf 738667307118739468) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112711552868493) (lf 9372026932528314974224) (lf 112711552868493) (lf 112711552868493)) (node (lf 131404458746027) (lf 9371846805035894243374) (lf 131404458746027) (lf 131404458746027)) (node (lf 51132995510293) (lf 747686058761961492) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712016057) (lf 909820588183601166) (lf 16712016057) (lf 16712016057))) (node (node (lf 100615582834823) (lf 9297870667660967264284) (lf 100615582834823) (lf 100615582834823)) (node (lf 12819325099) (lf 8855364999165921312826) (lf 12819325099) (lf 12819325099)) (node (lf 999920078253801626) (lf 1157532867380150308) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3473689) (lf 765696607235948570) (lf 3473689) (lf 3473689))) (node (node (lf 34636696870927) (lf 8043618172535514284062) (lf 34636696870927) (lf 34636696870927)) (node (lf 1613893) (lf 9371927887421373104206) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 945866983227408458) (lf 15906709733) (lf 15906709733)) (node (lf 3162451) (lf 1044926381203193894) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13356032135) (lf 6198817656675055681552) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 9150368781461153497132) (lf 128104447402121) (lf 128104447402121)) (node (lf 59929625468997) (lf 1157518572118163468) (lf 59929625468997) (lf 59929625468997)) (node (lf 131407143362735) (lf 738667312621846540) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 43433863553039) (lf 7379454317788934766616) (lf 43433863553039) (lf 43433863553039)) (node (lf 1491124) (lf 9150666020136072118318) (lf 1491124) (lf 1491124)) (node (lf 52232641470487) (lf 88520619147284) (lf 52232641470487) (lf 52232641470487)) (node (lf 114852675792889672121417788) (lf 111058862293006) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 84628054252200188107194376) (lf 8855274910680699322396) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685058221) (lf 9372080998813587701818) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 882796797234806822) (lf 14832804045) (lf 14832804045)) (node (lf 3309861) (lf 84670583586842) (lf 3309861) (lf 3309861))) (node (node (lf 270365) (lf 9150512888952648220702) (lf 270365) (lf 270365)) (node (lf 125908377182341) (lf 9298239994716249522262) (lf 125908377182341) (lf 125908377182341)) (node (lf 1071984270166769830) (lf 141301338030162) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3342697) (lf 8707908131370195288106) (lf 3342697) (lf 3342697)))) (node (node (node (lf 92918464454789) (lf 7379472327789397770256) (lf 92918464454789) (lf 92918464454789)) (node (lf 128655344107691) (lf 9298077842039919706156) (lf 128655344107691) (lf 128655344107691)) (node (lf 61028197556295) (lf 88520618311694) (lf 61028197556295) (lf 61028197556295)) (node (lf 140753663541484) (lf 945832895481266188) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10738606216) (lf 8043618169236979400728) (lf 10738606216) (lf 10738606216)) (node (lf 65424633159703) (lf 9371783759039157452854) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917878962077846) (lf 141297311465494) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1056889) (lf 693636813906198550) (lf 1056889) (lf 1056889))) (node (node (lf 3959676955) (lf 9372062967922403770396) (lf 3959676955) (lf 3959676955)) (node (lf 12819325111) (lf 9298239987019668127816) (lf 12819325111) (lf 12819325111)) (node (lf 14967070927) (lf 1157533967294447658) (lf 14967070927) (lf 14967070927)) (node (lf 3424565) (lf 8781541981979301953572) (lf 3424565) (lf 3424565))) (node (node (lf 125905692598437) (lf 7379481348182792060968) (lf 125905692598437) (lf 125905692598437)) (node (lf 127007083520135) (lf 141300800765985) (lf 127007083520135) (lf 127007083520135)) (node (lf 9150666052579048063144) (lf 5682227753418909384712) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3449251) (lf 945864781586907206) (lf 3449251) (lf 3449251)))) (node (node (node (lf 352269) (lf 8043618164838932889616) (lf 352269) (lf 352269)) (node (lf 846771849111306380) (lf 9372062976718496792620) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7583965263) (lf 141300800765966) (lf 7583965263) (lf 7583965263)) (node (lf 1135043460841767092) (lf 84670314397710) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 117110136283269) (lf 9298275989428408090648) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120639529) (lf 9371927874227233570870) (lf 8120639529) (lf 8120639529)) (node (lf 1794139) (lf 1157540563290570778) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 1071939182606008342) (lf 3178761) (lf 3178761))) (node (node (lf 33537051025421) (lf 8043564129339985739806) (lf 33537051025421) (lf 33537051025421)) (node (lf 96718788214909369626001440) (lf 9298140910026889052236) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827033) (lf 1157552660737228868) (lf 1827033) (lf 1827033)) (node (lf 3342661) (lf 7231889380094826070054) (lf 3342661) (lf 3342661))) (node (node (lf 161631296618535) (lf 9150422822457658785832) (lf 161631296618535) (lf 161631296618535)) (node (lf 48933166964745) (lf 747686057956655112) (lf 48933166964745) (lf 48933166964745)) (node (lf 68726792233005) (lf 8560027915313891016712) (lf 68726792233005) (lf 68726792233005)) (lf 3506559)))) (node (node (node (node (lf 10000375941) (lf 7379382255796850196496) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 9150548923247225389096) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206509478091) (lf 88520081391628) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826572574799) (lf 76973732904972) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112711552966797) (lf 6198808653873847435288) (lf 112711552966797) (lf 112711552966797)) (node (lf 130854635823274) (lf 9371864819434403758126) (lf 130854635823274) (lf 130854635823274)) (node (lf 14564368595) (lf 1157532866306408468) (lf 14564368595) (lf 14564368595)) (node (lf 8523849851) (lf 93466407550990) (lf 8523849851) (lf 8523849851))) (node (node (lf 118208171532423) (lf 8043537106642709839900) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094124077) (lf 8043744288718243676218) (lf 4094124077) (lf 4094124077)) (node (lf 6241869901) (lf 1157536165915082788) (lf 6241869901) (lf 6241869901)) (node (lf 3391773) (lf 7748524308352129875994) (lf 3391773) (lf 3391773))) (node (node (lf 52228882882575) (lf 9371783745845017919518) (lf 52228882882575) (lf 52228882882575)) (node (lf 178125984563269) (lf 9298276019115222040654) (lf 178125984563269) (lf 178125984563269)) (node (lf 1941733) (lf 1157554860163170378) (lf 1941733) (lf 1941733)) (node (lf 3359067) (lf 7748515309948968140842) (lf 3359067) (lf 3359067)))) (node (node (node (lf 40133852274697) (lf 6862900443329807499280) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044936279962468516) (lf 9371765739143089799212) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130305886871749) (lf 909815644810723340) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855513644349823500462) (lf 7453232280287582666764) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 43433863667727) (lf 7527046284777389129752) (lf 43433863667727) (lf 43433863667727)) (node (lf 1387141674337476628) (lf 9372062977818008420398) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 52232641372183) (lf 738678859641421846) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153060608667254972) (lf 127551268519950) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 6789122479188201341064) (lf 8043681221830785957916) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16980091053) (lf 9371864833728054919240) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 1157536166049300518) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 7231889378995314442276) (lf 3227943) (lf 3227943))) (node (node (lf 1319069) (lf 8855401012569777553438) (lf 1319069) (lf 1319069)) (node (lf 8412670170696942895236) (lf 9150666044325327929434) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129453998121) (lf 127554154315880) (lf 62129453998121) (lf 62129453998121)) (node (lf 3285391) (lf 1062942978735964202) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110512261111941) (lf 7600842263873569800208) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926403964965) (lf 8855364991469339918380) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028197523471) (lf 88521021014030) (lf 61028197523471) (lf 61028197523471)) (node (lf 974931) (lf 1062926485793112076) (lf 974931) (lf 974931))) (node (node (lf 46731190542357) (lf 8043681219631762702360) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639127) (lf 9371846809433940754486) (lf 12416639127) (lf 12416639127)) (node (lf 8120901705) (lf 1157515274522755098) (lf 8120901705) (lf 8120901705)) (node (lf 2105593) (lf 8781415873493153955862) (lf 2105593) (lf 2105593))) (node (node (lf 102815008792731) (lf 7379454321087469649950) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819292335) (lf 9372081006510169096264) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 1157540564364312618) (lf 17114587351) (lf 17114587351)) (node (lf 3350935) (lf 8707773020082839044132) (lf 3350935) (lf 3350935))) (node (node (lf 99517413499013) (lf 9150368779262130241576) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044231) (lf 10805583994) (lf 127008023044231) (lf 127008023044231)) (node (lf 9150666052578913616040) (lf 765686706262360072) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3187075) (lf 1044946172144058442) (lf 3187075) (lf 3187075)))) (node (node (node (lf 614415) (lf 8043681215233716191248) (lf 614415) (lf 614415)) (node (lf 1062952877763625100) (lf 7600878309163263246382) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7583965257) (lf 141302814277646) (lf 7583965257) (lf 7583965257)) (node (lf 69827109511223) (lf 909817289648668686) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 954862087250813060) (lf 6346391615862070296604) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416639129) (lf 9372062982216054931510) (lf 12416639129) (lf 12416639129)) (node (lf 67626072629275) (lf 1157554856941944858) (lf 67626072629275) (lf 67626072629275)) (node (lf 3375377) (lf 7231862351899992031258) (lf 3375377) (lf 3375377))) (node (node (lf 85837127537679366701088780) (lf 9371729702649489375262) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 2105535) (lf 9372026965513663807564) (lf 2105535) (lf 2105535)) (node (lf 2105565) (lf 141300398506052) (lf 2105565) (lf 2105565)) (node (lf 3293511) (lf 8707628905994274553894) (lf 3293511) (lf 3293511))) (node (node (lf 96218610196615) (lf 7822320299542938452008) (lf 96218610196615) (lf 96218610196615)) (node (lf 99135754527527676485861384) (lf 1157532865501102088) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132507057873069) (lf 738665113867026440) (lf 132507057873069) (lf 132507057873069)) (lf 981891932693938220)))) (node (node (node (node (lf 13221666949) (lf 9371630615761105649680) (lf 13221666949) (lf 13221666949)) (node (lf 31338833158153) (lf 9371927866530652176424) (lf 31338833158153) (lf 31338833158153)) (node (lf 1053955576194228418) (lf 725162012774154252) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1648379043718479918) (lf 6272586616372495335436) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 918828892453732493) (lf 9371648634557661675544) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7583703087) (lf 9150512897748741242926) (lf 7583703087) (lf 7583703087)) (node (lf 117112149942421) (lf 945844442366623764) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615675) (lf 1071964470836232206) (lf 8389615675) (lf 8389615675))) (node (node (lf 963857191877664902) (lf 7379481341585722294300) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8389107765) (lf 8855419042361449857082) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 1157552658589745188) (lf 6241820701) (lf 6241820701)) (node (lf 3522845) (lf 909811795312066586) (lf 3522845) (lf 3522845))) (node (node (lf 86441664369572614550765582) (lf 9150485867354883948574) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 125907840344261) (lf 9372026969911710318676) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876133) (lf 111061479931978) (lf 1876133) (lf 1876133)) (node (lf 3440993) (lf 891806192627138602) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1188989886728962057) (lf 8855148803294062952464) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1400875) (lf 9371783753541599313964) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 1044923633632083980) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974385) (lf 7748515293456293724172) (lf 1974385) (lf 1974385))) (node (node (lf 26939175854089) (lf 9371729699350954491928) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685058213) (lf 7822320306140008218676) (lf 12685058213) (lf 12685058213)) (node (lf 119311441748119) (lf 1157518572789252118) (lf 119311441748119) (lf 119311441748119)) (node (lf 115457138711704186097745982) (lf 130850071887886) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 7969822190145161560200) (lf 9371864809538799108124) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228341791) (lf 9371873840927309676616) (lf 4228341791) (lf 4228341791)) (node (lf 8523604059) (lf 1157552658723962918) (lf 8523604059) (lf 8523604059)) (node (lf 3424553) (lf 8560054952304818077732) (lf 3424553) (lf 3424553))) (node (node (lf 29140078370853) (lf 9298140884738121613342) (lf 29140078370853) (lf 29140078370853)) (node (lf 179225630408775) (lf 9372063002007264231514) (lf 179225630408775) (lf 179225630408775)) (node (lf 128108608430249) (lf 141303082827884) (lf 128108608430249) (lf 128108608430249)) (node (lf 3441009) (lf 909834884787814468) (lf 3441009) (lf 3441009)))) (node (node (node (lf 110512261243017) (lf 9371729694952907980816) (lf 110512261243017) (lf 110512261243017)) (node (lf 90671650296583557193433100) (lf 9150548925446248644652) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 131405532717255) (lf 141298384551950) (lf 131405532717255) (lf 131405532717255)) (node (lf 16711852213) (lf 882786895388639246) (lf 16711852213) (lf 16711852213))) (node (node (lf 99516339658901) (lf 9371864807339775852568) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282290327) (lf 9150512902146787754038) (lf 12282290327) (lf 12282290327)) (node (lf 14564384969) (lf 1157518573057687578) (lf 14564384969) (lf 14564384969)) (node (lf 3318163) (lf 882787998256103446) (lf 3318163) (lf 3318163))) (node (node (lf 119857371906203) (lf 6862963501421172195358) (lf 119857371906203) (lf 119857371906203)) (node (lf 17114325167) (lf 9371873843126332932172) (lf 17114325167) (lf 17114325167)) (node (lf 778333) (lf 93469293854762) (lf 778333) (lf 778333)) (node (lf 3473729) (lf 945846089620799524) (lf 3473729) (lf 3473729))) (node (node (lf 1026919682631073957) (lf 7600878305864728363048) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8486466154191170060422) (lf 141296371089416) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 74774978084872) (lf 16040943819) (lf 16040943819)) (node (lf 3416479) (lf 111058862653514) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155085) (lf 8855355968876922372112) (lf 1155085) (lf 1155085)) (node (lf 25841409253391) (lf 7600896323561772761134) (lf 25841409253391) (lf 25841409253391)) (node (lf 6107619411) (lf 17247944718) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 1071946878649925646) (lf 7986667575) (lf 7986667575))) (node (node (lf 47830836387863) (lf 7379409283991684235292) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622837) (lf 8855337977568157040698) (lf 16711622837) (lf 16711622837)) (node (lf 121510733373595) (lf 141297579900954) (lf 121510733373595) (lf 121510733373595)) (node (lf 3490065) (lf 8781388854094412939290) (lf 3490065) (lf 3490065))) (node (node (lf 86322065875085) (lf 8043591150937750011934) (lf 86322065875085) (lf 86322065875085)) (node (lf 1515681) (lf 8043744299713359953998) (lf 1515681) (lf 1515681)) (node (lf 1153043565163249824) (lf 1044943976006484038) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 3457353) (lf 891803993603883046) (lf 3457353) (lf 3457353))) (node (node (lf 127004935774343) (lf 9150485872852442087464) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107668906183) (lf 1157536164036034568) (lf 128107668906183) (lf 128107668906183)) (node (lf 132507057823917) (lf 765686711362863112) (lf 132507057823917) (lf 132507057823917)) (lf 981894683016511560))))) (node (node (node (node (node (lf 1597573) (lf 1135039060579942512) (lf 1597573) (lf 1597573)) (node (lf 1035927981531660455) (lf 9298077839840896450600) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1044945627757707400) (lf 1157554855733985288) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127393965) (lf 1044909888260341768) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 86321394720901) (lf 9298086833846011674640) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026049777679) (lf 7896107279136445759534) (lf 61026049777679) (lf 61026049777679)) (node (lf 119861130453186) (lf 1157509776561881108) (lf 119861130453186) (lf 119861130453186)) (node (lf 113643749955258445145505848) (lf 91267384262670) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 87421443301511) (lf 8043492070646436053020) (lf 87421443301511) (lf 87421443301511)) (node (lf 12685107371) (lf 9371864826031473524794) (lf 12685107371) (lf 12685107371)) (node (lf 999920078253867210) (lf 765702107411333156) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326231) (lf 747682208726433818) (lf 3326231) (lf 3326231))) (node (node (lf 17044242358287) (lf 9371765731446508404766) (lf 17044242358287) (lf 17044242358287)) (node (lf 1630403) (lf 8855419053356566134862) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 141300532691014) (lf 1892547) (lf 1892547)) (node (lf 3457357) (lf 945847189132427302) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355786375) (lf 7600761199080276983824) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402149) (lf 9372080988917983051816) (lf 128104447402149) (lf 128104447402149)) (node (lf 42336231399437) (lf 1157515273583230988) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735727) (lf 693631316616495116) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5301739535) (lf 8043492068447412797464) (lf 5301739535) (lf 5301739535)) (node (lf 7583703057) (lf 9371909855430677545006) (lf 7583703057) (lf 7583703057)) (node (lf 1761367) (lf 1071945231933227028) (lf 1761367) (lf 1761367)) (node (lf 14020102025499227553884) (lf 945866977925742606) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 31337759301641) (lf 9371765730346996776988) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685107373) (lf 9298239979323086733370) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 141298251022372) (lf 14832853197) (lf 14832853197)) (node (lf 3178789) (lf 1062934182374506522) (lf 3178789) (lf 3178789))) (node (node (lf 999903581619609750) (lf 7896134291938117009438) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 125908377247941) (lf 9298140915524447191126) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911047) (lf 115459526410322) (lf 16040911047) (lf 16040911047)) (node (lf 3178857) (lf 8560235099588448108586) (lf 3178857) (lf 3178857)))) (node (node (node (lf 110511187370119) (lf 7895963147455695224848) (lf 110511187370119) (lf 110511187370119)) (node (lf 129205167055019) (lf 8043699245025388494892) (lf 129205167055019) (lf 129205167055019)) (node (lf 1062970472097415308) (lf 141296640376844) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 111225898279995991730552880) (lf 7748542315054057996300) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82209907429036952849072136) (lf 9150404799263056248856) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685058213) (lf 9372026952319524274228) (lf 12685058213) (lf 12685058213)) (node (lf 999917878962176198) (lf 1157552657650221078) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2105473) (lf 891794098267668500) (lf 2105473) (lf 2105473))) (node (node (lf 3959660571) (lf 9298140883638609985564) (lf 3959660571) (lf 3959660571)) (node (lf 4228243487) (lf 8855419050058031251528) (lf 4228243487) (lf 4228243487)) (node (lf 6375989279) (lf 141298385240102) (lf 6375989279) (lf 6375989279)) (node (lf 3391789) (lf 8781532974780047196196) (lf 3391789) (lf 3391789))) (node (node (lf 160532187676709) (lf 9372062969021915398174) (lf 160532187676709) (lf 160532187676709)) (node (lf 113812943986823) (lf 9372081032898448162936) (lf 113812943986823) (lf 113812943986823)) (node (lf 132506789159081) (lf 141303217078382) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375481) (lf 909835984299442246) (lf 3375481) (lf 3375481)))) (node (node (node (lf 7379454317793767399556) (lf 9150404794865009737744) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130303739125901) (lf 9298239971626505338924) (lf 130303739125901) (lf 130303739125901)) (node (lf 130855776895174) (lf 108862456250382) (lf 130855776895174) (lf 130855776895174)) (node (lf 138555109834932) (lf 82471559544846) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 99516339626117) (lf 9371909843336049639448) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825639449) (lf 9150548930943806783542) (lf 3825639449) (lf 3825639449)) (node (lf 14564368537) (lf 909815645750247450) (lf 14564368537) (lf 14564368537)) (node (lf 3514795) (lf 945838393307840534) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 7379481342685233922078) (lf 15944730714125) (lf 15944730714125)) (node (lf 499761) (lf 9371909871923351961676) (lf 499761) (lf 499761)) (node (lf 729169) (lf 1157533969039278148) (lf 729169) (lf 729169)) (node (lf 3195205) (lf 1071946879187402788) (lf 3195205) (lf 3195205))) (node (node (lf 30239724216359) (lf 7379535391378320605224) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259987013) (lf 725164211529007112) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930637) (lf 7231862342004387381256) (lf 68727060930637) (lf 68727060930637)) (lf 3359103)))) (node (node (node (node (lf 10000343173) (lf 5756068777307456864272) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 9150512894450206359592) (lf 1384489) (lf 1384489)) (node (lf 50033081294923) (lf 141296371941384) (lf 50033081294923) (lf 50033081294923)) (node (lf 9298240007368015970476) (lf 765688905285615628) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 95118293049477) (lf 9372062961325334003728) (lf 95118293049477) (lf 95118293049477)) (node (lf 104465350082726) (lf 7600977388355065577518) (lf 104465350082726) (lf 104465350082726)) (node (lf 12544200349672429731860) (lf 1157516373631746068) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16711884985) (lf 1044928579017981966) (lf 16711884985) (lf 16711884985))) (node (node (lf 118207768879239) (lf 9371657643955939688476) (lf 118207768879239) (lf 118207768879239)) (node (lf 12819325083) (lf 9298086856935755857978) (lf 12819325083) (lf 12819325083)) (node (lf 990912328639266970) (lf 891802896977936420) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3490073) (lf 7748515301152875118618) (lf 3490073) (lf 3490073))) (node (node (lf 52228882915343) (lf 8855274911780210950174) (lf 52228882915343) (lf 52228882915343)) (node (lf 46734412161093) (lf 9150666037728258162766) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908965) (lf 1157540566511796298) (lf 1908965) (lf 1908965)) (node (lf 3391829) (lf 1062940779444273190) (lf 3391829) (lf 3391829)))) (node (node (node (lf 891803995751907463) (lf 6420178585559972954128) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 128105521160357) (lf 9371729710346070769708) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551661581) (lf 882794047046451212) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773255855) (lf 738667312890281996) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 3154370575) (lf 7895963151853741735960) (lf 3154370575) (lf 3154370575)) (node (lf 1523892) (lf 9298239972726016966702) (lf 1523892) (lf 1523892)) (node (lf 65426781003847) (lf 141297177280532) (lf 65426781003847) (lf 65426781003847)) (node (lf 14020102025498287898684) (lf 1044950569250865166) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 84122774184073) (lf 9150422815860589019164) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058205) (lf 8855355999663247949896) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 1157532867514368038) (lf 16980353237) (lf 16980353237)) (node (lf 3326245) (lf 7231871364596804927524) (lf 3326245) (lf 3326245))) (node (node (lf 270361) (lf 9371873817837565493278) (lf 270361) (lf 270361)) (node (lf 8412670172896167502018) (lf 9372026971011221946454) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1908841) (lf 1157554862176436328) (lf 1908841) (lf 1908841)) (node (lf 3244397) (lf 1044928579958013994) (lf 3244397) (lf 3244397)))) (node (node (node (lf 110510650499205) (lf 7527046280379342618640) (lf 110510650499205) (lf 110510650499205)) (node (lf 128655344124075) (lf 9371864818334892130348) (lf 128655344124075) (lf 128655344124075)) (node (lf 43435743043599) (lf 141297176444942) (lf 43435743043599) (lf 43435743043599)) (node (lf 140753663541480) (lf 945832895749701644) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 87970662154376) (lf 7527172385566955733016) (lf 87970662154376) (lf 87970662154376)) (node (lf 11437260579666835849238) (lf 7896107283534492270646) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 8120901719) (lf 88520753365014) (lf 8120901719) (lf 8120901719)) (node (lf 1056881) (lf 693636814174634006) (lf 1056881) (lf 1056881))) (node (node (lf 6107160603) (lf 9372080982320913285148) (lf 6107160603) (lf 6107160603)) (node (lf 12819325103) (lf 9372026963314640552008) (lf 12819325103) (lf 12819325103)) (node (lf 17114587355) (lf 909820594022334506) (lf 17114587355) (lf 17114587355)) (node (lf 3359031) (lf 891802894092255268) (lf 3359031) (lf 3359031))) (node (node (lf 99517145063557) (lf 7600842277067709333544) (lf 99517145063557) (lf 99517145063557)) (node (lf 127008023109831) (lf 141302814277665) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855486620552901755048) (lf 630578722541502472) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473785) (lf 108859839397958) (lf 3473785) (lf 3473785)))) (node (node (node (lf 614413) (lf 7600959357463881646096) (lf 614413) (lf 614413)) (node (lf 1062952877763674276) (lf 9372080991117006307372) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5436465169) (lf 115459526115342) (lf 5436465169) (lf 5436465169)) (node (lf 8523817079) (lf 84670582833166) (lf 8523817079) (lf 8523817079))) (node (node (lf 810733705035423876) (lf 9372062965723380514840) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 8120639513) (lf 9150666024534118629430) (lf 8120639513) (lf 8120639513)) (node (lf 67626072694859) (lf 1044923634571608090) (lf 67626072694859) (lf 67626072694859)) (node (lf 3211529) (lf 1071939182874443798) (lf 3211529) (lf 3211529))) (node (node (lf 51129237069837) (lf 8855220868584682405918) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564861) (lf 9371927886321861476428) (lf 1564861) (lf 1564861)) (node (lf 2105567) (lf 1157554859760517188) (lf 2105567) (lf 2105567)) (node (lf 3162439) (lf 7305676356389798494246) (lf 3162439) (lf 3162439))) (node (node (lf 161631833489447) (lf 9371783751342576058408) (lf 161631833489447) (lf 161631833489447)) (node (lf 57729259986953) (lf 765700456466169864) (lf 57729259986953) (lf 57729259986953)) (node (lf 1639378441600868396) (lf 8707601867903835865096) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3539327)))) (node (node (node (node (lf 11074117765) (lf 7600743184681767469072) (lf 11074117765) (lf 11074117765)) (node (lf 31338833174537) (lf 9371909852132142661672) (lf 31338833174537) (lf 31338833174537)) (node (lf 129207314784459) (lf 141296639524876) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826572574767) (lf 76974001340428) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 774704907479523460) (lf 6862891440528599253016) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 130854635823270) (lf 7896134300734210031662) (lf 130854635823270) (lf 130854635823270)) (node (lf 121510330785989) (lf 891801246838079508) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827377979483) (lf 93466675986446) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 118209782210711) (lf 9371702679952213475356) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124061) (lf 8855401027962940342330) (lf 4094124061) (lf 4094124061)) (node (lf 8389369947) (lf 945846092506480676) (lf 8389369947) (lf 8389369947)) (node (lf 3440925) (lf 891797396534116378) (lf 3440925) (lf 3440925))) (node (node (lf 86441664234464075638292494) (lf 7600959365160463040542) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 178126521434181) (lf 9372062995410194464846) (lf 178126521434181) (lf 178126521434181)) (node (lf 15906676933) (lf 1157555959674814538) (lf 15906676933) (lf 15906676933)) (node (lf 3318163) (lf 882798993372381226) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926016521) (lf 7379409277394614468624) (lf 40134926016521) (lf 40134926016521)) (node (lf 1044928033423917192) (lf 7896044227642150830124) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 112713566560397) (lf 1157536164304470028) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372026984762365821102) (lf 747674511876603916) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 9346855575561) (lf 9371720692151699734552) (lf 9346855575561) (lf 9346855575561)) (node (lf 11363464596172608667668) (lf 9372080992216517935150) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 65427317907479) (lf 1157515274254319638) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827243729007) (lf 127551536955406) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 7969714099905612644488) (lf 9371846795140289593372) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16980091037) (lf 7896134315027861192776) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 945847192018108454) (lf 16980353181) (lf 16980353181)) (node (lf 3260711) (lf 7305676355290286866468) (lf 3260711) (lf 3260711))) (node (node (lf 1319065) (lf 9371909846634584522782) (lf 1319065) (lf 1319065)) (node (lf 8412670172895966150788) (lf 9298239996915272777818) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500509225) (lf 141302814392424) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309935) (lf 1071950177722286122) (lf 3309935) (lf 3309935)))) (node (node (node (lf 92919001391241) (lf 7895990169053459496976) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926403964941) (lf 9298086849239174463532) (lf 59926403964941) (lf 59926403964941)) (node (lf 61029271330831) (lf 141297579147278) (lf 61029271330831) (lf 61029271330831)) (node (lf 1007699) (lf 1062926486061547532) (lf 1007699) (lf 1007699))) (node (node (lf 46732801155093) (lf 9371846792941266337816) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107859607) (lf 9371864823832450269238) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973286937) (lf 747686059164614682) (lf 5973286937) (lf 5973286937)) (node (lf 2105585) (lf 765694407944257558) (lf 2105585) (lf 2105585))) (node (node (lf 120409073885339) (lf 7895963155152276619294) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292319) (lf 8043708269816829296716) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 1157552658992398378) (lf 14967038111) (lf 14967038111)) (node (lf 3375425) (lf 909817292601770020) (lf 3375425) (lf 3375425))) (node (node (lf 125906229502117) (lf 9371729708147047514152) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489772093634) (lf 725156514947497992) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040960235) (lf 882780298318823432) (lf 16040960235) (lf 16040960235)) (node (lf 3219847) (lf 1044946172412493898) (lf 3219847) (lf 3219847)))) (node (node (node (lf 352283) (lf 9150485859658302554128) (lf 352283) (lf 352283)) (node (lf 1433647) (lf 7896026214343152943150) (lf 1433647) (lf 1433647)) (node (lf 5436416017) (lf 141303082745870) (lf 5436416017) (lf 5436416017)) (node (lf 66528440148023) (lf 945846087204503566) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 954862087519248516) (lf 6420178592157042720796) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16711622839) (lf 9372080996614564446262) (lf 16711622839) (lf 16711622839)) (node (lf 104575551798932480008470554) (lf 1071945232335880218) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3408145) (lf 7748371185964799000602) (lf 3408145) (lf 3408145))) (node (node (lf 85837127663781805736280084) (lf 6862999530218191224862) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548473) (lf 9298276018015710412876) (lf 1548473) (lf 1548473)) (node (lf 1810593) (lf 909835987185123398) (lf 1810593) (lf 1810593)) (node (lf 3342663) (lf 765703204037279782) (lf 3342663) (lf 3342663))) (node (node (lf 127005338443943) (lf 7896107275837910876200) (lf 127005338443943) (lf 127005338443943)) (node (lf 119310502125765) (lf 891801246032773128) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104127639725) (lf 7748380183268449107976) (lf 139104127639725) (lf 139104127639725)) (lf 981891933230809140)))) (node (node (node (node (lf 13221798021) (lf 5829873768000938803216) (lf 13221798021) (lf 13221798021)) (node (lf 57727112224777) (lf 9298239969427482083368) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053962173263995074) (lf 1157507577001721868) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1648386740299874350) (lf 7748326142271943819276) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 918828892453707908) (lf 6198817661073102192664) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288702993) (lf 9298086850338686091310) (lf 3288702993) (lf 3288702993)) (node (lf 14295916693) (lf 1157540562887917588) (lf 14295916693) (lf 14295916693)) (node (lf 68727731871803) (lf 107760058925070) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 963870386419859607) (lf 9371729701549977747484) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4094009373) (lf 9150566947541339553850) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 1157554857613033508) (lf 8389369933) (lf 8389369933)) (node (lf 3359007) (lf 945840592062660634) (lf 3359007) (lf 3359007))) (node (node (lf 855771900802187414) (lf 7600977379558972555294) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 112713432342661) (lf 9298276022413756923988) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 141300801159242) (lf 15369543845) (lf 15369543845)) (node (lf 3473761) (lf 891806192895574058) (lf 3473761) (lf 3473761)))) (node (node (node (lf 84122371432583) (lf 9150296708473952649232) (lf 84122371432583) (lf 84122371432583)) (node (lf 1342104577880981547) (lf 7527172396562072010796) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 130305886822541) (lf 1157552656979132428) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946281) (lf 882782500697964556) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 44531361898505) (lf 7379508360984463310872) (lf 44531361898505) (lf 44531361898505)) (node (lf 1548469) (lf 8855355988668131672116) (lf 1548469) (lf 1548469)) (node (lf 119311441649815) (lf 882794047717539862) (lf 119311441649815) (lf 119311441649815)) (node (lf 140754603065566) (lf 8188248078) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 1269787) (lf 9371873816738053865500) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 8855401035659521736776) (lf 8523341883) (lf 8523341883)) (node (lf 6376087583) (lf 1157554857747251238) (lf 6376087583) (lf 6376087583)) (node (lf 3457321) (lf 8707628904894762926116) (lf 3457321) (lf 3457321))) (node (node (lf 1315079681447624741) (lf 9371927861033094037534) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 179226167279687) (lf 9372081016405773746266) (lf 179226167279687) (lf 179226167279687)) (node (lf 132506789388489) (lf 129753177604204) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457393) (lf 909834885056249924) (lf 3457393) (lf 3457393)))) (node (node (node (lf 6198790635083801870468) (lf 7379508356586416799760) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 90673421238059478307651596) (lf 8855419034664868462636) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131406606491851) (lf 93469293232142) (lf 131406606491851) (lf 131406606491851)) (node (lf 16980287669) (lf 81371779465230) (lf 16980287669) (lf 16980287669))) (node (node (lf 117108525703317) (lf 9371873814539030609944) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015642742935) (lf 9371873831031705026614) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885015) (lf 882794047985975322) (lf 16711885015) (lf 16711885015)) (node (lf 3350935) (lf 882787998524538902) (lf 3350935) (lf 3350935))) (node (node (lf 981886983952629915) (lf 8043555122140730982430) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 516157) (lf 8855392030659290234956) (lf 516157) (lf 516157)) (node (lf 778329) (lf 141298653642794) (lf 778329) (lf 778329)) (node (lf 3506497) (lf 945846089889234980) (lf 3506497) (lf 3506497))) (node (node (lf 1026915284316102788) (lf 7896026211044618059816) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8486466157489704943750) (lf 725160912994074632) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 675614718815289352) (lf 16040943787) (lf 16040943787)) (node (lf 3441021) (lf 1071972167954841682) (lf 3441021) (lf 3441021)))) (node (node (node (lf 24740957921293) (lf 9298077826646756917264) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049810471) (lf 8043618181331607306286) (lf 61026049810471) (lf 61026049810471)) (node (lf 1522266157846528083) (lf 10805526542) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69826975031351) (lf 90167872618510) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47832447000599) (lf 7526983236581629083676) (lf 47832447000599) (lf 47832447000599)) (node (lf 1531963) (lf 9150485882748046737466) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 88521021800474) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522833) (lf 738675009203240986) (lf 3522833) (lf 3522833))) (node (node (lf 121506572230797) (lf 7379517371482252951582) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105529) (lf 8855401038958056620110) (lf 2105529) (lf 2105529)) (node (lf 1892581) (lf 1157552660871446598) (lf 1892581) (lf 1892581)) (node (lf 3490121) (lf 891803993872318502) (lf 3490121) (lf 3490121))) (node (node (lf 100617059360903) (lf 9298059825442386935848) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147913) (lf 945844441561317384) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091597) (lf 765686711631298568) (lf 139104396091597) (lf 139104396091597)) (lf 1144026468625399884))))) (node (node (node (node (node (lf 1597575) (lf 1144046259834699888) (lf 1597575) (lf 1597575)) (node (lf 1035923583082487942) (lf 9371864816135868874792) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1044953874296258696) (lf 1071945231127920648) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9298240007368016167116) (lf 1044909888528777224) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 95117487743109) (lf 9371873810140984098832) (lf 95117487743109) (lf 95117487743109)) (node (lf 105015105904807) (lf 8855337970971087274030) (lf 105015105904807) (lf 105015105904807)) (node (lf 1744981) (lf 738678859507204116) (lf 1744981) (lf 1744981)) (node (lf 13872528070709319761976) (lf 91267652698126) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 100615985504407) (lf 8855148809891132719132) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685107355) (lf 7896134307331279798330) (lf 12685107355) (lf 12685107355)) (node (lf 8191345281055680184474) (lf 1157518573728776228) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3408153) (lf 8707628899397204787226) (lf 3408153) (lf 3408153))) (node (node (lf 34636696870935) (lf 7379535385880762466334) (lf 34636696870935) (lf 34636696870935)) (node (lf 1663171) (lf 9150566958536455831630) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 108862456676422) (lf 1925315) (lf 1925315)) (node (lf 3490125) (lf 945847189400862758) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11208417415) (lf 8043483056850111528976) (lf 11208417415) (lf 11208417415)) (node (lf 101716168335497) (lf 7600842279266732589100) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551710733) (lf 747686058225090572) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507191861423) (lf 6272631652368769122316) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 25840603766799) (lf 8855148807692109463576) (lf 25840603766799) (lf 25840603766799)) (node (lf 12550856885) (lf 8855419035764380090414) (lf 12550856885) (lf 12550856885)) (node (lf 48934106587159) (lf 1157555956050935828) (lf 48934106587159) (lf 48934106587159)) (node (lf 14020102025499227553852) (lf 1071967769371164686) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 84628054252200188107210772) (lf 7822257242551085383708) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107357) (lf 9372026955618059157562) (lf 12685107357) (lf 12685107357)) (node (lf 16980353243) (lf 765703206922960934) (lf 16980353243) (lf 16980353243)) (node (lf 3195173) (lf 1062934182642941978) (lf 3195173) (lf 3195173))) (node (node (lf 1318945) (lf 8043708244528061857822) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 9371927891819419615318) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 141301337997394) (lf 16040911015) (lf 16040911015)) (node (lf 3211625) (lf 945849388155682858) (lf 3211625) (lf 3211625)))) (node (node (node (lf 110512261111943) (lf 8043537100045640073232) (lf 110512261111943) (lf 110512261111943)) (node (lf 102266259734699) (lf 8855355984270085161004) (lf 102266259734699) (lf 102266259734699)) (node (lf 1695823) (lf 88520082276364) (lf 1695823) (lf 1695823)) (node (lf 111225898279994892218925104) (lf 909804098462236684) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 82209907429036952849055752) (lf 9371765728147973521432) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12148056213) (lf 9372080995515052818484) (lf 12148056213) (lf 12148056213)) (node (lf 8191327264458147414166) (lf 1157554856673509398) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056895) (lf 909808496777183252) (lf 1056895) (lf 1056895))) (node (node (lf 6107144219) (lf 9371927859933582409756) (lf 6107144219) (lf 6107144219)) (node (lf 8523341871) (lf 9150566955237920948296) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 882798996258062378) (lf 8523603999) (lf 8523603999)) (node (lf 3457325) (lf 882795694837497892) (lf 3457325) (lf 3457325))) (node (node (lf 99517413531813) (lf 9372080983420424912926) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023060679) (lf 141296371245064) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835670185) (lf 10805526646) (lf 136904835670185) (lf 136904835670185)) (node (lf 3408249) (lf 909835984567877702) (lf 3408249) (lf 3408249)))) (node (node (node (lf 122893) (lf 9371765723749927010320) (lf 122893) (lf 122893)) (node (lf 130304812884133) (lf 9372026947921477763116) (lf 130304812884133) (lf 130304812884133)) (node (lf 130856783569098) (lf 141300532297742) (lf 130856783569098) (lf 130856783569098)) (node (lf 136354744402100) (lf 738675003700232206) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 117108525670533) (lf 9150666008041444212760) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120639541) (lf 9298122883533751631926) (lf 8120639541) (lf 8120639541)) (node (lf 14564270233) (lf 1157536165243994138) (lf 14564270233) (lf 14564270233)) (node (lf 3547567) (lf 1044917584841736214) (lf 3547567) (lf 3547567))) (node (node (lf 33537051025429) (lf 7600842271570151194654) (lf 33537051025429) (lf 33537051025429)) (node (lf 466993) (lf 8855419052257054507084) (lf 466993) (lf 466993)) (node (lf 106390194915959185433296928) (lf 1157536168062566468) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3227973) (lf 1071946879455838244) (lf 3227973) (lf 3227973))) (node (node (lf 1324087980348211239) (lf 8043618178033072422952) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 40136939708425) (lf 738678858701897736) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930605) (lf 7305649318299359805448) (lf 68727060930605) (lf 68727060930605)) (lf 3383707)))) (node (node (node (node (lf 11074084997) (lf 5829855753602429288464) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 9371873823335123632168) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486237360290627659) (lf 88519813840904) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9298240007367613317292) (lf 909804095508955148) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 112710479093893) (lf 9372080975723843518480) (lf 112710479093893) (lf 112710479093893)) (node (lf 1071961176664260774) (lf 8855355985369596788782) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544200349672429617172) (lf 765700457271476244) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 136904835801273) (lf 1062942977795899406) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 118209782161559) (lf 6862945485923151052828) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550758555) (lf 9371873833230728282170) (lf 12550758555) (lf 12550758555)) (node (lf 999919527894007962) (lf 1157533966891794468) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522841) (lf 882790197279359002) (lf 3522841) (lf 3522841))) (node (node (lf 52231030431771) (lf 9150422816960100646942) (lf 52231030431771) (lf 52231030431771)) (node (lf 1459212463857270853) (lf 9298239990318203011150) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 15638241477) (lf 1044946175029739594) (lf 15638241477) (lf 15638241477)) (node (lf 3424597) (lf 1062940779712708646) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 6641539514444890226704) (lf 1122313) (lf 1122313)) (node (lf 128104447385737) (lf 7379508371979579588652) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939109294114897932) (lf 1157532865769537548) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9372026984762366017742) (lf 6272640659568023879692) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5301854223) (lf 8043537104443686584344) (lf 5301854223) (lf 5301854223)) (node (lf 1523894) (lf 9372026949020989390894) (lf 1523894) (lf 1523894)) (node (lf 47834326425623) (lf 725164212468531222) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980484317) (lf 115456640434190) (lf 16980484317) (lf 16980484317))) (node (node (lf 101715094462601) (lf 9297996768450533867548) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091061) (lf 9150503904843137646664) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 891803996489564198) (lf 14832803997) (lf 14832803997)) (node (lf 3162407) (lf 747687706016137252) (lf 3162407) (lf 3162407))) (node (node (lf 270353) (lf 8043735266125826129950) (lf 270353) (lf 270353)) (node (lf 7822338331541218279556) (lf 9372062999808240975958) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642313) (lf 1071984265468428392) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211631) (lf 1044928580226449450) (lf 3211631) (lf 3211631)))) (node (node (node (lf 92919001325701) (lf 9371720687753653223440) (lf 92919001325701) (lf 92919001325701)) (node (lf 1417261) (lf 7896134299634698403884) (lf 1417261) (lf 1417261)) (node (lf 61028197556239) (lf 88520752545806) (lf 61028197556239) (lf 61028197556239)) (node (lf 140753663525096) (lf 1044912087283597324) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1220629) (lf 7822320290746845429784) (lf 1220629) (lf 1220629)) (node (lf 11437512784544570728470) (lf 8855337975369133785142) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 8120901717) (lf 141297311498262) (lf 8120901717) (lf 8120901717)) (node (lf 2105599) (lf 8781388851895389683734) (lf 2105599) (lf 2105599))) (node (node (lf 50031738740763) (lf 6715371534432717832222) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 9298276015816687157320) (lf 12819325087) (lf 12819325087)) (node (lf 14967070879) (lf 1157536166317735978) (lf 14967070879) (lf 14967070879)) (node (lf 3522871) (lf 891802894360690724) (lf 3522871) (lf 3522871))) (node (node (lf 125906229469349) (lf 7895990182247599030312) (lf 125906229469349) (lf 125906229469349)) (node (lf 118211393151111) (lf 141303082745889) (lf 118211393151111) (lf 118211393151111)) (node (lf 9150634525732254580904) (lf 630578722809937928) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3506553) (lf 945866980341727306) (lf 3506553) (lf 3506553)))) (node (node (node (lf 221199) (lf 7822320286348798918672) (lf 221199) (lf 221199)) (node (lf 1062944631225090188) (lf 7379508373079091216430) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7583965261) (lf 141301337702414) (lf 7583965261) (lf 7583965261)) (node (lf 8121147479) (lf 765702099425329166) (lf 8121147479) (lf 8121147479))) (node (node (lf 954848893111279748) (lf 9372080980121890029592) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12416639157) (lf 9298239977124063477814) (lf 12416639157) (lf 12416639157)) (node (lf 50033349713947) (lf 1157552657918656538) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293449) (lf 82471560331286) (lf 3293449) (lf 3293449))) (node (node (lf 51129237020685) (lf 9150368773764572102686) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564857) (lf 9150666036628746534988) (lf 1564857) (lf 1564857)) (node (lf 1826977) (lf 1157555959272161348) (lf 1826977) (lf 1826977)) (node (lf 3211591) (lf 7453250308979743342630) (lf 3211591) (lf 3211591))) (node (node (lf 161631833538599) (lf 7527172394363048755240) (lf 161631833538599) (lf 161631833538599)) (node (lf 57729259970569) (lf 1157518571849728008) (lf 57729259970569) (lf 57729259970569)) (node (lf 1639371844329504812) (lf 8781388844198808289288) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 981891931754414110)))) (node (node (node (node (lf 13221601413) (lf 7895891089861657165840) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 8855419032465845207080) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314800843) (lf 725160913262510092) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856700463) (lf 675616918106980364) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 918820095555379332) (lf 7379400274593406222360) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3288719405) (lf 8043708253324154880046) (lf 3288719405) (lf 3288719405)) (node (lf 14832804051) (lf 1157533965818052628) (lf 14832804051) (lf 14832804051)) (node (lf 69827377979451) (lf 945863679390810126) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 118209782145159) (lf 8043555121041219354652) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107771) (lf 9298122885732774887482) (lf 8389107771) (lf 8389107771)) (node (lf 6241869853) (lf 1157540563961659428) (lf 6241869853) (lf 6241869853)) (node (lf 3473693) (lf 891797396802551834) (lf 3473693) (lf 3473693))) (node (node (lf 86441664369572614550798358) (lf 7896107270340352737310) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 178126521466949) (lf 9372081009808703979598) (lf 178126521466949) (lf 178126521466949)) (node (lf 15906676901) (lf 111061479899210) (lf 15906676901) (lf 15906676901)) (node (lf 3375457) (lf 882798993640816682) (lf 3375457) (lf 3375457)))) (node (node (node (lf 40134926082057) (lf 7895918111459421437968) (lf 40134926082057) (lf 40134926082057)) (node (lf 1044936279962468488) (lf 8043618180232095678508) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130306960629963) (lf 945844441829752844) (lf 130306960629963) (lf 130306960629963)) (node (lf 9372026984762097385646) (lf 765688910386118668) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 26939175854093) (lf 7379481339386699038744) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416622757) (lf 9371765743541136310324) (lf 12416622757) (lf 12416622757)) (node (lf 65426780905495) (lf 747686058896179222) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975227999) (lf 129750291808270) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 7969822190145161576596) (lf 7600977378459460927516) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228341815) (lf 8855365006862502707272) (lf 4228341815) (lf 4228341815)) (node (lf 6376087639) (lf 1157540564095877158) (lf 6376087639) (lf 6376087639)) (node (lf 3309863) (lf 7453250307880231714852) (lf 3309863) (lf 3309863))) (node (node (lf 1319057) (lf 8855419026968287068190) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 9372026973210245202010) (lf 1630279) (lf 1630279)) (node (lf 1621357445551554600) (lf 141302814425192) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3375473) (lf 1071950177990721578) (lf 3375473) (lf 3375473)))) (node (node (node (lf 110511187435657) (lf 8855220860888101011472) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538124849165) (lf 9371873825534146887724) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644900102929465358) (lf 90170758299662) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980582613) (lf 76974002192396) (lf 16980582613) (lf 16980582613))) (node (node (lf 46732801187861) (lf 8855355973274968883224) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819292327) (lf 7896134305132256542774) (lf 12819292327) (lf 12819292327)) (node (lf 8120901657) (lf 1157516374034399258) (lf 8120901657) (lf 8120901657)) (node (lf 3187075) (lf 765694408212693014) (lf 3187075) (lf 3187075))) (node (node (lf 120409073901723) (lf 8043537107742221467678) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325175) (lf 8855365009061525962828) (lf 17114325175) (lf 17114325175)) (node (lf 17114587343) (lf 1157554858015686698) (lf 17114587343) (lf 17114587343)) (node (lf 3408193) (lf 909817292870205476) (lf 3408193) (lf 3408193))) (node (node (lf 125905692565637) (lf 7379508369780556333096) (lf 125905692565637) (lf 125905692565637)) (node (lf 7896134315035445444742) (lf 1157502079175065608) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726091) (lf 945830694041534472) (lf 15906726091) (lf 15906726091)) (node (lf 3375485) (lf 1071967769908330570) (lf 3375485) (lf 3375485)))) (node (node (node (lf 614427) (lf 9298059812248247402512) (lf 614427) (lf 614427)) (node (lf 61026184060971) (lf 9150404811357684154414) (lf 61026184060971) (lf 61026184060971)) (node (lf 7583965201) (lf 141303216979982) (lf 7583965201) (lf 7583965201)) (node (lf 8523800663) (lf 1044925280483049486) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237015) (lf 6641539521041959993372) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 7896107285733515526202) (lf 12416622761) (lf 12416622761)) (node (lf 121510733439179) (lf 1157555956453589018) (lf 121510733439179) (lf 121510733439179)) (node (lf 3440913) (lf 8560027925209495666714) (lf 3440913) (lf 3440913))) (node (node (lf 85837127663781805736280076) (lf 7379508364282998194206) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548449) (lf 9372062994310682837068) (lf 1548449) (lf 1548449)) (node (lf 2105561) (lf 1157536168196784198) (lf 2105561) (lf 2105561)) (node (lf 3375433) (lf 765703204305715238) (lf 3375433) (lf 3375433))) (node (node (lf 100616656707719) (lf 8043681228427855724584) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595147973) (lf 1157533965012746248) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307900154029) (lf 7453250292487068925960) (lf 130307900154029) (lf 130307900154029)) (lf 1144021519950659638)))) (node (node (node (node (lf 7231862348606289805445) (lf 6198808649475800924176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 89464347826477860678582280) (lf 9372026945722454507560) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1053962173398212802) (lf 725164211797442572) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 132507192058063) (lf 8707556834106585333772) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7527046286980976582788) (lf 6862900447727854010392) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 7583703085) (lf 9371873826633658515502) (lf 7583703085) (lf 7583703085)) (node (lf 14564368581) (lf 1044923634168954900) (lf 14564368581) (lf 14564368581)) (node (lf 8523833435) (lf 107760327360526) (lf 8523833435) (lf 8523833435))) (node (node (lf 963870386017198214) (lf 6862999529118679597084) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8389107757) (lf 9298140900131284402234) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 1157555957124677668) (lf 6241755165) (lf 6241755165)) (node (lf 3408159) (lf 945840592331096090) (lf 3408159) (lf 3408159))) (node (node (lf 999887088878043286) (lf 8043699237328807100446) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 125908377215173) (lf 9372081013107238862932) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040927463) (lf 1157552661676752978) (lf 16040927463) (lf 16040927463)) (node (lf 3490145) (lf 8781559999676346351658) (lf 3490145) (lf 3490145)))) (node (node (node (lf 92918464454791) (lf 9297870661063897497616) (lf 92918464454791) (lf 92918464454791)) (node (lf 102816082665643) (lf 8855337969871575646252) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062970472097464516) (lf 1157554856002420748) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856946257) (lf 882782500966400012) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 44531361882121) (lf 7379517368183718068248) (lf 44531361882121) (lf 44531361882121)) (node (lf 12148056213) (lf 9371864822732938641460) (lf 12148056213) (lf 12148056213)) (node (lf 122609976631495) (lf 1157533965952270358) (lf 122609976631495) (lf 122609976631495)) (node (lf 140754602934462) (lf 675621316153491476) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 2080612379) (lf 8043744272225569259548) (lf 2080612379) (lf 2080612379)) (node (lf 4228309039) (lf 9150548940839411433544) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 1157555957258895398) (lf 8523604055) (lf 8523604055)) (node (lf 3195179) (lf 8781415881189735350308) (lf 3195179) (lf 3195179))) (node (node (lf 1315079681447624741) (lf 9150666011339979096094) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 179226167328839) (lf 9298276037806919712880) (lf 179226167328839) (lf 179226167328839)) (node (lf 128108474212521) (lf 141303082860652) (lf 128108474212521) (lf 128108474212521)) (node (lf 3482023) (lf 945863681806843972) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7379382255801213173892) (lf 7600869285471334072336) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90673421238059478307602444) (lf 9298140892434703007788) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 131406606491847) (lf 141298653020174) (lf 131406606491847) (lf 131406606491847)) (node (lf 15369674933) (lf 81372047900686) (lf 15369674933) (lf 15369674933))) (node (node (lf 99516071190661) (lf 8043735262827291246616) (lf 99516071190661) (lf 99516071190661)) (node (lf 855785096552431766) (lf 9371900852629469298742) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14564384921) (lf 1157532866709061658) (lf 14564384921) (lf 14564384921)) (node (lf 3416479) (lf 909809596020375574) (lf 3416479) (lf 3416479))) (node (node (lf 119859250954395) (lf 9371720695450234617886) (lf 119859250954395) (lf 119859250954395)) (node (lf 516153) (lf 9371900864724097204300) (lf 516153) (lf 516153)) (node (lf 778321) (lf 93469293887530) (lf 778321) (lf 778321)) (node (lf 3522881) (lf 1044925281423130660) (lf 3522881) (lf 3522881))) (node (node (lf 1026919682362613892) (lf 8855256902879259574312) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1646665) (lf 1157506477221642248) (lf 1646665) (lf 1646665)) (node (lf 15772246187) (lf 675614719083724808) (lf 15772246187) (lf 15772246187)) (node (lf 3473789) (lf 1071972168223277138) (lf 3473789) (lf 3473789)))) (node (node (node (lf 42333143965709) (lf 9371864802941729341456) (lf 42333143965709) (lf 42333143965709)) (node (lf 61027123585067) (lf 8855274920576303972398) (lf 61027123585067) (lf 61027123585067)) (node (lf 120410953392339) (lf 17247977486) (lf 120410953392339) (lf 120410953392339)) (node (lf 13872528070710259417176) (lf 90168141053966) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 47832447049751) (lf 7600770212876601507868) (lf 47832447049751) (lf 47832447049751)) (node (lf 67624193450011) (lf 7600977394952135344186) (lf 67624193450011) (lf 67624193450011)) (node (lf 122610245066907) (lf 141297579933722) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326229) (lf 738675009471676442) (lf 3326229) (lf 3326229))) (node (node (lf 8117414157133615939732) (lf 7896026205547059920926) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 2105505) (lf 9150548944137946316878) (lf 2105505) (lf 2105505)) (node (lf 1925349) (lf 1157554859894734918) (lf 1925349) (lf 1925349)) (node (lf 3244363) (lf 7748542329347709157414) (lf 3244363) (lf 3244363))) (node (node (lf 127005875364007) (lf 9371846801737359360040) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595131529) (lf 1157540562082611208) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091565) (lf 909801899438981128) (lf 139104396091565) (lf 139104396091565)) (lf 981897981551394894))))) (node (node (node (node (node (lf 13020217476) (lf 1135043458626453624) (lf 13020217476) (lf 13020217476)) (node (lf 1035927981128999046) (lf 7896134297435675148328) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1044953874296242312) (lf 1157555955245629448) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9298240007368016167084) (lf 693631310173945868) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 95118293082253) (lf 9298239956233342550032) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403384971431) (lf 9150485876150976970798) (lf 131403384971431) (lf 131403384971431)) (node (lf 46734814781461) (lf 1157515274120101908) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712016089) (lf 882798990016725006) (lf 16712016089) (lf 16712016089))) (node (node (lf 118208171548823) (lf 9150296715071022415900) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916399583387) (lf 8043708259921224646714) (lf 103916399583387) (lf 103916399583387)) (node (lf 999920078253867162) (lf 882795697723179044) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3424537) (lf 765696606967513114) (lf 3424537) (lf 3424537))) (node (node (lf 52228882915351) (lf 7822257243650597011486) (lf 52228882915351) (lf 52228882915351)) (node (lf 1728707) (lf 9298140911126400680014) (lf 1728707) (lf 1728707)) (node (lf 128658297356482) (lf 141300532723782) (lf 128658297356482) (lf 128658297356482)) (node (lf 3359055) (lf 1044926380934758438) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355901063) (lf 9371648630159615164432) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160359) (lf 8855220876281263800364) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928820162629) (lf 765700456734605324) (lf 59928820162629) (lf 59928820162629)) (node (lf 131407411798191) (lf 7453223273088327909388) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 43432789811215) (lf 6715371531134182948888) (lf 43432789811215) (lf 43432789811215)) (node (lf 12483739828) (lf 9371927869829187059758) (lf 12483739828) (lf 12483739828)) (node (lf 65427317907539) (lf 88520619114516) (lf 65427317907539) (lf 65427317907539)) (node (lf 14020102025499227422780) (lf 111058593857550) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 84628054252200188107210760) (lf 8043618171436002656284) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091067) (lf 9372062984415078187066) (lf 16980091067) (lf 16980091067)) (node (lf 14832853149) (lf 1157518573862993958) (lf 14832853149) (lf 14832853149)) (node (lf 3227941) (lf 1071941381629263898) (lf 3227941) (lf 3227941))) (node (node (lf 270367) (lf 8855364983772758523934) (lf 270367) (lf 270367)) (node (lf 125907840311429) (lf 9150666042126304673878) (lf 125907840311429) (lf 125907840311429)) (node (lf 15503777959) (lf 115459526443090) (lf 15503777959) (lf 15503777959)) (node (lf 3309929) (lf 945849388424118314) (lf 3309929) (lf 3309929)))) (node (node (node (lf 84122371432581) (lf 9150341744470226436112) (lf 84122371432581) (lf 84122371432581)) (node (lf 128654538801323) (lf 9150503889449974857772) (lf 128654538801323) (lf 128654538801323)) (node (lf 44535523106831) (lf 141296640409612) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192107241) (lf 909804098730672140) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10738606220) (lf 7379535382582227583000) (lf 10738606220) (lf 10738606220)) (node (lf 1499191) (lf 8855274924974350483510) (lf 1499191) (lf 1499191)) (node (lf 999917878962176150) (lf 1157555956185153558) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1056893) (lf 81372048703508) (lf 1056893) (lf 1056893))) (node (node (lf 50031738724379) (lf 9372026939125384740892) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341855) (lf 9371927884122838220872) (lf 8523341855) (lf 8523341855)) (node (lf 14967070935) (lf 1157532867782803498) (lf 14967070935) (lf 14967070935)) (node (lf 3506477) (lf 882795695105933348) (lf 3506477) (lf 3506477))) (node (node (lf 95119098552453) (lf 7527046293573482151976) (lf 95119098552453) (lf 95119098552453)) (node (lf 118210990497927) (lf 88520082333708) (lf 118210990497927) (lf 118210990497927)) (node (lf 9150666052579048063176) (lf 17247977590) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3424633) (lf 945864781318471750) (lf 3424633) (lf 3424633)))) (node (node (node (lf 221197) (lf 7379535378184181071888) (lf 221197) (lf 221197)) (node (lf 130303739076749) (lf 9298276000423524368428) (lf 130303739076749) (lf 130303739076749)) (node (lf 130856783569094) (lf 111061479538702) (lf 130856783569094) (lf 130856783569094)) (node (lf 138553767657652) (lf 765696601867108366) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 117110136348821) (lf 9372026936926361485336) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825541145) (lf 9371909859828724056118) (lf 3825541145) (lf 3825541145)) (node (lf 9150562459341049888920) (lf 945844442769276954) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3383707) (lf 1044917585110171670) (lf 3383707) (lf 3383707))) (node (node (lf 51129237069845) (lf 7895990176750040891422) (lf 51129237069845) (lf 51129237069845)) (node (lf 1056825) (lf 9150566957436944203852) (lf 1056825) (lf 1056825)) (node (lf 1827037) (lf 1157540566109143108) (lf 1827037) (lf 1827037)) (node (lf 3293509) (lf 90168141725732) (lf 3293509) (lf 3293509))) (node (node (lf 1324087980348211239) (lf 8855274917277769089064) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 44535120453641) (lf 1157515273314795528) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129722466349) (lf 7748371176069194350600) (lf 62129722466349) (lf 62129722466349)) (lf 3441023)))) (node (node (node (node (lf 13221568645) (lf 6862873421732043227152) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 8855401018067335692328) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416455883) (lf 141296371974152) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 1062926485121253388) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835717) (lf 5829873772398985314328) (lf 112711552835717) (lf 112711552835717)) (node (lf 130853629149350) (lf 9298077843139431333934) (lf 130853629149350) (lf 130853629149350)) (node (lf 119311307530437) (lf 882794047583322132) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153058409375531192) (lf 1071950177184858126) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 100615985488007) (lf 7379454319987958022172) (lf 100615985488007) (lf 100615985488007)) (node (lf 855787295844155546) (lf 8043735281518988918842) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6241869909) (lf 909817295487451172) (lf 6241869909) (lf 6241869909)) (node (lf 3375389) (lf 882790197547794458) (lf 3375389) (lf 3375389))) (node (node (lf 34636696838159) (lf 9297996769550045495326) (lf 34636696838159) (lf 34636696838159)) (node (lf 1459212463857270853) (lf 9372026966613175435342) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 15638241445) (lf 1157552661139882058) (lf 15638241445) (lf 15638241445)) (node (lf 3539285) (lf 91267653353510) (lf 3539285) (lf 3539285)))) (node (node (node (lf 22541666230281) (lf 6715326490739862650896) (lf 22541666230281) (lf 22541666230281)) (node (lf 828755251310133384) (lf 7896026213243641315372) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 121509793849541) (lf 891801246301208588) (lf 121509793849541) (lf 121509793849541)) (node (lf 9372026984762366017710) (lf 7231871351402665394188) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5301985295) (lf 7379472332187444281368) (lf 5301985295) (lf 5301985295)) (node (lf 1482805) (lf 9298276001523035996206) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 1157509776696098838) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980484285) (lf 115456908869646) (lf 16980484285) (lf 16980484285))) (node (node (lf 119307280507017) (lf 9371783744745506291740) (lf 119307280507017) (lf 119307280507017)) (node (lf 12684992669) (lf 9298077857433082495048) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 1157533967026012198) (lf 16980353229) (lf 16980353229)) (node (lf 3211559) (lf 747687706284572708) (lf 3211559) (lf 3211559))) (node (node (lf 1319071) (lf 8043744273325080887326) (lf 1319071) (lf 1319071)) (node (lf 8412634141899923931268) (lf 9372081014206750490710) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642281) (lf 1157555961688080488) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244399) (lf 1062942978467528746) (lf 3244399) (lf 3244399)))) (node (node (node (lf 110511187370117) (lf 7379481334988652527632) (lf 110511187370117) (lf 110511187370117)) (node (lf 24741897609229) (lf 8043708252224643252268) (lf 24741897609229) (lf 24741897609229)) (node (lf 61029271330887) (lf 141297310679054) (lf 61029271330887) (lf 61029271330887)) (node (lf 1007735) (lf 1044912087552032780) (lf 1007735) (lf 1007735))) (node (node (lf 29139004497941) (lf 7896107267041817853976) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639143) (lf 9150485880549023481910) (lf 12416639143) (lf 12416639143)) (node (lf 5973385241) (lf 738678859909857306) (lf 5973385241) (lf 5973385241)) (node (lf 2105597) (lf 738672810448420886) (lf 2105597) (lf 2105597))) (node (node (lf 6107389979) (lf 6862945487022662680606) (lf 6107389979) (lf 6107389979)) (node (lf 17114325179) (lf 9372062992111659581512) (lf 17114325179) (lf 17114325179)) (node (lf 14967038159) (lf 945849391041364010) (lf 14967038159) (lf 14967038159)) (node (lf 3359035) (lf 7748542328248197529636) (lf 3359035) (lf 3359035))) (node (node (lf 125905424130181) (lf 8855220874082240544808) (lf 125905424130181) (lf 125905424130181)) (node (lf 127007486173319) (lf 141303216980001) (lf 127007486173319) (lf 127007486173319)) (node (lf 9150666052579047833768) (lf 738665108095483912) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3539321) (lf 945866980610162762) (lf 3539321) (lf 3539321)))) (node (node (node (lf 352271) (lf 7896107262643771342864) (lf 352271) (lf 352271)) (node (lf 1062952877763674252) (lf 9371756733043346669614) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5436448785) (lf 127554154201102) (lf 5436448785) (lf 5436448785)) (node (lf 69827109511255) (lf 882795691481792526) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 954862087519273109) (lf 6198817663272125448220) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12416639145) (lf 9372026953419035902006) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694811) (lf 1062938033081122842) (lf 67626072694811) (lf 67626072694811)) (node (lf 3326217) (lf 6272631660065350516762) (lf 3326217) (lf 3326217))) (node (node (lf 85835946946058649289785356) (lf 9297942726354516951070) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564833) (lf 9298239989218691383372) (lf 1564833) (lf 1564833)) (node (lf 1810649) (lf 141300398473284) (lf 1810649) (lf 1810649)) (node (lf 3227975) (lf 7748398214159633039398) (lf 3227975) (lf 3227975))) (node (node (lf 100617059377319) (lf 7600959370658021179432) (lf 100617059377319) (lf 100617059377319)) (node (lf 99135754527527676485877828) (lf 882794046778015752) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1639378441399271468) (lf 738665113598590984) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 981891932425502760)))) (node (node (node (node (lf 11074183301) (lf 8043465042451602014224) (lf 11074183301) (lf 11074183301)) (node (lf 26940786647049) (lf 9150566937645734903848) (lf 26940786647049) (lf 26940786647049)) (node (lf 981897982156300482) (lf 1157506477490077708) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 69826438094895) (lf 6051225687487578062860) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 918828891648401540) (lf 8043483061248158040088) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288719377) (lf 8855364992568851546158) (lf 3288719377) (lf 3288719377)) (node (lf 14295916741) (lf 909815645347594260) (lf 14295916741) (lf 14295916741)) (node (lf 8389615707) (lf 1062957271447273486) (lf 8389615707) (lf 8389615707))) (node (node (lf 819742003801809030) (lf 9371720694350722990108) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 4094074909) (lf 9371909862027747311674) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 1044925284308811812) (lf 8389369941) (lf 8389369941)) (node (lf 3490077) (lf 909811795043631130) (lf 3490077) (lf 3490077))) (node (node (lf 86441664369572614550798350) (lf 8043681222930297585694) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 117111747322053) (lf 9298239993616737894484) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876165) (lf 141300801126474) (lf 1876165) (lf 1876165)) (node (lf 3408225) (lf 7748524317148222898218) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1188989886728896521) (lf 8043492064049366286352) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1044936279962452104) (lf 8855274919476792344620) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 121509793849485) (lf 1157540562351046668) (lf 121509793849485) (lf 121509793849485)) (node (lf 9372022478413690945710) (lf 765688910654554124) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 44531361898509) (lf 7600842268271616311320) (lf 44531361898509) (lf 44531361898509)) (node (lf 1515701) (lf 8043618184630142189620) (lf 1515701) (lf 1515701)) (node (lf 119311441748167) (lf 1157516373765963798) (lf 119311441748167) (lf 119311441748167)) (node (lf 115457138711704186634616894) (lf 130849803452430) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7969822190145161576584) (lf 8043699236229295472668) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228341807) (lf 9150512912042392404040) (lf 4228341807) (lf 4228341807)) (node (lf 6376087631) (lf 1044926383820439590) (lf 6376087631) (lf 6376087631)) (node (lf 3326247) (lf 7748398213060121411620) (lf 3326247) (lf 3326247))) (node (node (lf 1351717) (lf 9150566932148176764958) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 9298276025712291807322) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621361843598065704) (lf 1157555961956515948) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3408241) (lf 93466676609066) (lf 3408241) (lf 3408241)))) (node (node (node (lf 110512261177481) (lf 9150368766067990708240) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926403915789) (lf 8043744281021662281772) (lf 59926403915789) (lf 59926403915789)) (node (lf 122609439695047) (lf 91270269943822) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980582581) (lf 765693303332175886) (lf 16980582581) (lf 16980582581))) (node (node (lf 1243039680132481045) (lf 9298077831044803428376) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12819292311) (lf 8855364996966898057270) (lf 12819292311) (lf 12819292311)) (node (lf 14564384981) (lf 765700457674129434) (lf 14564384981) (lf 14564384981)) (node (lf 3219847) (lf 7748515298953851863062) (lf 3219847) (lf 3219847))) (node (node (lf 102265185861787) (lf 9150341752166807830558) (lf 102265185861787) (lf 102265185861787)) (node (lf 12819226783) (lf 9298086866831360507980) (lf 12819226783) (lf 12819226783)) (node (lf 14966972575) (lf 1157555957527330858) (lf 14966972575) (lf 14966972575)) (node (lf 3440961) (lf 8781596025174830497828) (lf 3440961) (lf 3440961))) (node (node (lf 810742502202318980) (lf 7379517376979811090472) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8486430125394151096454) (lf 88519812956168) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726059) (lf 74774709649416) (lf 15906726059) (lf 15906726059)) (node (lf 3391869) (lf 1071967770176766026) (lf 3391869) (lf 3391869)))) (node (node (node (lf 614443) (lf 9371846788543219826704) (lf 614443) (lf 614443)) (node (lf 26941189316623) (lf 9371765740242601426990) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 10805493774) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 1062939679260966926) (lf 8523800631) (lf 8523800631))) (node (node (lf 30238650343447) (lf 6862900449926877265948) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622745) (lf 8043681238323460374586) (lf 12416622745) (lf 12416622745)) (node (lf 121510733439131) (lf 88521021767706) (lf 121510733439131) (lf 121510733439131)) (node (lf 3457297) (lf 8707601877799440515098) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736230924) (lf 7600869293167915466782) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105533) (lf 9372081008709192351820) (lf 2105533) (lf 2105533)) (node (lf 1777825) (lf 1157540566243360838) (lf 1777825) (lf 1777825)) (node (lf 3424585) (lf 882796794349125670) (lf 3424585) (lf 3424585))) (node (node (lf 127005875314855) (lf 8855337967672552390696) (lf 127005875314855) (lf 127005875314855)) (node (lf 110514274869385) (lf 909815644542287880) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057823949) (lf 7748398197666958622728) (lf 132507057823949) (lf 132507057823949)) (lf 981891933633462330)))) (node (node (node (node (lf 10134560903) (lf 6862891436130552741904) (lf 10134560903) (lf 10134560903)) (node (lf 89464347826477860678565896) (lf 9298275998224501112872) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1679437) (lf 1157509776025010188) (lf 1679437) (lf 1679437)) (node (lf 132507192058031) (lf 8781343810401557757964) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2080514063) (lf 7379409281792660979736) (lf 2080514063) (lf 2080514063)) (node (lf 3288670225) (lf 8855401021365870575662) (lf 3288670225) (lf 3288670225)) (node (lf 14295802005) (lf 1157552657516003348) (lf 14295802005) (lf 14295802005)) (node (lf 8523833403) (lf 108859570569230) (lf 8523833403) (lf 8523833403))) (node (node (lf 963870386419851398) (lf 7379508363183486566428) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8389107741) (lf 9371927876426256826426) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 141298250989604) (lf 8389369885) (lf 8389369885)) (node (lf 3440927) (lf 1044919783864991770) (lf 3440927) (lf 3440927))) (node (node (lf 8191210140627843104918) (lf 9371864810638310735902) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111478853765) (lf 8855419057754612645974) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257863) (lf 1157554860700041298) (lf 15638257863) (lf 15638257863)) (node (lf 3514795) (lf 909820591136653354) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110510650499207) (lf 9371657637358869921808) (lf 110510650499207) (lf 110510650499207)) (node (lf 129204361732267) (lf 9150485875051465343020) (lf 129204361732267) (lf 129204361732267)) (node (lf 990904631520952460) (lf 1157555955514064908) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 111225898279995991999184944) (lf 891789699952721932) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 44533509398537) (lf 7896026202248525037592) (lf 44533509398537) (lf 44533509398537)) (node (lf 1482917) (lf 8043744285419708792884) (lf 1482917) (lf 1482917)) (node (lf 122609976631447) (lf 1157540563022135318) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153061708313116862) (lf 7453250299084138692628) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 32437673631771) (lf 8855419025868775440412) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228309023) (lf 9298122893429356281928) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 91270270599206) (lf 6376054815) (lf 6376054815)) (node (lf 3244331) (lf 765702104525652004) (lf 3244331) (lf 3244331))) (node (node (lf 160531650773029) (lf 9298239963929923944478) (lf 160531650773029) (lf 160531650773029)) (node (lf 118211393167559) (lf 9372063014101892137072) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803273) (lf 130852689199214) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506545) (lf 945863682075279428) (lf 3506545) (lf 3506545)))) (node (node (node (lf 7379454317793297612932) (lf 7379517363785671557136) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 95119232770189) (lf 9371927868729675431980) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071978770998051014) (lf 107762944606222) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 138555109966036) (lf 882787994900283406) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 117108257235077) (lf 8043744270026546003992) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825655833) (lf 8043744286519220420662) (lf 3825655833) (lf 3825655833)) (node (lf 14564368585) (lf 891801247240732698) (lf 14564368585) (lf 14564368585)) (node (lf 3449251) (lf 909809596288811030) (lf 3449251) (lf 3449251))) (node (node (lf 119859250970779) (lf 6715398556030482104350) (lf 119859250970779) (lf 119859250970779)) (node (lf 516145) (lf 8855401037858544992332) (lf 516145) (lf 516145)) (node (lf 761945) (lf 141298653675562) (lf 761945) (lf 761945)) (node (lf 3547567) (lf 1044925281691566116) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682631049348) (lf 9150404808059149271080) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535120453701) (lf 725162012505718792) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071986469458493610) (lf 693629117324804104) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3506557) (lf 115456909164626) (lf 3506557) (lf 3506557)))) (node (node (node (lf 42334217707533) (lf 7896134284241535614992) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026049810447) (lf 9371783754641110941742) (lf 61026049810447) (lf 61026049810447)) (node (lf 117661972979906) (lf 725162013311025172) (lf 117661972979906) (lf 117661972979906)) (node (lf 13872528070710259417144) (lf 765703198936973326) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1252047979033067543) (lf 7822131141761518780444) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 67623924883483) (lf 8043699252721969889338) (lf 67623924883483) (lf 67623924883483)) (node (lf 122610245001371) (lf 747687708901818404) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277079) (lf 7748380193164053757978) (lf 3277079) (lf 3277079))) (node (node (lf 8117414157133615939724) (lf 8855256897381701435422) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1153025970829459616) (lf 9298122896727891165262) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 1876163) (lf 1157555959406379078) (lf 1876163) (lf 1876163)) (node (lf 3293515) (lf 909818392113397798) (lf 3293515) (lf 3293515))) (node (node (lf 127005338427527) (lf 8855355982071061905448) (lf 127005338427527) (lf 127005338427527)) (node (lf 1044953874296258756) (lf 1044923633363648520) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507057627309) (lf 909801899707416584) (lf 132507057627309) (lf 132507057627309)) (lf 981902379597906006))))))
set_option maxRecDepth 524288 in
private def p32840 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b343688af10da62bbc1bd83710b02175c2e990d70a6a16ac2d785ad13c22b4411b8231008a0a441044535a1c62b242be86d10d9e175c32f85810d9a17542e985e10da615d42b890df0b92171c57484a10876183429a8ad295d301e436687f506ee0dc424b82ad061e2ba402290f180a2001a574c13b0d9a1b4457886cf15e61b0c2ba837d06f604e420088c503560bac26a86850f8a1f1c36e86df0e221f5c3dc8ae902a6248c877c51f063e05d2574c6cd0da62bbc3678af30fea1b0c57484830a260efc3558adb06c611a432250dfa1be36ba871c57d0da21b3c2eb90d70cbe17543668af10da62bbc2b8856b06ee09a4871860d087e42c424b8ad10a0616b457490ed9b6a363c2758d9c95932b24875c57d0da21b3c874c2c50cc12b2636886cf21d22b242be8660a1d317542eb857d0da61b44367857106ee09a4306843f21cb127c32f4ac98afa1b44367865f002217542eb86cf0d9a2bcc2b8856b06ee0dc407080e7118a248c872830f0a122b2457481470d3633f2872c6cd0da22bc426a82eb019a06ac3678af31246147c18f813b02e61c4436e8705025200b41be90e50bea439e0648094a1cb00b42eb857d0da61b3c366857506f61834872843b080e08dc568803513c114d636686d315de11b43678af30a3601e43688af10fea1b0c2b8837d06ee14d48738923010e022c0be8865035a0a8c156800702a6054486d8ae91306231429d84d50aca1e6c37087bb21be1902873c51b0d860ddc1b881a9063e1aac3ef86e30e2e05d409d830f055914d636886cf0cc2197c3668af115e61b0c2ba85710ad6033480580e101ce140c462892315d206ac26a831f212614d429b8ae715b60efc26150e5a1c601e42d580cd0d9a1b4457886cf15e61b0c518831d0cbe198407080e7118a248c0d582eb09aa147c342817720ae1f12871c6d10d9e1b4c2b8837704d2181c30685810baa171c21f90e1872e197a31acd55187a093c68d46338c6a160431950df8d9a1b4c577856b06e2183c148846514ee185456d50dd861a0ab286dc57506fa0dec09a801f027143666c384491b85435e2cc8ffe96cf1b4c3688b670bc62ec286ac6d30d9e174c30250d39b3e19446dc50d18b4642e2867c5af138d43362ba80150012101a819c72d0dd31f4437447378e6e40cc1dd50cb86e200a414550c9898242e2863c027217143163298da0a1871644860c6d30d9e175c30245358a2a14d484950bf838a08ba85ec6c9099614d42b250bba12a1d5a85cc38307b5424e8498176a13315ac3669098a16f0dc42b581a0a13b0e5c2004c8787021524643909d0af2103c26f83b2a16b07c411750b3985630b41bf50b1872e14a421f50af8b7216f42c3464d8da61932643c5210a460eca642cc87190a0dfa856c40f08c142ae3aa8368a1530d2c853c3510559429631d8618a13b42742bc50a3845e08dc2d08208a1430e041d847538ea60da284fc1c5046d42761f98460a1370e0c1e18006a133118423385d90c5d425e37287a0a12b1b7c3e350938aca1c443ec8796a0f741ec0b750918fb21d0a847c5d90b0d42360d88531012205fa3cec7d90f151e16371879d0ac91d1e28d85e904ba10b43a3879f0f091d4e3a987e38fca1f8a845c23500521012684cd091a0e0dfa844c58d0761421e142824aa10b169c2c34c21984630841bf5083865207141344d219a42348c1bf5081836641a42ba837ea0ff1f243a4507d86520dfa098c1b3026141ee38b83690dc61d6a83cc1af0366226a692cd251a4e0dfa83bc387092e120283ac2c1055541ce1cc8586a0e30b1c3d8506f857a03aa836c2bf055141ae0d984e5026d41a60d98136a0cf0d2c1875065835e0d340cd50638b46161a830c5db0b0d416618f9058a0bf0bb416e44a9870a177420e44a5895212942b2505d8936120282dc7e50e9d0f4e1c183d2a0b31b1c28f836902ee1d5482bc7d90e214156365864320a70da43dd87bd0eb141461c083f507a5413e12f8092a09b16642c347b185f60ab2399c2c503bd1bfe39987b10dfd412e36986cf0d9a2e543098b8ca09309ec1418c5ca08f15c400f8007001e41160048442a0870ddc00d801504e141061be8089018d279e36986d113d2278c2d689e6a05b40b41dc503f8f261dc281ed00d0e5940ee6c7903980ee354a813c6d30da2409a36dc6db0ed140de36d8736a06b1cdc1de90338db61dca818c20b042a083c6058d1f001a076a817c6d30da2171c2e483dd04160ee40f4902d8ee21e4c39a502b87ba0f8c1f58d6f1816003c1d75029801e001a575c6d30da216c42d98aeaa04f16c42d98ba68efb1f043be50258db61caa811c5970b0d405e36986cf202d40861c2801508660eca3c4cff90f11406636986cf2031407e0748006a03b185c3098ad6a037007c003501984c2181a80bc4310c09405614181eca027005400350118af61b4c36885750b3e10042e8500f892e197a806c7d10e45402e36886cf0936197a804c03f0191401e2d78d8ea00b19ec55850038cf640063398b929fff1b4436782bf0cc11dfe3c9877e9ffb364c7fdc0771aad3fe63e887609fef11f432f4ff588420e527f9c6d10d9e19827f8c2a50cc13fbe3e9876c8e7f1f0439f4fed99ea364c2768da09fd72e243098b829fd316147f3c4c109053f962f385e917653f8e3e9872e9fc31b4c36682870c5d) (ReplayFast.packedGroup 6 0xe242218401011e441236bc6cd0da22bc43698aef0c7e27842d785351b561b562c586d68c7f158401686cd0fea15d41bd863f0b56101c2028235073600a4003463f8c7e14d42b88dab0b7a1b5c1cb86d508851b5e36886cf0cbd1b5629a863f1b5616f42dc820b083e158401683dd0d9a1fd42ba857106fa0dec2428397213a35ac21e838f0ec21d8c36a86d70e5a1bac56d9109194204e425088c50242161c66284112191442636687f5220700440034adb8ac20f7429a86cd00520f0c01b8c731a762b6c05481e48c7f158401685350d9a1b4c57786cf15e615d42b885e5221e28c487f88650c7e110c203840100f2023c04885ab124619a436686d115e21fd42658ae7078e001a334c6cf0d9a2bcc18f851f0da62bbc23a82a3035a1b4457886c306fa19a2880c6cf0d9a2bcc18f851f0da62bbc23a82a3035a1b4457886c306fa1334334c6850f8a1f1c36e86df0e221bd43cc81750182159409d818b216e260a31fc6cd0da62bbc3678af30bca28c48878561005a1b4457886c30aea15c41be837b06ee0e241cb8add099a145c31f85ab0d0a1f1436e878b091a033409c88c501a2440231fc6cf0d9a2bcc1cb86d107321b4c5778561005a1794518837b220608da2b0c5350d9a1b4457886d315de1b3c579857506f615842d585af13c218fc6018407046e17942f1859b14622b4c0e283970cd118fe36686d315de1b4457885610b5e278402880450c7d440e0e28668a1bf1b3431fc7f5000d158629a86cd0da22bc43698aef0d9e2bcc3fa85750ae20df41bd863f0bca178c5188ad3221e442c881844300f202240488865124606b4151851f063e158437986dd0e2205d40bb80cd21be13544629109222f411c09a510f8d9a1b4c57786cf15e6179451886d115e21fd42ba837d06f60ba417582e5221e27844628ab5217e04e483480dd004a001a885c6d10d9e442c600910d8b16197a885c6cd0da22bc456e84cd0d9e2bcc36186850f961b8439d87c70dbe1bd43698aef0c7e178c56985e5146214d42b88377221615842218271073206dc10f8669038a27822b0c079011221940d685608c7f14d436686d115e21b4c57786c3180636ac1fd910b0c7e1ee436f87c7221e443456e84cd0d09443636686d115e214d4601910f1b560fec1fe8d6b1afa0f74242910d099644561dd9113872644467fc876aa21f0ba417589e100b22312886c535180636ac1fd86cd0da62bbc885863f0f721b7c3e386d115e21b0c342463f8d9a1b4c57786c30ad6191431f84690c1e119c56d510b85420a8c4f0805710c9442636687f50aea0df41bd813920d2100406f9105804e001a881c5350d9a1b4c57786cf15e60e5c56985e318060ff46d550df827614d436686d115e21b4c57786cf15e61b0c2b8837d06ee03340be89230d0a43e40b187c70bca178c36f8a3115a61bd4221808910ca0a8c2b0c475018914d62c885350d9a1b4457886d30d9e15d42b886050ac2437c26684d109aa2b7456888c5072e12840708660a1fb13c46c550dfa1fa033486f85e10d9a1b4457886d315de1b3c57986c306fa440c49181a90a3e0c7c87c86ab06ca0ba417587d70fbe278446286dd0dc61edc38b864502ee11c423a807915a2219402c80caa20743f406686d30d9e14d4302860721be178436686d115e22bbc36191030d0a1f143e387cd0dba1b7c37187d70f721c2c88288c5035604a401690ff10ca441e15184750c89441636786cd15e61b0c06d80d915ba2ad428b831986321aaa881c2eb05ca231406c8ab4a1fb1b4c36785350c0a181c366857106fa0ddc87e9101924602440c050fda1be178436686d115e21b4c57786cf15e61b0c2ba837d06f6147c18f86ab21f21f5c1b282e905d61b744f088c50f6e04e4322805908e22b4287cc31f0a3e1a143558ae98f8a1b663ec87d68ac31b4c36785350c0a181c86f85e10d9a1b445788aef15e61b0c2b8837d06ee1b644f082e9054243e406690fd0d0a1f143e386dd0dbe1f5c3dc86450ac211d43558865063e022457450fda1f2033436686d115e21fd42ba837d06f6134426a8ad1118a04e486d804f000d43e636686d115e21b644f082e908ee1b3c86f8af30d8643f487c910122061a1287fc37d21fd440e36186cf0d9a2bcc3688af121be11dc36c89e105d243f487c8add0da62bbc15085350c0a17843fa85750ac6132c268864515ce2b443dc83970dbe161c39c83c5043e00b420051018d9a1b4c57782a10da22bc417486cf0a6a181430390df0bc21b0c1be87c70f961b7c37087b90e76191410f8475005a219487fc089019543f626685170d0a122c3ce87c4a1f31b6436986cf0a6a1814303824d21be1b3456e90f90936327a87cc6cd15ba1b4420f86cf0da617441ee839721f243ee1578660a1f343d48058c90a1eb0e343b4902503851b6636986cf0a6a181420f8607049a437c36687f50da2082c32f86610b0e121424b82af038a1b6c2d086d921e943de81e81eaa1eb0dec1bb83711a3e193c69046d983761c8c39486d50db21cb43b3839503d634aa36dcd191ad21b6c0dd50f38e521cae3c987668db71cac36d8394a1c716e42c350df8a6a1b343688af10da62bbc3fa86cf0aea16ac2d785ad13c22b442c886070c0a197c564839707fd1c36372870c95d306044914ac98da21b3c1bd85870cc2169c0e282308a6b)) (q (ReplayFast.packedGroup 6 0x15ac1be837122190cd686b86d10d9a2dd43698b71220228142d78d190ac63f841bb82710ff615ac1be83710022001c19a910d8276443c69c820d1802007c8864335a1ae158c7f086cd0ff60ddc1388011000e03343688b750da62dc48808a050b5e2f2c15082e900f209ac3678b770d8615ac1be837119da05e418689391606055c18f907b066a087c08781a2a21f1b443668b750da62dc48808a050b5e33b42b5837d06e20094886ccc3033e31c40c1899ea21300bc6005101a1ae158c7f0837704e21b343fd90d586f608dc11890c38042422e00480069fc3435c2b186cd0ff61b445ba86cf16ee1b4c5b8837b149617946d585ad0b5e2cc45028af121e208da5b5c59903b92d762ed8fe095e315d41bd804521152bbe014823495bb0df402b80ca95a7163c36986d10b42088c2e44ad18c9e1a9a55ac4cb0d09158e36986cf06ee182c2b18591218228c686b826893c30e444e1d0f3037d183636886cf0b2219822b1c0790d9e1b4c3058563005a098c2f086cd16e21b0c2b583710b22181486a85d50c1a24e4043887d035a0a8c23a80c50df20a4423286e315222d643df86150c81248e38887d90e09158e36786d30c16099c36886cd06f6248c11b8a050b22158c33049238d9e1b4c305826300f217843668b710d8615ac1b885ab0b12181486a85d50c1a24e4043887d035a0a8c23a86450f7e1b8c37c80c105221194432ca9101522d62306c6cd0d9e2ddc36185710ad60ddc1b881a90a3e0c7c35587df0dc61c5c0ba813b061e1424581814716d5158e36786d30c16178436886cd16ea2ddc5b886c305d20a842d7860d010e24e428f831f21f21aac2b187dd0c8a1eee37087ba8c1b1b443668b750da62dc42d782a105d218342f086c30aea0df41bd887d012a11d432287b90dbe1f1c34284cd09aa2d7446c80e70271183636786d30c16178436886cd16ea2ddc361857506fa0dec432808b002224e430680090272236426a82eb21f1183636886cd16ea1b4c5b885ab0b5a4334598460b8c1a15f430548658bc21b443668b750d9e2ddc3698b710d8615d42b8837d06f60ddc432800d03a2071c00b8abd140a04e40c082e50b5e236449c84d521f121961bb87f5a18609a23e5c377000e074431fc00904e102760b0824d0bca01ec04e8c3c8ba317442bd85ce85bf03d410f80f70c7e033416f86d30da21b3c36686c30ae20df41bb8779138a27044e185ad21f21a1448587c703021b7c3dc8645053a0a8c4ae8087107d1de607a856b06fa0dc40d1473b97ea2fc41f18c008cd31a141f887cb0f7a1de231fc6d30d9a15ac1be837108e2068c4e045358036003c11b421f8c7e1b343698aef0da22bc42b08ad10b5a134423885350d9e2bcc3fa86c30aea0df41bd821f0b1619843348a31053a179418e86450f6e1ee436e86df0fae1f1c35586850a3e146c175892315a62314073873a8cd3087c2c586d10d9e1b4c2b085c70cc216842e8863f0a6a1b343fa837b06ee42fc0e2802d04e2002433488c501c21b6a334c0790d9a1b4c57786d115e2158456885ad09a211c436182eb0d0a1f1c36f866903561bd4491808710ca0a8c062466980f21b343698aef0da22bc42b08ad10b5a13443678af30d8643e433485e310ca022456946dba1b6001a10fc63f090a1b343698aef0da22bc42b08ad10b5a134429a86cf15e615c46d585e50bc628c4569821f088601e4044809110ca248c33482e905ca278455a81c50db5087e36686d315de1b3c57985350da22bc42b08ad10b5a36ac2f18ad30bca28c431f84d10fea15d41be837b093e087c03c808901222194491866905d62b7210fc6cd0da62bbc3688af10ac22b442d68c9f0d9e2bcc29a8dab0bc62b4c2f28a310fea15d42b8837d06f60ddc13881811246087c56ec8c50e77445c09c421f836e1b343698aef0da22bc42b08ad10b5a134436182eb019e1a1455a87cb038a1b844f0873b054200d410f463f8d9a1b4c57786d115e2158456885ad0a6a1b3c57987f50c7e2b748218a310daa17946d54add8b2e0ec231fc6cd15ba1b542b885350d9a1b3c57986d315de1584568863f15a6110c03c86d115e216b43fa837b1b5617945188089011e0244432892322020ba417582e513c2231455a81c5046e0104003463f8bc60e2c6b545618da21b3c2ba8561005a18fc36b910d080d1b5e36886cf0b2e197a31fc6cd0da62bbc31f8ad308da1b3c57985e30a36158401686c30aea15c41be837722120e2436b84050b56443c43282a30c8a1edc36e8781085a01e403e8923093e0602887c561005a437e1be80c88daf44241cf86d721bd442636686d315de1b3c579863f15a6178c2b0802d0a6a15d41be84010dae443c88480cb187a219403e90df01ca248a884d109221f1584016857508021b5c36686d315de1b3c579863f15a6178c29a857106fa0dec6508139094223140908cc52217130408e51098ac200b42ba840122121b5e36686d315de1b3c579863f15a6178c2b0802d0a6a15ac1be837b06ee0dc401383c7034642046628ae7130603e4462463f8ac200b436986d10aea18fc36b8397080e43fe8088adb8b16172236bc6cd0da62bbc3688af10c7e27842d782e90ac200b429a86cf15e61fd436185750ae20df41bd8add099a145c34287c50dba1e2c36b85e5146243fc432802f118a04e483480cd091a) (ReplayFast.packedGroup 6 0xdec875887d222f0b1411b4a918b222a42875c0050e9e43fc36a886501b2440411f837b0c1a21f411b823503f243ac82649399ade10846cb487d8aea101c36687fb10fa178c49c8dab01b716bc4fe40d98da21b3c06d80d90cc5443e0198c008dab1b5443248eb91d619cc47151018d9e1b342ba837d06f6440401380c920d2223447686d5221b1b3c36686d117861b4c5e08575080e2d442d680311801440636786cd0da22f0c3698bc10aea100436a893916a143fe010801f1fc30dec1b882c116c52dc636886cf0d9a2f0c3398bae95231b44367866101ce197a432c74f047e1b4c36886cf0d9a2a445e08bc3129611b40d4851d16e2008c00f886514460ba42d78fe107c31b3c366856b06e20df40d189c50da22f0c361857507fe31c46b48d7b19862d440c883e10aca1a1484a87989fc321945b886d300021b442e88043058203aa5e2c5e714d521965b88fe10046008436786cd1522252c3698bc1000208fc368856b06f60dc41188bc5008a162c2e38865111a167403e829308ce30fc82dcab30c2a2e527f0c001058a1664075804103b92dc654886d10d9e2dc45e6c2c516eb16643304b71800208fc86f80950fea1b3c36686d317820df41bb80cb04e22234535807f0bce30f23fac6d30d9e0ddc3fa860a95231d3c000823f06f60dc416080eb14962a4400f8b6385ba0aa219ac6d30d9a0cd2548ca4b0da21b3c1be837b06ee0dc4840802702160424064821f166215d420086d10d9a0dec11a8a91169e288444580330e752a462ba84010da61b341708a910e7624e450e803311112a4636986cd0d862d2c4fe89331682178c2d784cb21f1292e1bd837706e200840129080927316b439d8d6911b30f946bd487d8da61b442ba84010ba21b345a788eb144200d439d47fb8da61b442e886cd177e239c50e8b4b0b66158e01a8c00866b178c2f48a64847f1b4c36886cf0d9a1fec19a823f013a162c2b1874f000e21942e885c92022198432f803f01ce0252432cbc5012a1b562c586d10d9e1b5407386608f6b1b4c368857506f608bc20085a10b8d1d3e24f86d68ac72d8c04e8079066a16ac86b86d10d9a2dd43698b710d8615ac1bd87b521b623640d584d50d0a1f1c36f86f50f72158c5e2887d054611d406280c10c8600b4307822f005207c423388648ac70cd42c590d70ac61b343698b710d9e2ddc3a785e514960ddc13586d106e217242c085a10b3a198449c82a5140b0a4c125493986ee435c36883350d9e1b4c3668b71140a0a845ba85ab16c61b0c3da90db11b2135434287c70dbe1d5c0d5856316ee1d3c2f28a4b04d615c41be821f055a08f41868a9102fa0cf449c831f06d12d8e366823f0ff61b445ba82e9140a2d8c0034bc586fa00f40644b638da21b345ba857506f60bac17088d9043e010408490689663162c3304b03872a267e87981c08f7f1b4c36885a1045217223a7c74f0f6b08fc36687fb000d1d3e3a787bf004a1ed23dfc5631806435c68d86cd06f62cc23dac3350b561b4c3668b7106fa032443e82a30d8611d432287b90dbe1f1c3688b7506f60ddc1b8908111b2135417586848e9f08fc19a85630d9a1fec36886cf0aea15ac1be83710046007c6628c730346267c2c581830cc2197c67882c10db6236407b80f9043e2d8c15284c5060311f40af409d847e0cd42d590d70ac61b343fd86cf16ee1b4c5b886c30ae215ac1be837706e209c4525829d0bca0c7431a8bcd04722af443e809d08ea24e4322817f0f6a1efc09d80070dce1b8c3a786f9178a00b400f80c3198a068c186899f1606063c1804bc5a1ae158c36986cd16e21b3c5bb837704e2292c2f28abd10fa30f47f08c02966308bc69d820d14092af61be80c6847f0cd486b85630d9a1b3c5bb86d316e21b442b8837d06ee08fc55e82711496179461e8c030016060449c807b10fa012402585d0957b08fc19a85ab0ac61b443668b750d9e2ddc3698b710d8615d41be837b00f200240088c03178a04e42f288d91496135417580850d0a21f43e782a308ea0314372c6e50df508fe19a85ab0da21b345ba86cf16ee1b4c5b886c30aea0df41bd802d20b6004409c88d909aa0bac11f887d010a020c52589390bca43e211fc6d10d9a2dd41be837b005a15d482d80110272236417584d503560cd486b8abd140a08bc2d085ab0d9e2ddc3698b71054611d40188b310b7a43fc525808b12720c7c1bb856321ae09ac19a85ab0d9a1fec3688b750d861a142c387c7047e090436f8a9116061d5c19b8368a1ff1b0c2f286450f721b7c3e38684a0b700b486b86cd0ac61b3c5bb86d316e20df41bb82710196292c43e85e5187a3f860598c72957b00b486b85630d9a1b3c5bb86d316e215d41be837b06ee3f8413880cb149621f42f2802f1a3630f446c81b900f604e455e80e312713f86368820b005a0cd4369801521fd0cd686b85630da21b345ba86d316e20ddc7f08271220228142d78335219a00240428b31180200cc43e43358da21b345ba86d316e2440450285af21ae34643fd8007066a007c0128c01041a34e219ac6cd0d9e2ddc1bb856321ae3f8413583350da22dd43698b71220228142d787fb000e4434676830d16060c5436d88d909aa0ba411c86c30ad60df41b881a3133e0ce4342830120b61f0a886d0d70da21b345ba86d316e2440450285af1a32))) (q (q (ReplayFast.packedGroup 6 0x4c17584d50d8600241bd8743046e16ac34287c70dbe1d5c3e186e70e96162c7f9815113822b6c0f08295043e03dc19f82ca82a302fc36986cd100a001c00880bf0d9a1b4c40280072136435c05f86cd0da21b4c5df803b11ce0bac26a86cf0d8615d42b8856b06fa0dec1b88009002a1d0c11b85ab0b161a1432f87b50f8a1f1c25086dd0dbe1c443ab8295055a0544885819e82a31b34369803b11ce06ac03c86cf178204ec0a890ef128d0a5656d86cd0da21b4c5df803b11ce0bac0d586cf17821b0c15281ef164a2ab418a833706d20a5c14a8889010a29923a1c015001200ec36986d10aea1d0a84dd0d7017e00ec36986cd100a1b44367837b0cc2162c0038009219a08dc3fd4b8f8eae0da256dc6cd0da602fc40280070da600ec368857506f6004c0048015045e1d0e3fd90cd0802167c56d46e18b1a171a227c58f0b0d09662d58684843b1a1485d8368817f1b34369803b11ce02fc36686d10da62efc1be80c9003e008c010803f007a036c2e89131198502fe36686d30da20dc4444821d017e007c0118021008a09642278aad052616742c585c6889f1b34369856b06e20df40d189c10076113c47342598d9a1b4c444821d017e01145a584730ad60dc41be801f034627040108023005a00ec473837b046209641458aad089f02948988c4e84b306dc36686d30076239c0d580790d9e2f0411c825f14ca0c7414d8259018a1d0c3ec86f283e31b4c36690990c6502fe10e86cd0da6222401d88e706f6042405f8b4b006211cc3708b8f046a1cec0f881f92132113a5c7c6d30da21b341bd859d0b8e15f42c790b50c5d1b865ec8bf50da61b342b58467180e11445c740bf8d9a1b4c01d88e711120874084857508022bc42dc80010ad60dec1b880bf089e118484c843303e20a2c04b825f045d113e10e86cd0da622243688bbf0076239c26a81ab00f21b3c5e086c3171e1ce4556863301520a5c63a8c650182113c22486f718d21b84219879b047e146c2b247398da61b341b881f105160a4c2ed862c8213000436986cd0da215ac1be837b06e2009c01481a3046a08bc4e0859f0b1e04242e38bab213603e45c780a7189d087636686d31112000401d88e7035601e450e802f053e44dc3fd821d0dbe1bd4062846b171e426c05f421d853e00bc36686d10da62efc17584d5035615d43838739024e03d489c84050b5608740f09130a273000436986cd0ad60df41b8909b171e2f640d180a7138144de36686d31112287414f803b11ce00bc00086d1177e0bac26a81ab00f2007c011802100c644dc06286f50dbe1c1c8988126a26f1b3436986d10aea15ac237846b047e2e3c230846708660ffc2ce8adaa26b435c1175133835604a406287070f921bd2898c6d30d9a15d42b5837b06e2132416e8bab01f6087a849c5710c1a402c2c88bcb8b2e10f2084c6d30d9a0df41e68023078e2e3c0648b4b111200c40538bd8817f1b34369837d019222242ba856b08d611cc2378b8f169608fc2308433080100ee03c86cf0d9a1b4c5e086d1177e1b0c1be803b2262436c081801f0212042c5e580cd1382087c5d580c9128e069c170833f099614fc33988890a3e0c7c82c9093017e302a898d129225f1b4c366912d900a001a895c27f1a7944a62ba837d06f6004400481389797036486d403b86f60ddc1b89081001201e436986cd0d9e2f0440286d1177e15d41be837b026a033400380410086040c01d8a1d0ba2036c4e0888905d22f2c6618c71053e063c0c1905919da05e44a351278bc21aaa892c4ad1755448e1758681025244863e6911f8f3e1c2a6b3c3e31ade12ac6b3510f8b62443a88ec51f0ac943066bd8d8f089236ba46cc31f02ed1cee46c873b1ac60fac6b44bcd8da22f3206dc6d30d9a036c2d690c081b71b4c36680db1695427e1bd909ea21316bc884511b8da61b3c2c88606a1db1c1c3e4879897e31b8437b41038ad60df41b8810303452f3636785910cbd2f163f2871a968f0b04331487d8da61b3c36689c50bc62702306c60d0afe446236ac22116d518363a7860d00161b5400348658b164462306c23f0da61b4436786cd0aea15c42b5837b10fa10048748bf111b22d2c5a788650b22183430285d5058a08dc80589fd0a0616bc8768b4690cb15d42008bc521d21b44367837b179a219246cc73b07da236288bcd7d1b3e12ac6dc4bf190fa43a42ba8401047e1b4c36886cd06f62fc46b18d6907d62d2c5a78bc50b5e35ac4fe91170c1943a62ba84010da61b44367858b0ba243a43da4bc58da61b3c3668b510bc62d2a43ec87d0706446a19ac6d30d9e1b3419a8bc51781446e2c586d50da21b3c330901f0cbd446636886cf05821982880d0fb038143ce160860ca1d706ec87983929523032c444487d87061b5411f887d152243ac87fc0dd000d43ae36886cf0cc6037c00348658aea101c36986d10d9a21946d58bbf169643062d98a1c95231b44367837b15222f365e68236952315d420386d10d9e1b343fd88650bc62f0c5a888ed0ac7288c2d6856290fb0e0c36986cf06ee182c2c8860d21820b14881826890cb15d420386d10d9a36ac6b58c0307da036c5a746d5847e1b342ba837b0e9e219487f91010daa101c06c8a9110fa00a411a87fb0bc636ac6b58c031a7608541f689fc90fb219454880d90daa1d3c87f9101047e) (ReplayFast.packedGroup 6 0x1b4c5df8683173213343678bc1016e02ec09d831f0a3e06a40b088050d8603340058173000e03b4388804100861b7450e80db0f8a0ba43424683816e02ec36986cd0d062ed4280813b016a1b3c5e0831f0a3e06a401d86c30aea15c436d84a1019a18340b984430e2e178437187df0d551b6e07a86d30d9a20142ba856b06fa0dec1b8800f000e008c0d184c513822eac07c88e7093e04d205bc6d30d9a02ec09d80b70db62e6205bc6cd0da21b4c5df837106ee0dec05a80f52102239c17584d506fa00ec06588890d9e2f0418f851f03521b0c2ba80d1016e05cc36e87130e0a1f1436f81290d0a1e3401885ab091a2d2c1c484068db71b34369837106ee0dec05a80f52102239c1be803b0196222405d8683176a140440285750ad61b6c00387070e8600bc50e8109098a1de45d580f913811d0e36686d306fa00ec0658889016a03d42ba8bd5227201f484e809c8e0f1b34369837106ee0dec07a908111ce0df401d80cb111215d42b58b4b0ff600c40848bfd098a44945fa46db8d9a1b4c1b8837706f602d407a908111ce0df401d80cb111202ec3418bb50a0203a45a58031181e194c5fe40e98da21b3c2ba8571073e101c25080e916611a0e27480bb016a03d40b0856b06fa0dc40d18158867b09a4303419385c20cf41b440bb816a03d401d86d30d9a15ac1be8371033e270405d8bb5028214ec60f819311ce03dc10f8683019e2b0c67e86cf0d9a1b4c5e0869b0db51a0e36686d10da62efc17584d50d9e2f0418f851f035200ec361837d02e61c4436e87050f2e04a42b2802d017a2a420c9c6cd0da60dc42b580b501ea0df40cf89c102821b3c5e0831f0a3e06a401d86c30aea15c41bd8135019a05cc38b860d0dc61f7c35585e10e9e110a05dc0b501ea1b3c36686d317820c7c28f81a900761b0c2ba857106fa0dec0c9868311ce04d406681730e2e183437187df01761aaa341c6cd0da61b440c986cf0ab62e640688b471905156e36686d306e215ac05a80f506fa067c4e0857501f22eac29fc47d098d0ace2c8844284b311f4250419986ee09a436986cf047e182c19a863483271b3436983710ad602d407a837d033e04f44e040bb8bc2110c2b8856b0b2e0a5428340b58d9e1b343698bc1063e147c36180b50dba1f5c8938193016a1b74388803b0da61b3440285710886066460d9047016e02ec5cc8397169506660cc86cd0da600ec1bb90d704e229940c9880506fa01ec12b88891966411c06541998d9a1b4c05a86dd0fae1b3c5e0831f0a3e1b0c3554193a1ae00ec36986cd06ee08fc0c9827114ca0cd40408c3c8327435c01d87f482571104083c335047d02fe17282b2816f1b34369837d0076032c44487d70f161c443678bc1063e147c0d486d1177e1b0c2b884cd0d56178405b88d9091a01f41c48443013902de36986cd0aea0df41bd80cd01a202da05dc6cd0da60df401d80cb11121b3c5e0831f0a3e06a42ba837b02ee2f540668031016f04e447340b58d9e1b343698bc1063e06a401d86d1177e1b0c2ba837d0e0a1f1405a8ac3016e239c26a82eb024e049401680d101962e64444802f006228745a580bb036e0714532807b017e096420340bf85360e241cb823f08de1d1a05dc6c306f6096411b40b78d9a1b4c05a8ac30aea0df41bd80b7058204d205bc7c500761b3436886d3177e1b0c1be80bf1756132c05b888901961d2c095805300aa28742e882e91876327c3418163032502de36686d10da62efc05f8bab09961e5c38e86cf1782147c0d4803b0d86041c1ae82e905c2287410f855b020a04ac4e0853f0aca066405d80b717a9041e3e286cd0da602d456186d1177e02fc5d584cb020e1d543678bc1063e06a436183690d0219cc10f810513820ce436dc2a51649156e1be837b0aea04e486d86cd0da6201405c41078da61b34402857506fa0dec1b2829f0536287453281070272013436d41078d9a1b443698bbf0d8604ac2ad8684817f1b3436980b515861f143aa86cf17820c7c0d4803b0da22efc361837d020e043408589c1043e0b8419f8369017e04ac07080cb17322224266829f05361a1450e8a650ab716ac84f40bf8d9a1b4c01d857506fa0dec09c87430da61b34402829f143a02e60268006816b1d5438e87050d9e1b343698bc1063e06a401d86d1177e1b0c1be82e5017e239c383855b099613342688bab17322d2c56d8107021a270410f833f06d2031c44480b501712b6e36986cd100a15d41be837b06ee0dc409a908101be010c00340b58da61b342ba837b06be0a7c05a8a1d033201644e0810720d102e636686d30da22efc38384d11696132c5d5855b0e0a02fc47382e50eaa1c743678bc1063e06a401d86c31836041c08689c1043e0cfc1b48199053e02e450e805917a91d2e029805501b5064e3cb871d0d9e1b343698bc10a3e06a401d86d1177e1b0c1be8673043e04144e0853f0aca064c05b8743818e2222383c6cd0da21b4c5df82e50d861f143428705017e239c2ba837d06f61c1c09c874b0e852ab65d587c38ce6087a3a5c04f009a036a3a1d0db225d1c1e36786d1055e00ec2b886630c1a1b9e24f90f3088502fe17281a909aa033c092403b80761b3436980bf22590b2e36786cd0da62f0428f8517128e039c5cc42958da21b3c80741518f921c1a01dc6cd0da21b4c5df803b11ce)) (q (ReplayFast.packedGroup 6 0x15c41be837b06ee0dc40bf81610dce0c3c86b80410af6169c2cf86610cbe446411882af054a121410f8007013a093406c823d04e2107c1d285e10326066469c84cb03c6246a0c9c03b0da21b3c36686c31442244c51189d30352147c18f829903261aac36c8754833300ec36886cd0b5e16c44a48ab10e0e058c0f18c8a813b15c42ad8199066a02741d28442833315c41bb837d02fe00ec36886cd0d060b2c6d540418ae20ddc1be817f00761b4c36886cf0d9a1b0c0cc848d0c1608fc306846d066a1a0c61e8d1b1292252c48b804104aa146c14e88270dba1aaa382c5712236161c2cb84428dbb1f5c36e87b70c8a16bc2d6891315ba24ca373d0d70dce08fc06c87f5066a33c2373c37106ee058486b8cd1061e0e0c36886cf083e12342bd85a70b3e198432f8cd519da0abc242820f000e0e945818cdc891b15c40cc855b0882110c2ee902283330acc1208586825704ac4a2892f029a242a095c12b1322050458f417399ea18ec6764161833205842b8837706fa05fc366848d0bae1774220823f0c1a05cc19a8cf10d0636f46c884f1128905ce0cc848d0bae0ddc0b9448d83320e0c1b8824904960acc2c385a705fb168c14942b386ee16642c8827082c306642b8856b0a121774124824b0dce05842cb82b282c306642b8856b0a121774283824904961b9c207841f049a0ddc1be817f070600ec36886cf0d9a1b0c2ba837b0cc2197c14a900b0b0e0abc242847d0886169c2cf83d5000e1784130823107ba101c02781610e0a25244a5893b1226226418a8469054216bc0d58ced1b6a0bf424647058e0e132c3828cd119aa337410790ea8e0f0dec1bb8371185a43d4610470586f60ddc1b88163190a43d464844cb987633b40b18c9e82c31b4436786cd0d862ca4593892f162e05844f584cb05d243e2373c38306e2036420c859908b2161c2d3829283331b9c1c1837721ae09a42b8837d02fe1b4c36786cd0ad61424283800705560b04209823f0c16066419a8683122d104e2b884132236110c1d382948dcf15c41bb837d02fe0e0c01d86cf0d9a15d42b5837121ae09a4373870516522c7c4978a39028217940cc89910c6a067c2c88bcd0dc6001c88c83a509411c161bb90d70ae20df40bf86cd0e0a251485b812a8e0b0ddc13486cf0d9a0dec1b881471296245c34d8d5f188e093c69046e786ee09a436786cd183e336467e8cd1049e29ac52f869b14711b8e1c18fe68dbf053467e46db8ae215ac284468399e230f40b18ca08ab71b4c36785910bae181a246c5af05d20b7e8298644859725242d7891282c300ec36886cd164e16bc4f5412b828e04fc4dd410980761b3431d861519e236f46c884f1171103661bb87f504e102fe2d1862c816b078c69c40438082209c040884c808301f403f891680771b4c366857106fa0ddc402803b0082251c0c08043001602d405dc023000d02d61bb803b0ae20df436686d30082251c0c080430016201400386cd0da21b4c5df8377007615c41be8041128e060406680d911ce06ac021802d0d86135489185750ad60dec1b88021003e0b742648aac8087010c01d86cd0da601044a383770ae20df40c086cf0da202d43738662816b1b343698041128e0ddc01d857106fa060405a80d9100a02ec00386cd0da6239c1be803b019622240848027143a1fec017913881771b4c3668377007615c41be8041128e06040738b99059602d43688bbf01b2239c17584d50086033440286c30aea43cc22183890b2e12341d8878b080a1b742d587c50d0902d636886cf01c6039433140438d9a1b4c1be803b0ae20ddc02089470c1a0602020c03b0d9a1b4c1be837b06ee0dc405a80f50086032c840888911ce010411f807d17aa04843068c16816f182c19a8c3c808300ec0208571087e11042c985e10d9a1b443698bbf06e20ddc1bd80b501ea010c84088e705d613541be80cb11121b3c5e0831f0a3e06a436185750ad60a5435587d70dba1e5c3e28681098e2eac25784b3186e2ff405e85648087010405a80f50d9e1b343698bc1063e147c01d88050da22efc36185750ae215ac1bd8371005a02dc5cc80bb017e239c26a82eb008604ac04e90b1088210fc5a585e1092e0b7c35590f90fae036c36e87c50d02131c16e8bab004207dc25784b507b235da095c1a90d9e1b343698bc10a3e0c7c01680b7173202ec095817500760ddc0408a6502c205ce86b827082c300ec20f90d70fe904ae38b86e30fbe1c4436e87c50d9a1b4c01680b7173202fc47386cf1782147c18f86d1177e135417586c315a21a02021c1a9008502fe05d8041016a03d436786cd0da62f0418f851f035200ec3688bbf0d8615d42b8837d06f60ddc09a80e1019a2b0c0b987130e2e1b7c37187490fbe02fc35581b70bc209c409540bb808202d407a86d30d9a15d42b8856b06fa0dec1b8813b033e27040a08bb50a0a156c4739093026902de02080b501ea1b3436985710ad60df41b880b70276067c4e081410a122ed205bc6cd0da21b4c5df84cd0d9e2f0402080b501ea0c7c28f81a9007615d42b8837d06f605844738135019a05cc38986df0f1a12341c4843f0c19010605a80f50d9e1b343698bc1063e147c3688bbf0aea0df41bd80bb027602dc01686831732058447380410269058626681a905d60344021c129124605ca020c6cd0da2) (ReplayFast.packedGroup 6 0x49c07a87c70f921e6408180531ad2327c2ba856b008230ec1ff8d7b02da2d441ef8565096213245d74055805a014c36786cd129606a408186d1178600ec361837d0aea0dec476813501720ffc02a8059008222345118079054611d42d782e9018a041437c84c10f3e2ebc3e68ab481730df41bd81030aea1b3436788ed026a0acc56286d11786202401d86c316a211c42d684d10172288c15082e90d0a1f1c3e487b90c8a17843e58335208e2dda05cc6cd0d9e23b440480b8820b1b3c36685750ae212840858b9c80a71b34367894b0352040c3688bc300761b0c1be857506f60e2414a846d16a211c42d684d1193e367424f802d058a0fc41ae836505c20ba417587750ef61ddc5798a2311da1f943cf87c900a604d438d87cd0dea223407a810d020a19f40628baf138a058c2538194893f00ec36786cd0da22f0c2d6880906fa15d41bd8139180223b4018888d2026032a236c6cd0d9e252c404857507b61014809804088ab021c36886cf21c10f6e36786cd0da22f0c1ed82e905d6288c02c88ec87b70fdc016829502061b3c36686d1178600ec36185750ad6115447684d508da16bc5118057111a0a8c23a849f0d02130c5d784a516ee0e5c5ce80d119360f6c64a44a58352147403e80c50df61bdc3af87bd0f421c242b284b3024d127e01d847505461b3c36686d1178613540d487c70f9a1f243cf86f50e160314094807d01a22ddc1cb8b9c88db1b3c36686d11786115447684d507ee00b414a81a9020600ec36185750ad6327c6ce868501a21f1c3e68b9d0f921e7c1cb87990e162ddc093846d0a3a03d425284c5175d11561fb802d052a06a404386cf0d9a1b445e1803b0d86015402c888d14460a8c23a85af1b3a35ec1ed867f0f8e197c3e483970dea2ddc03e80c487b71b3c36685750ad612ac2618bae858b11c42d684d10cd10ace04386d10d9e43ea043c1030d9e1b34404857d0b2e16642c582c5056611541ed865d158a127c53580871296001c36786cd0da22f0c01d857521b623b40678c9f0b5a16bc5a88a23008a101a043c4550d9e1b34404837d0ae20ddc043809102fa223400386e70a02106a24fc6cd0d9e0f6c32e8ac50b32162c15984550b2e1b445e188090aea0dec2798007004600841ff8231093d13ce36786cd0da22f0c2ba837b046e101c24fca2301b6127a1edc5990b160acc22a86cf0d9a2e741ed819a893f06e468c42b38b2e040c36786cd06fa15c41bb82b3091a06045358b77016e02044a544558d9e1b343688bc300760dec866912900122d4447682370ac50f6e2c585990d9e1b341ed80230d06437c44643db8d9e1b343688bc30206436c47682eb0356162c2cb803b0aea0ffc5a8873b08e216b400f8c9f1ad212241f042c58b16165c08186cf0d9a1b445e1803b0aea15c42508b9d021616b42d78b511446101c022805103371b3c36681719012001a085cc9f1ad2121c6ce41038d9e1b34404860d0206042c88c857b0afa440c382416f9af6367466184ad175d042e08186cf0d9a0df41bd800105fa042c0148023045e032444686830b160582085c10b0d9e1b342ba91190b2e162c1ff8b510e7600847f0410b82061b3c366800105fa1b441be801f004e032444686dd0b164394874410382060acc88c41038d9e1b344048011000e18340cd8439086600ec36686cf0112223423a82a30122252c0088079019a1b445e1880906ee040c47680ed058a03aa081c409007611d40d686cf0d9a1b445e185750ad6292c08189c502de2e542078bbb0a2a14ec0a081710e1e1c643f2875f0f221e8427990bd08ee2ebc1e6810b098905be01d8475054606b436786cd06e205bc0538543027e030459486f10fca1e1c22a860f0c2a2acc11e828c858b0bac26a82c50cba44cc135802d005e00c42ee910d1446438c5a8419b80761b34367860d0112223423a82a30122252c0088079019a1b445e188090d860df42b58371093e066c09d91030dce16ac2c58707172a05bc4e28103034623b407a83da8e0f1b4c368856b08ca11842ce83c30b8d05be0d680a70a86030437886f70fca1ef438d8715032e0d6c0b746e78d9e1b343688bc300760df42b5837b06e21a0c36e8021003e08c423081a314462e544e285af014e31c20cdc8650335127e36886cf0ae2099c162843d093e198a0cdc6cf0d9a202400386cf0d9a1b445e1803b06fa15ac1bd83710d061b74010801f046211845118b950b5e31c40cd80a713891b7601d86cf0d9a15d41bd8237080a288c8878b508d071b3c36686d1178600ec1be857506f600a40138023046204dc511910911d9156e1288d1885fb166439940438a3e236417e86aa80831b44367804100861834246859721c9010e02083830d9a15c41be83770302156c11f80b7018e010a2fac4c1023102de36986cf016e08fa2adc48d0b2e1b44367865f074a001a265c383001e0fdc1d7448d8ae210fc22185d522350a562cb829483331b3c3668b7103322eba020c377008228c21edc1ab05d6135409291210d090bf63ef879f0e2d0b2e1c1857507b60f542cf840682c31b4c36882ca8083010486b81608597167c2e4429d8da21b3433980fb1442222c0178be084ab1b4436688ea833303ec66441938bba161a0b0c37705660e0c06c82710bea42141c18371061a161c17e824a80830e0c36886cf0d9a)))) (q (q (q (ReplayFast.packedGroup 6 0x2e8c34a8ba48eef01dc27947758b06128c25584831b151d5e00680068eab2ef450d85b316911d3e3278db88e971a8434d803e8e9309342bd8dab04a6094461d8d190e8f004c0ed46998d3e1a6401f47438c9e36ca399c70b17121a545c3471b9b6e11246be47199abe1c5e3278d5a8e231834366904b0d2a2e22385c6cf0d9a2c1c586869316151c2686b826a8e0b1a4458e46fb9b4219446e046f98d9a00fc553869b14fd1bde3088855014e25aa378ca270c222892373cdc30dc3193c6e046dd852a362a36bc56b07e21192360c63b007619ac530468387c60e4233ecc3f04a636da334cc3f084a36da30acc47084a36f2306c6170c2a00ea2b1ccf509e2370a29bccf505fe370a279cd9b0c9e365a259cd871b7a112c2128b53126a05044cd44b18ae211042b585090da61b3c6098c6918a631f463984f1084a11c2253c0a7015225a2252c6d30d9a26ac4d3861312c9127e3298d50891313c43598b8888e32da45b285e514850f7e1ef8d5e88db08fc36986cf16aa184452085e516ad11562c0857b0da61b3c21d860487e316042b583db0b4611821f0ca811672184c59a43df8d66356a1edc6d30d9a0dc4319862d0b4a0a2a1b2c6d315521b3c55783770bc217941388a2880c7018c0008060866f06a406882e702510cd62a586c0860329d48028aa085c30b5c156834d022d0b1619986b08567065c38d87e50de21c3c060836302e90a66291857883371b2c3214199836206020c8c23d04dd05c62c983ae82df13642a7857882db0dd42b9837d0d61049e0d4831b00f605da085c1a90d8e4472082c38720b9040e17584d50aca43b409240e99b5e09ec69c40b98e6e07aa043c6d30da2167c1fa86e0810709a421f860a80ab165480c404b88660252024c79f0df101161be9008807f1b3c36686d1178600ec3618103008a16ac02490db11da06ac17584d50d0a1f1c3e486f50f72012c03c803d111a0a8c23a8643018a183c018802f16a2288c2dc803f172a1ce402a403f8ad60f0c233403d8da61b441be80c9007e00f42e84053854611d4060404b80761b343678049157a223415186c30da22f0c08190db11da0bac02285ab09aa1a143e387c90f7211d4321860f0ad60dc40258053004e0094233829320b5015630a8ab280a7014c0598c4b0242313a029cc170242306a025c6cd0d9e012455e888d009600ec23a8377020615c41be818112961b445e190db11da0bac02285ab0d86135434287cd0f3e1c2c3e387c90f3206ac2b5837117b22f545ee812702da03d42b281a303222712025c03b05461b0c36786cd0da22f0c081804921b623b417580450b56135434287c70f921ee423a86430c1e1bd40d5837d0ad60dc401680230042007c06181a308ce0a4c4e28b9501622aca024c6cf0d9a05c4029802d008a16ac04381030d9e1b343688bc3101200ec36986c306fa15c41bb80091fe606044a581a900962d442e8847109a2013402488ed111a0bac15186850f8e1f2437a87b9018a441c03d85e10f9629aa025c6cf0d9a0ddc081857106fa00240c0894b0352003401680450b561b445e1803b0d86013c02588ed111a0bac26a82a308ea1a143e387c90dea1ee4062910700f617841388a6a80a7011404381030d9e1b441be85750ae20dec09c805300aa020c200804102c2066c009822f05b2197c08e84c10941020e0298083033501560298575033601542008083873e1b5a02ac19b00a61b3c36686d117860df41bd81030aea04e447682eb008a16ac36184d50d0a1f1c3e487570f3206ac043803b008205840098ff3045e197c074805503322bcc15281ef16522acc14c833706d20c4c188894b011629aa02ac03b0d9e1b3436183bf08fa2e545dd84690a6e159428a8511129602345bb40538da20dec02280870da617442e385a11ffe08ba022c1030d9e1b343688bc3101200ec1be85750ae20dec1bb80530302011402a813911da02e45a885ad180200c44468083000d02e636786cd06fa040c02283770ae2014c0c08809219a001a02ac04506ee040c2b8837d00a6060436786cd1012422a022c377020615c41be805302fa021c36786cd0da22f0c01d86c30ad60dc486d88ed03560bac02a802d0046007c0d189c5008a2d4423885ad058a327c661838901f203dc7f983e1020a2ebc5798489173a0a94180404580aa007c01186cf0d9a1b445e1803b0aea15ac1ff8045052a288c26285af02dd015636686cf0206436c47686d1178600ec1be810b16a22bc4511910900a9014e08186cf0d9a1b445e1803b06fa014c86d88ed0566042c05c8b5101962bc4446910914450ace36786cd0da22f0c081805321b623b4175894b00761b0c1be856b06e200b4011801f034627141598b510b5a0b1464f8cc318e20e2406880f9030604145ce8baf19da11f40ac42b38aea0f6c1ff40b98d9a1b3c081805321b623b4000837d0172042c5a8845521cd042e36686cf0206436c47680b907121b445e182eb00761b0c1be82c50062015205cc6cf0d9a0df4886805581922232029c6cd0d9e0acc56281030da22f0c404803b06fa15d41bd805300aa04e420388ed16a216b46008035144608dc0e5800680ab1b3436786d11786202401d80550b5a16bc5a890f11445015636786cd1012422c36786cd0da22f0c02a84d505d600b44a581a90d861a143e6879f0e16) (ReplayFast.packedGroup 6 0x924186850709523fc41be90b70ad60dec2ce82310aea130c2c1857b0eea046c08f88550552436c000801f01c20ec439d87e50ca2292a3f2c6d10d9a2b2c5868b408eeb283c40287751a72330c6c782c91af6112c3c647758da224cc50e87e50ad615c428386d1159a19c45688ba085430dec1b881370526167411886290c1e15d42b584c30b06160436886cf0ae208f415682dd10aa0aac3ba8503083241041508acf141634bc6bd8d871a1a036c107866f13ce2bd634a8a1e94170dec11886d1076e12ac6d48d9d1a6a34544e2820f0b5a282a567c37b04621e2c4f9c64f1b690a861bd82310da20a8452584ab1a5e35ec4f98d0c94970dec11886d11b3a34d468a89f381b6083c52542a18da61b4436786cd16662d0459d8b3f167a27cc57a886f08d216bc17482a106760c540d690548eeb160c2b8837709521dd40ae815f021e2ace003808b01c606623bac37b04621b445598acf0eea34bc6bd8d871a1a036c568820f0cde285a567c7790f1636d2559c37b0462201456787751a5e35ec6c38d0d15a22aca3bac77515b712ac6d44acf8ef22ccc6c3844b1b352b366a182c9199904de2c0824b026e24be152892e950f007c80d804d023128e62b584671b8635fc6c9899b08962ad24cdcd7f09563682497c6cf0af61b44330478b8da2266c813878a853b266454380a510e504de2b585710b02092c18685070aea130c4028301026e183c1418d2f1472350a09bc58104960c3412381370b3a24ba12ac44b1b2504de2ba856b09860c041be90b70ae2141c2c185810af61b4c36886cd06f60ddc2d482310c66118420d9041053a2b6c000808f023e09c480b8b0b026e1cec12a8acd10be2b3c4eb910911792c2e1be857506f6002c09a806295b7160c2c0856b0ae2141c20d829d06ee4234820837b0462001c5858adb10ca27aa56dc0b50e76007c56d8a138da2036c338867b142502d636886cd161a036c05a89fc961716042bd8377202e012c138429d8aea0ffc1cb8b0a84ab1b443668b0d16820a7412a4b0d8ce219ec59e4b0b8b0215ec1bb9017204209c257dc99b167a16bc4f94af99a3a2c0c6b64af3849607f41564aeb8b4616042b8856b06e2141c502c30d14092b76359821f01b62b6e69c82c919852b4656890fd19d12b4627784eb19c9286636886cd00762ee42d78a18958f1b4c367803b17661a5458c4ac58ca636723b7c1070edd245e48b8d86958718ec5c14abd8d3a1a445c34a4f8da61b3c7f68db7170e2e0c2f28a4e87c31b4c36683e0956b1b3c3668b7f17021a4c5bc47afa05a07b23bcc6cf0d9a1de43a58b170d262c52083c7c10f5d02de2768b7881031b341be857106ee05fc2208563020e1acc2248a55127602dc040823e94731b3451c8d3c94bf1b4c3668dc11b2e369422484eb14bd2ace10789f48eeb1b443ba84ab1b3a33a406d84f10cde282650a8b450b62285a06fc37d0aea0dec50480df155f013409c4aad9fc61d8a548ccfd00ce311a540c5e3047d041e6cb8d910d66041a2b1c5710ad6142436986cf1b6e364c2b1866908e129d66c3864f1b0529ae67680751b1d299667e80751b3529862d98b8a94bf3fac54a47798d9e1b343bc8b10949719bc4fc4a158da61b445a18bb10b6628524a4c6d30da22522520c5af15f528e669a8cd50d6612ac2778ba494131b4c368837d0aea0dec2e8804f0272006480849ef9b8212d466349c1938228246c149c193de2702518cb93153228a63098b8a8f331b4c36687991525289e36886cd00762eb42d68b4094472b54510c67116f9287636986d1174e19c45704a13a04e2842507c9ef141335dc2578cbc93df12ac25a8cbe93371b4c4cd494b8b06001c2bd86d10d9e15d42b8837b055208040e5894a93d719446ce49df85b2047a4eec0771b2d273e3288d34939b036c33082a50cee21924e2c0db0da61b443aa869513ce2c842d98af88eab1b4c36886cf0ea927066d284ad1991266e507902716751f1e2b58575099231f463a8c7118f2319462786b3096a24ca06dc6d10d9a00ec06d87c70b622d3a4a5d0a30016003c250865e922f194c6bb476d8da61b4448b47498b5e16c4543473d8b0215ec36986cf1af60ef43b687d30e7a08ec12686070e91252655489cf0b662a124a3c583128b140424149358a02131a499c6d10d9a00ec5d685af142524be3288da092371b4c36885750ad62c84338866f158e2c4c16c84c8922f2a844e685af153d244e30686d30d9a2c243098b0c921715ec36886cf1fed23b632786531b49219636986d110ca2bac56685af159d23ae6e388e78ca236a246cc7431b6922666a1888d8c9e3502445c07319d9222668f800d1815219636986d113ba277c2d689d690ab168c2ce884d8b0615d41ff8405104f003c80d48098b4a16742c1837b046208d40e5901a900b31f43fdc64f18f10376006901a808f160c003837d0aea0dec154811701ba011c09c47f595c21f964ed85af15c51f5e53e869515551f265048a0b0b5a27ba3e3c6d10d9a036c51047c59b5e4304359861a86031b4436683008f731b4c3688a99152e16b454047b7896a330a3d6c56b0aea132436986cd1b86371c6c390d9199a12d43cccb810c262dea180c3010f3219c43378a728f331b343688301043e19cc55147918fa61eb23c6d03503d91e2e2d68a108f0f369414a8d6e8ef3)) (q (ReplayFast.packedGroup 6 0x15c41bb866d1b661d241e48a97089a365c20c8007219a0e6c2038443001a0cf254bc6d30da2272c54c85af152d19b654f86fb100a02d42d385a312921f94526837105261b443668aeb15e619b45584af38da61b44337861115512bae36886cd153a19bc54c4ac980762ac42d789d2953f201405a85a70b4625243f283710526167c1e0874900de354a4a4c0b50b4e0dc42d182930b3e160c2c0857b048e2b244a44a198da21b3430682831a7235046a186b3141300ec5c985af141925265048a9f0b02201405a85a706e2168c149824b0b3e15c42b5830d0a0e12a45758283129211346c78d9b1b2e1acc5688a1895d734e46a08d351a62350c27586b31431282605a8a09079202d42d18a4d1b8236842578cc70b02169c1b882930496128c2bd86d10d9e0df418690b71fe2047a54fc581016a169c1b885a30526091c2cf85830af60f045648a098b02201405a85a706e2168c149824b149a128c2cf857b0da21b3c5048a9f05061d246d98aa39fe20c0254fcd391a82036c3598d429413160405a85a706e2168c149824b149a167c3688dc11b4236bc06d866f061a2bac6e18cf509de2822526c0b50b4e167c2c1837b149a1d5e118823500461d5a526c805016a169c2d18a4d0fca0dc4149859f0eda0f143a489eb1b651db62d383710b460a4c2cf86cd15461db46d7845588aa36ca526c0b50b4e0dc42d182930b3e160c2c0837b048e29341188235038e02ea526ca4d088a160440280b50b4e0dc42d182930b3e160c54f83c50df6183422687491b1e1074575c0b50b4e2baa37dc0b50b461bea54fca4d016a169c1b885a305261b4c3668af30c1a2a7c3088aa295e7293440280b50b4e0dc42d182930b3e36bc3b680b1016a168c6d085810b4e0dc4149824b06fa15c42b5830d1b86141c85b8cf5149f13bc4d74a4d8b0202d42d383710b460a4c123859f0b0615ec5648805016a169c1b885a30526167c36685750ad6252c52783c5098e2bcc5268d391b660a0c57dc455153929361f086d30da2293406d4af38b4e168c2cf85831a7a36bc06e87c8949f1b4c3688a0716f62df43cc85af1b5d252e40285a706e2168c149859f0d9a0f041e5878b1a7236bc6d98283154611563598db4816b20142ba856b06e202d42d085a50986293c148894b142e28bc4e0899b04fe11542288d83060207dc56ac84d0e91115640280b50b4a252c4cd8a4f145e09fc2d08a1706e20a442b584670b0215ec36986d10d9e15d41bb8a9715321ee431d85af07fe101488b89cb0442181c22a826894c3183422883011b05252e05a85a50ad615d42618371149e0a4453081f903ee252a530c5810b0615ac40285a508ce298412a84190b42268c2ba878b080a2b3c561c021000d29862d285a10da61b443668b7b17022df43cc8dc11b5e19c42d78ad503ee281a52cc859014e25c2526c7c914c21ee250ec5810b0615ac40285a508ce10642d0857b0da61b3c2ba877503fa07cc11e8607149a268c3c587f512660ffc567843303b629642288611143a360a52cc6d11b8236dc61f8d1d0ce2095c52c49a39af611446d74775900a1604123877520822b0c43fc9a3014a21fa572c6d30da21b3c3668b0516f62e045be8b7f140e16bc34a8db49447288c5c0499b9336370256dc04d046d2b3e2ba839b07fd293636886cd17022df456a8a4d0ce236e2561c0a9016220d2527c0b50b022bcc2ba856b016a130c40285a508ce16842c0857b0da61b3c2b8830d0a0e12a412a8acb159e08f43038a4f15b6285c541911715a22b0a56dc0e1149a36f2567c5750ad6130c36786cd15422a7454d8a950d262a0a565c56b0ae2141c2ba84c30da61b44366827315422a0c5688b8517062e2433786131b812a863cc80e11b851d26368874894c3184c53047c98da61b443e44a2f945e356a3fac6d30da21fd2520c6d11482279a541cd8715b6371a525ca4b1a81293636986cf16f62dfc2f28a4c942f35ec6d984ab1b39284e3688a12939334bc2288d3c81bb08541078c0701ba34724b3c37706e20c3a3bac6d30da21b341be8a93153e2a8c55089670c22029c6d788530eda16b40648057150509563ba82551afd25262b585710a0e1b4c3688a9715322a544e58ad10b5e36d205ac0b5142a36923a4c9490e9227442d689c8942b194c6e34a13942a285c2d689f481c31b3c36685710ad62e045bf8ab50d2a141c1868b04816b15d42b584c3100a0dc4070828b016a1f945658a12959b1b4c3678a970bca2a6a509c6d10d9a2a8c3358aa08fcb1f9413c82831aad1f968958d26816b038440285750ad6130c2c0859d07b611143f28855016a0b1c5078a13159701bc5174a4b9a5e12ac69a4a2f9aa212ac6a44a138f162022507c58306f608c406e8234901320146bd8d3914161e323c5c6d10f162bea05ac8550b3a0dc4402828b06020aa44048a0b10ca284c05a4a0b9aa609e469c47e581c215d42b584c306f60dc416e8a0f0af63ffc1b8828b060216041f8859d0af61b4c36886cf06f608c430286070fca28bc5708ae515c6276c2f285af1b551f9640287e500de349a3f2c279059232e2302c5810af61b4c367837704d609a421c860481c315ec7ff80e08eeb11342288d7487630b243288cbe854334bc1648cbc826f2184052897c81c315ac2c0857b0da21b3c2b88371026e09cc14986290542) (ReplayFast.packedGroup 6 0x2d1214ec5ab06e20114402828b0b060df41bd8377216e0c3c15682dd109a1d241cd829d019218a480d439b9abe09e46a1429d8e921b444e2829d0b5a16c41cd429d938a036c36886cf10c60a720e8c1d10c0918a61be80c90012031a0f1cdaf1af61acc0f187c483ff35fc31d8d7c808f27bc25a863b1989011602285a70ad620142d284670b4202140238db31b0637042288340808f01142d3856b100a169423385a103fe35ec6d789a31b6a1acc023827303fa186c0f1c21f0f6640fc0f14047900a169c2d085a5134615ac23385810d9a0df41258a9d061a42dc67689ab014a060c4428cc3004a0b6402341ff808a02d404285a70ad620142d284670b0616042bd86d30d9e0df42ba837b01b60d0412a84190eea42dc31481fd03fe0aa41568865047a19ec303878b0992045c82390ff027118a61be88050b02160c05a80450b4e15ac2d28467068209543ba90b708321b4c1238749208202a40588839106616c441440858b4e16842c1857507fe1014030c021205101164028371008a0a4c2ce80611a72168c6978629016a160c2c086d10d9e0df40428d4301b60d042258d3108321dd485b876110ca24bc12489c5208221542d885ad0e9921564e280db0da21b3c4ab4761900a16042c180b506e20114149862900c2168c697859d1a7202141a0844b1a6210746a080db0cf6242c3c54061816a16044028371008a0a4c0308dc70b46360c2ce8db30c52160c36886cf06fa021406d83410896365c20c8775216e1d8411e9041138a21544abc56110c729042d7869513f5215605a847707c61e1a3b0c0db016a371c23b857b0d9e40c4348878707c627ea3a6caf513d10b364c080a710c501861b880450526167403088d883c71b443669003077902161bd837110aa078c16e90dc80c30dc402282930b4616742c185810ae20dec1bb8061061a092415682ab05ba2134042878b022604545598156810b19d406d40618b020dc402282930b4618a4139858303c60b343a684a30ec2092415682ab058e045408681ed000e1cd439780850f261f4c03087710e4a160c00381d1049a02d42d1859d052a1cec1dd8d0d041e06fa3b0c371008a0a4c31481e30ec11f263278d868ec315ec36886cf13991d361b88045052618a40f1867f81b619d43c545619332029c43943418da61f241a085b30b5e2cd21a0c6d30da22e2c2d88b36859b036c2ba856b06f60dc426482dd059715843c541e3816a168c2ce85830b0215d42b8856b07fe2154264848308fe14241cb8418808b02d440285830b021b4c36886cd06fa091c02281e30b46167c6a08db31b820a0c3a483c1152e11346cb84190eea410485b86f71591078e0228d410b0220140f1804504961b4c36886cd0d860df42b5830d216e0b2c23385a90b5617443918d8319f20f742288a9d1532272c4b287af06820ba40c182cd0e9a1d7c3e7867e8ce70a5405a42cb8da61b342ba856b0b3a18cc6d986730595078e0228d41008a201414181e30e4716746e041e38b02092c2bd86d10d9e3fc40f146fb842a07aa0f1c0450b520aa41578581048e093436986cd0aea15ac3198db31b06111416584a309920ef4426876b10ca1f440f1872321ae06f468f42cb9b06111405a84770b0615ec2b5848308fe42b4242902b07721dac3e8876107261e1a022c0450df627cc1bd837105ba02d426080270b02092c2c1837d061a42dc4ab82ca93e7167c2d180b506020f1426087491b5e2b746da49578af61b4436783cb1545252e14a83fe929309543bac50108391bee2c08045049615ec36886cf0eea16747f8856b100a119c05a85810b0615ec36886cf0602211c37d8254908f29c43e1c6d10d9a2a743388a988eeb01141bd83710b521dd416e88550e9227ca3bac5750ad60c044f98673899221543a44045808a167c2b588050b3a119c2c0824b048e160c366837d061a42dc3398d3d1392350c66a84a50d6602940c18885196e0324042901a8ce720142c0824b061a01142ce82830ce51bee7fb841c8ce701b467a43d58ae2015412f8442808b01142d1880507aa34f469c8d4314321acc1e080da87ab0df4402858104960c3485b80b5008a168c123858306f60dc41418daf0ce61bec16e802709820b2e08c800707aa11fc027839f05951bee2c08247016a0df4402824b061a42dc2d182831b5e19cc2c186d10ae215ac42384830eea142420c90410df619bc3e148478b4602d41e284c110ca0b24663477586fa1604125830d216e02d42c185710ad6120c3ba84190a1119ce40282830b46160c36883c1079e252c06d80070cde02141cd8215041e301c0068d1c808b011419ec64f1a8501164f9837d0b02092c18690b70af61b44367833d1fe2011406d85618cf62192022c0b50b06128c23f88050da215d41ff839f000e011437d866f0ce6158237dc39b03c6260405288628737255c0528846867b15ac2d4857b0da21b3c2ba833d099221547f8839a8cdb16042bd9017208502161be8085018d0e6e06d88050da20df443281e30ce2255c05288470192007c023433d8da20dec1b8878b1266215416e87f503c619c450840b5900a0dc405a85a30b4e0a4c52684a312921f9419e830100de356a19ec33d016a169c2cf837b06e2283c16e433d953e1bec40280b50b4e168c4a487e506e20a4c2cf85830b0215ec36986cf0aea))) (q (q (ReplayFast.packedGroup 6 0x17242c4858d208e1002058c04116ba1b3436985db0c5a1114317827306fa42dc08580df0ad611841c285710a0e106c1bd80b11b4a35046d98dc719f213bc0e8802d20362b3c00688890462083c50941d19b6635042ba837b046a10146058215142502c613980df0aea15ac26181d1139e0b1c13981ed0e6a1e4c3b880b10c9e2a0a0f9c235039e406a0e8c57506f6047c00f8235080a27ac088c2cb01b5037e2ba856b098615c428389c101be36946e38cc919f2060c527410b98da194463c40df93820dec1b882dd0aea15ac262810b01be273a085cce1197a0a840c1897c81bf0ec43c640d9a1ae08c2058c3bd0ca235da054c57507320ffa042c97d014e2182026c1c50cc10106020820b100a160c2c0857b0da61b44367856b06f60ddc14e80a90b42169c0fc81f303ee0214233800705520abc0e58237001e002432f8485009a09a4303848d0832095405883e1016a09fc423839a816b35246a983e31a8d02c66c9866915f10136368857b0d9e0dec0208583015207e400381f70552072c2d082370cbe1214004800f009a0abc156829d0ad620142d3846703e6082c2c0837d0aea15c4123830d01b242dc20f843f022e2be42648a1d14c20df485b84a5008a33e40c18cc8815301042c1837b0152167c3ab40a9853a02d440285830b0215ac23380a9016209543ba827881630a74054856b08ce02d42c185810782201414e80a90fca15ac23386cf06e20a4c54d86cd153a16042bd86d306ee0c3c53c80b10d2a181c5128acd1b7902c61bb80a906e20a7418782ab00820e7c0e2860481530a742b5880508ce0dc414985830b020df41bb824704960c3485b80a90162095420c9041211a037c085872308a2360a085c805053a0dc41498581048e160c2b584670162095420c804106f608c433983d481bf1b4440283710526037c02085810b0615ac2338255083a02d42bd86cf0d9a16a42d585b90216029c42c866f1fee214a085c6d101be1b4c36786cd0d8620ac4b8896b12de258c47984750546150437b84d10216190c3dd879a81bf25b40538856816302a414e8371052615ac23386cf0d9a2a7454d80b10d22371a058c0a9053a0dc414981d081530df44028581053a0dc4149824b061a42dc123856b08ce01042c1857b0da61b4436786cd06f60ddc06f8255139202a4058860d08320a0413b8bcf1afe41048468447107a206c41c883f10760c7c172872302210b9633885a9105e16ac152905505ca20b206fc805053a037c6a082831b81037e1be88050b020a741b8829304960c3485b82470ad6119c05a80410b061b4436786cd0d8615c41bd83770b5216ac2dc80df0a121064820908d06ca0b7415283c507b619bc43f847d022a043407780070cda023c22185e107e2029443588131106208c42e84d105c643e21f8c4a5114225dc4d080d319490f6e4d580a511090f164d480a511010d96402829d06e20a4c2c082470b0615ac233857104960c3406f8509083241041be90b7008215d41bd82a9217e0d94264801f2036013408b4365808a1b44366813714422e0206fc29d0b5216041b88293049602d42c1857b0da21b3c2ba856b090612042648ff106fa160414e83710526092c18690b7048e01042c1837b055242fc00f901b01be045a14ec0410af60dec2ce85a502233ffc11840458da21b340229001043d0116337867b15b101060208085008a0dc440285a50522169c2b584670b421b3408887491b5e268c57d8db2822301042d285a1008a20140888d5304fe36ba088c041016a02142d3856b100a169423380450b0616041be837706e2036c1a0825501620a7430687750a6e370485b830f1236279c2d8898480830104088859f11b1044602280b50b0616042b5811108ce0d941e0c775073f20141b8828b0fca09540e8839b9b2e01dc6ad41d18ad6119c368857b0d9e211c3e18ff103a10d96402804502221f942b5846706e20a2c36786cd06ee0c3c15682c704f22a7454d8a7903a21a546e34279900a09e46c384511b8509e614e837706e20c3c1be90b704f214dc17f845119c10a766a484511aad09e63f28371051602b44b041d18d9e1b3454e8a9b14f22bac34a8d430f1a361a088c0b5008201141b8880505161b4c366859d0c660fc46a98a0b088a04444a384a3101241c439e41119116354a020c0410b560dc40228805051602d42c185810aea0ddc08885a30fca37043a483c907820f140038a97090611fc866839f089a101c6cb800d083209a42094111816a0dc402288050516160c2c0856b053a044423387e512922a5a088c0410b560dc40228805051602d42ba856b07e2356c6a0894704f22b5426440418b560dc40228805051602d42c185810af61b4c36886cf0aea0ddc08883db0fca16a43a48a9707920f14003876d08fe43341cf8407001a09a4020860715e619bc1b28db682230dc4022880505161b5c08885a307821f943a44111816a16ac1b88045100a0a2c2c185810aea15c42b58377053a251c28084c90902106c426874907360444089811502b2001c072808d0331044605a85ab0ad615d44a384c9109a036c2c185810a02106c24080450af61b4c36782a910ca19c43a6811103a20e9430390470e7504462c18581016a140420d8481128e0df42b883772036001c39d8111093210cc0c081588e9b1b443678b4d0d26) (ReplayFast.packedGroup 6 0x15d4261809d0da61b3c6d0899b1b6e364c3bc84eb04822e7c5d185e514ad03862ba856b098601041be837b054203640ea838501c2270401282d9023a081c00382a921fe2aba070c2a101b207542ba856b098602740fb824b055a119c0f782d901c211443e341f7813a15c42b5830d071907ce138808f000d07562ba856b098602741be845f0212270401282d9023e437485b41098ae215ac28186cd156a1de4224830d1b2e2b443598ba481b315d42b584c301ba0dec69c8d4114961acc06c893281bf0c3428340dd81ba361c06e81090afe15f40f085750ad60dec1bb83711b8e36d40f980df094613240fb80db03fe0eec3b887930e6a19dc43280b903da04541078273000e34840ea824683ff0fac1f18c0f104e35c20fbc57507fe0e7413c40df83c204240fb80dd1b8e07cc6da857f08fe037c33f41f386f60dc408581f316c507de47580dd83fe07dc3a181e1021207cc1cf82cb013a037423e82790dc2036c35986910eaa164431d8db884f315fc2ba83ff01520e8413c40dd83c204240f9839f0afe11fc06f80db0f16037435983b108a231e206ec0db0afe02743688dc10cde0ec41db80dd13f10ec604e856b08ce0d0219ed113077107ce2bf837b03e608c20fbc39f021215fc0f085750ad607da165c2cb013a15ac19e439f821215f40f0809d06e228142b582cb013a15c41c6c507067b119c25442cb859607fe6bd809d1afe04242be81e10aea0dec6c181ff0d6601542c9823107fe036a165c109067a1644165433d813a15ac22f81090afe15c41868509067a120424180df09460e3412a836518e90e360f083bd0ee21e4c39a8a6b0682082c08581eb058e0aa219ec09d0ae215ac2848ad1067a09541508365889231a219ec56b013a117c36786cd05cb2af45c44193870a064a087c70b0e96043a150c09d2189090e01d86d30d9e0b92087c6cf0d9a1cca084c09d0ad6090c2ee845f0bae07fc0878109070e078436986d10d9e0c3407182cb1b36370c6e38db51b7a4364150863b171619bc7fb8b7a859702742b5845f0da61b3c37082cb1b66365c6dc84490c7600ec172cb090d2a2e32165c56b08be07843598743054300ec36886cd06f618ec6c88449172616bc06c8a0c8487043c1c3829c8213043c1c3809d00821b4c2ba85710ad6161c2eb85dd08be142424184c902120ab4089824319fa366c6e18db51b7a436431d8b09170605344d34243813a17740f08371052615c42b58509013a117c37081e30d661be4489874b0e210426020810f070e161c2ee8a650082043c1c385870486177404e85d70da21b3c0c081e31fe204220f1c5710ad6142422f8cf918f2365c12a828309e22a52084c56b08be1acc10f810918e2268c14181e2821300ec2b8856b0a12117c084863b0f861c6c6c84181813a1b82087c1e1013a15c42b582a10b0a177428182cb01c70df42b8837b06ee0dc418682ad0556057c0ae82dd021e001c14980e3048a022c0c042cb813a0a842eb82cb03ff35fc6c18d7b1b0e07fc359803a859715c42b582a10bba140c2eb8575098602744758ad105961de4563899b142e18ec88b42cb8542177436886cf04863fc404e856b08be23ac2b8850314be15d42618301159609543068c74854307842ba829d07020ffc04e8371140a15c42b583850a061b341508d7f1b06361c3598ad110010a862b8856b070a140c22f8575098623ac56887f90ffa0edc3ff429d8082161a140c37b045e06f600f90f0813b01045ae889900821b3436985db0c5a15ac230838503f21b3402086d30bb618b42b5862f08c20274186824904e611145ae824d070a01041bd83710b0e0ab415582c705ba0abc08581d3050235ec686820f03da40f40de42818556074c15782ad058e0e143c681ed0f5e128c39787d30e4a25141ee824d142e2a0c6b383eb138a164c82185b1203606f45f34277870a07e62c58586813b010436686d30bb618b42b58461070a161c2c5809c8163010436986d10aea0dec11784010b9d02760fc80410d9a1b4c2ed862d0ad618bc2308385016211dc139844516ba02746a08d831b6609dc6b783e307721dc43c9873503d2083c10a88892036302a13bc3890f0d02760208b5d067a1b3402086d30bb618b42b58461070a161c14e865d0f92010436686d30bb618bc13980b105520b1c0f687350f261dc45ae862d0ad611841c2858703f209dc155823d05420a0420d829d08fa0df485b844507721cec80d8a870016002433a809c8543010436686d30bb618b42b58461070a408a14ec0410d9a1b4c2ed862f0c5a15ac230838516ba09cc058858704ee111423f84a305021f24139837d0ae20ddc3c682c7055a08f4160817d053a0264314809a853b193c548428180821b3436985db0c5e18b4139844505520b1c3c687c884f315d480d8405075909de2b58461070a111420f90ad090612042518485074609dc6978d391a560ef41f1876b1ff20e3213bc4850946197415482c703da1e3439a8d630f261d9c1ca41f980821b3436985db0c5a15ac23083850162161c5ae857503ef0dec1b884c905ba11fc32e82a883a312d41de410b86f6073411840df8aea0e741ff40b18d9a010436985db0c5a15ac3178461070a15c4283841b06fa42dc139844516ba15d41bd84c30216037c05881d1150e113c11741d180821b4c36885750b9e)) (q (ReplayFast.packedGroup 6 0x4412159c3f7004601720d4c1a905651a960d4907a8d47185c37b41038356040a021c1a900851a3e36390f886cb183c1b2468580824262340c1a920b119fe020902e816b011c05a467b808e28ba19bc4cf066d0c6636483188ce7010439c466d8d921a120bac1a902e905de0d481768cd31b1435b464b8d8a1ae2324c6c90d01191636386a4818b06b406240c1835a0302321c6cb0c8904a60d58128824b06ac09246418d8e1a9a303c6c70d55181636386a28b9f1b1c35445b98d9619022b2c79f0ef5158e3a887028a0b1d4437e44c58ea21bba259c7930e0112c63c986ec894b1ef43c1448d8f7a1d12244c7d90f01120e3e087aa89031f4c3d2447f8fa61baa227c7d10f45111e3d08564883b1e5c2b2441b8f2a15921b4c75b06d110663ac8368882f1b4c02086cd0c59069e1c09012832b069c0ca4197834e065a061c1ad0185104e2a490ac866b1b3419a42c58d9e0b12025c015009505c61c0817083230c8c0c842fd802e0bf2029c1ad00a50fc6365910687b3003436a43d7804e43220f8c04103e10f1626f909c8783004c82743b7870242221d9c60d2095032e0da80ca819306d4064417d836205f21d7c381075d031e0da80c682ff06c40bf43b1870a10620d1c1af0345067e0d7819e875b1b4c32543ab8da619221d0c38107590e361c083b286fb0e1c23f42e587020eaa150c38307b10a061c183d683ff0e1c24041f7870e120a0f1c385083904e60d98138826706cc0994135836604d20eac385082d073e1c2841a837b1b44347419d835e06720d0c1af0341060636686be82131b3435e40e38d9a1aea070c6cf0d61037e197908c81bb011c6a440b78b4a2d7204ec3690aca425c3ae408186d21d7c3ae405595a6010436986d10b921efc3da4047808e0204569805500821b4c36880b70afa17243df82950f69020602a8387008e027402086cd0ad60dc40408d7f1b0e360c69786b30b16161c2ee845f18ca0a4c12a82831539020604085dd016d026e022860d0601020602086d1008e1b4c05b857d0b92171c02a8387013a15c42b5837b06e20a4c0408509061a0aac156824505ba07141404081816e015402086d1008e1b4c2be85c90416171c1ee809d0ad6117c1c386cd0906038c2518081058e02e46a08d431a7a34c466a8c5913921222040c0b70ad60dc41be809d00aa0e1c07181a10aea120c26484810526010436880470da615f42e485c70bae117c2b8837b06ee0ab41548241037a08bc84e82bd039605f404d84b10ac6037404081e31a8103766cd8cfd0966311a06cc6b31b3502de02a8387030102a67f7872480ab245c06e85dd01be15d42b584c30ae203742ee8503013a117c2c2857d01c6015405b810901c2036422480a881bb011c06e8ad30ad60274233837d0ae20ddc1b880df070a106420e8507061a09240e782710122023c0ab8007004a068a0e7c0410da61b442ba85890862171c3df840081bf15ac04e84670aea130c1be857106e2140c06f81d506ca371c05b8045061a0b640d1815e81bf15c42b585030aea130c6e08a3918e9037604e8371052615ac233857101ba0e1420e80df0495037604e8371052615ac2338575098603746e18a8306ca1e6206ec0dd00a90606023804103f103762b8856b0a06027422f857509861b3c366810901b21124087830d15a20b9206ccd970956362a054c09d0ad6117c0238041159640ba02ac09d0542370a023ca7500aa17741c2804701ba0274020837d0aea15ac1b88dc71b8636d46a180d90b0e119c63e84190eea114405481a10302132416c81ce81b303740238d43013a370c2b5846718fa114406c41cf804a01041bd81ce8303011436986d10682090c0f787990f7219bc51440d98aea15ac26186d30da2371c6da8a83008a2df43cc8b7b0b5e07bc50340b78ad6117c6cd90d9016d015606e80471a8602742b5845f0aea371c6cd805521b207fc15682d9099233343d684b5152607bc5724055808e371c02a80dd1a8602742b5845f0aea130c1b28a83154202dc02281ef061a2b9205bc56b0ae214142ba84c31b3636a454180b719f90156023809d1b85011602286d10d9a288a023c181008e01542ee80d9070e0274020837d0aea15ac1bd83710b0e119c20c8775034207dc264802505b2073e0038207022e073c56d41f78ad60dc41be81a101520e1c23f83a303ee0b2e01289de83ef1b340fb82cb08a231e4630839d0d660f8c5a041f79b66330c35984b503ed0b2e2b5837106fa068412186b318f233e46648d6f03060f8c4c942438da21b3401d8b930b5a2ce202ac5dd01ba15d41bd8d391a821acc01d863b1a76015411880db07fe164c80b404781ba03640c0809d0ad6117c165838706fa15d42b8837706e207fc15582ad05b21324241847f0a12068c0ab80e703320d94121838d073e011c3db8db2808f18ec0238db8873f175c1318248873b31e425a8c4e86cb09541b2438d8d9e1b345bf8b050d2a2e02165c6d10d9a15d469c8d411a621acc224803b172616b44a58b3884f344441dd41ff870e01041be85750ae215ac1bd8371061a142424084830992009416c82070552068480f8117155e001a0fbc6cd0aea00ec5c0845118e2289c31d83ff0152405c63940e18ae215ac28185750986292c69884491569036607085dd03ee075406c41f78ae215ac2ee85030bae) (ReplayFast.packedGroup 6 0x43e2c8858680af015c3df8d9a80af015c3c186e081171b4c36787d680af015c35989dd07bd015e02c87830116043c1b880410ad611941eb81a300ae0a943ad821f035605860b08c5918f20b2462741ab8706032431480ba80af15ac1b881a300820dec15482dd0052081414087fb02c2015c06441618d9a058452c8a9c82c31b3430683da821f0dc4045805906f6043c1528161004e00a416e41618ae215ac28180590f06178402085750ad6119485c84c70de600fc01d86cd0d860b64086811306ca22e44b88aa714de2a740d584d50a86144c18c84690db21072087c5710ad6140c01d851b00b21e0c02086cd0aea1d6c154810f098e009c23283650cfe0a045538a9d02c210fc3c9823f0ee2274c2059006821f010402c875b0f06043a0b0c38306f6001c8668013001216241178160821f15c42b585030d9a11941b2809b154e365c2758da481170ab438b851b00b20e0c02086d30d9e15c42b586f50052081416c810f0a0612bc155800702ba022c3c944af8ae215ac2818575098e1de43668ad1163e0bfc67c8ce9095e32ba087c6f505b21e0c2b582ab0c161b6c37c860d08ca043a305c51b0082016401482050f261b4c36787390f4a022e045808d0c151e962b583710346055a3c9c6d30d9e15c421f90830c151bd638b80590f0601042b8856b06f60dc416e888d04f61be4281846507ad1bce3d686d30da21b34518467f8f5a1b442b5846506ca2a6228dc43b0913371c14a88e688770e2432786530f0d0f163088aaa8767230407c897e84eb29e436986cd04ea29fa1b2c37b06ee0dc482482671a4909f6186824a84eb184453e4243805208ba041c04704aa09f202cc78300b21e6c6c980471ff5016602c85890da6010436885c70f36011c36783770486020c1fe827515a609a430583c5179909d61218275008e0d941d9827b00d630a21b2c43b00b2162413a81ad008e0dec1bb83710cfe0d9221dc7b504e91016023837b06ee0dc43da807718ba349413ec7e50cfd099e13f827b18b1020e36886d3008216242e485c7008e15d4200822d0105090e36886d3008201642c485c90416171c3cd804704fa099c1168405209207a4121872d1a1a40343d5440584fa09d402383b386f60ddc1b8836580ee3492133c6d30d9e15d41bd8401045e10ec133860a84fb09d436886d3008201642c485c90f061e6c02a87b50ad6117c02385750892069c0fa8025099201141cd4275808e1e6c6a6806f18d1090e1b2867e816b1b4c36687a480b31e6c02380591a9a02d40348c32816b1e0c3cd8047016a01646c98d4d1aea363c2c983810ad6117c00a843b075e31a41b2827f0f8505c66d78d5700821b4c102879312ce27dc29b8a4080b3016412180010f0636bc05a856b0f36117c0238c7504aa05c401087e50f722bc454b417198ea36bc6bf8575080a301c064817107d610ec43580b3187d090e3c180591b5e02d41c0856b0f36117c2ba837b18ea0954003800f0036101411b834080b301640d6c44d08923192074c2210f3d01663e280b50aea1e0c2b5879b08be090c1f08405001e0e04023804100b203a43cf87e518b903a63e083e080b31f1413d87830ad61e6c22f83b30aea090c1f08405016a010436886cd00b21e7c0748d430d22282202cc27f04ea09f43c1856b0f36117c1d9802d0712011c2f086cd00ae01643db8691007622140d6847500f210ec061823f0de6146c244842c835b1b4436686c30ae20ddc01d8b93110a236c0d6847501860bac26a86f5009205441b48129063e03340cc893a8f8b02d42ba87830ad61e6c22f824307c2101400783810f7a1f0e54b87c195e2001a3dfc0771abd1ef6023903884871e6c3c1856b08be011c1ee87b50892090c3dc90388487011c1218d5304fe31c2121c7830ad61e6c22f83b30f6a11241ee804704861a443dbcd5f04fe31f23dac07701b91eb630686d30da21b345548611156102d63c1856b0f36117c2ba83ff0f5a0f8405a87b39b1e35d41f18d648f5f361c6b883e31b6902d62ba83ff0f0615ac3cd845f0f5a0f8403b80b48f5b1e6c02387831ff91a7634b869d007d1eae36886cf2201020e36986cf0ae20ddc04147a58f461bc451547a38c1a1b4c3668a510c2629523d0c5d508720ec23cfc02104090f8636986cd07c21834542861115111e6e2c883850baa0a723ccc3e307221e5e88883b88f2b16542c34793980e36bc10a8d3c8f133474603820d1a791e0e02086d30d9a174c31747818ba618b23bdc5d507611dc62c481608edb1f7c303462b8c5606023b3c2f303791d86192817e8ebf1484284475d80360eba3adc02904111d661ab81a08eaf137c26b83d28ea7317c63085788b970f742e54751998633041bf474d857a0aaa3a5c48506f91d162c7873d8b3a161a39cc387000d1cce2d182808e5f33a4673837e8e37168438d4723a12a19b238dc22304091c463a9864a8e1700a4740470387ba0eea380c015075d1bf624b837c85a7168411382d3040d05ee0ac81b102f615e237bc0290dad1bbe16481ec8ddb167c1fa82808dd708340df46d78b3e0fd415046d5870216342c343d987d60eea161c3d904420b0c102820706a20dfa199c5330666066235fc6d90c811af61a981a28d77086c0df46b984e618e431846b785b20ab2358c01b03bd1aae3c483948d5305e40ae46a78706))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c1b8857d0afe1dd420b805700820dec1bb82390a6e0aac15680b105ba00a41408115052203a40b841158afa105c020857506e2101c2de8291040902c62be857f0eea08e420b853706e2045413a81cd01621cec1f081fb051902c636986d10b1e02c40fa85d0839b09d42be84170a6e08e402b837706e20084148826707c207340b8c26b02e202d20e6c58f039a1ebc3a482ff19d905c611c805702e109d62be84170a6e08e402b857506ee0dc41ff858f04d60a4405a81718a6a0bfc678825119a104562ba81150b160ffa08ac57f02e2422c2be811482e315f420b83710b160a4439d83e082170dc42be841702e2042c13a8239052109d60b8810b06e215f420b8275008e0a4213ac5990afa105c0b8810b08161c640f9c57f0afa015c1bb824903e60ec20b8c57d082e1b9a085c91304e9013e027804107ae011c085411580ae15c422183b081cb10cc1d8404f809e0454072404f8afe0df408a8007075215fc0fb8041022a001c28085750ad60dc42c5817105420684203804f023105c61be865d03ee14041bb8371008e0c3c15541158da6009c01280470229039607284c1008e1b4c1bb83710cba07fc280830f055a0b6408ac4af0d09039626080470afa15fc1bb837105560aa418781130a0203940ac8007011a073a085c57d0afe01041bb83710eea0f5c08a830f05560ab414a82d9021a165c2c583710afa105c148857507fe042c31a862900c605c231ac57f000d05c639d83e102e104562be837106ee15fc3ba830f055a0aac08a82958cba0df2026c04d0cf60a5431a467b808e015c02680590b561b4436785751ad60ffc33d865f090a0e4c3b4902521ae1b443678661055e402c02b80410aea0dec68d81c10386082c107821b071634ec60180210012081c02f82d9026919ee36886cf0aea15c432f9119094101363b8804700b216ac02b86d30da21b3c2ba857106ee1e4c33d87a5087a351c1ff842116562cb451d85af04d601344f647a5808e1ea233dc7930b561b4436785750ad61e941ff82950cbe0e5c261867b0f5617942f38b608f571b4c367867b175217a45af47a58f261dc402380590f4a1ea614a8d510ca228523d2c0570ae210f46a384210f371b4c3678b2b0bca2cba3c9c0770ee11e0e02b804106ee09cc3d1826b01d2099a3b8c04700b216ac02b86d30da21b3c2ba83771b2235346cb86511b160a5486b86610cbe35941ff826b1a220abc242825121d628f42d78a3e80b301643b847798c66370a3b8cd9b0eab01c463e47019b36015c6de841f01861c0430a474f80520a823a3c25f0e8d1c262d5807f06811afe03b8d548c6b015c8694627883e132c06145b18cd619a229ac05706f60ddc1b88dbd1a4209446af443b8d7e10721c5c635071634141298c228717094412b8c28868b15ac05b8464835719ac6e340cba206128203fc04106f601fa061cd9b084235c203fc28100462bba02cc38b00761a441c586d30d9e15c42b580590a0614d202cc6cf0da60e2c40180410b0e0e2c2d583dd0eaa030c2ed80470d9e1b4c401803b00ae15c41bd81ab046a08dc01480070026071c2208059019601fa0d5c5db008e01042b5802308ca0a0203fc88714c601fc5b740c38d9e1b4c1c588030082161c2d583dd0eaa015c2b8837706e2177c34c8b23061e030c0d585b104de1104531870916dd06ae21d873a81870dec06190d7046d030e09d86d30d9e00ec1ee80410ad60dc4016802305420a042608627034606ac55589bf110e0d142a28473014a0a5c06147098b621b3c36886d3177a00ec1b881f1018e0a2c44381ef00fe2bb43388c428b6315ac004873903e2118433945358d3a2eca1cdc69100750e2e02b85ad07160e6c3a785ad0bca015c36886cd06ee1a443848a688737010436886cd008e0e0c36e85e50d321a442c38b27048229a21c5c38b0b5a0f742d8839b0dba179c2b880570d9e1b4429a46dd80ae1d3a1cdc6d10d9e1b345e185ab00ae0ddc533839b0ee22dcc6dc86b31b6e1b741388c3d0eba108c6b547718d9e1b4453386cd1786015c2b8856b08821b746db86110e4311945c846dd80ae1b4436783770dba0134135439b8da21b3c2d580570ae218ec1cd853596e610ec21e439b883e10841cd8535075d0e6e1cd8d6c8dbb0dec12f80b704610e6e36786d114ce201c02b804106ee161c33085db038a09aa1c5c5ad07ba16ac02b80410da21b3c2b886dd0f66359421e838307da2fe401182a10e422dcc1c58b9b07361a745db472180ae364436886cf0bca178c523823f0d262d9c1cd87cb0cc514d61bd85348dbb194c36e40c3832e030c5f887208e2f083c0f446f985b2045a2d8c3dd0da21b3c3aa85b10b5a287a37ac9e11a091b86131843e873715c42b5847d0a050c6681b87a880af015c1cd86511b8d015e1cd805706e236a418c85d30bae0a4218cc38706311b6e16382af055119fe2e985868c17008c84543df87be355a1cdc39b0706182c2c8805700820dc42c385d30521182e2c880410a37175c2c344eb8bae1e521cdc64f008e1e6c1cd44af86e20a2a14ec29d18f103961c2857106ee14040ac81ff000e03940cc446980821b4c36684590c59102e1b8802905250a760368cf880b330fc3598c4280af164402b85d500b20e0c14e405780b20e0c020805707b7175c08743658bae098c12343198082) (ReplayFast.packedGroup 6 0xddc13880090e72032a0cfc03f06f608c402786d30ad60dc40468465052211b43068a8c82e700fc1bd8599046218ec03b808d1aa5036636886cf16e61794523408d807e013c023834500fd00fe04681fb007e1b9c31d80d90842162c2cb8d68807f1b9c0fa803f03f6023431d8173033e1b44367824304ce2d5c5b983bf16c219bc2c58db284cf013c02b8571073210f2121c1f502e6013c36886cf0ad61c840fa804f00ae1b3c2b8824317962cba121c6e7011a07ec31d81f50c7a05cc0cf83b5009e134412185650f9a165c02780570d9e15c421e8a0305d219b2121c0570d9e15c42b583ef071210f42328b5683f7013c36786d303ea00fc04686e700ae15c42cb843d16de24e435980c283eb013c2b880570b2e10f404686e70b1607d431d85e308aa08fa0fac03b0b16013c2b880570b2e10f404685990dce1b4c36884550d2235c40618d2316da27fc0fa85b30721036604686e7009e365c2c58d8f0c76036401d41738b2e1b9c02780570da61b3c2b8843d02e608fc0fd861116dd05ce2b886e702e6113404685750ad610843a941fb8dce0234027857100ae10f40fd803b0b3205cc226860d088a067c02086d30da227fc5b68a8d08160a041ee82430cd6347a121c04f0ae2015c21e86d30da22db401d85750ad607d41c8875283eb0ba43b284830bda1a44335831d03722aec32e8b5b0a2e13343208ae90c9105ce373860d088a067c0468599009e010436986cf179234440fa803f02e618442a0840b14360a041ee82431aca1b4c367804f0ae2015c21e8b6f084e10a43688bbd05d2099c242865d07262b043b281b9090617aa133c6cf0da21b4c5de803f0d862e5c26687850f9a19ac3244243809e16341fb8d8f04362fe20fac597011a1b9c02780570ae210f40fa81fb8c222a020fac03b009e1a446cd419f811a166402b804f0dce1b4c2ba8377008e09ac0cf81fb048609440fa804f00ee090e0238d4d089203720fdcd11089234320cfc59906ee015c023826b009e15ac22f808d0dce1b4c367857103f6294c5c6863b0bce2d5c21e858d033d07ee2cc837700ae011c135804f0ad6117c04686e70ae207ec2f4846d087a0e642c68341033f067c6a941fb8b320ddc02b804704d6013c2b5845f011a1b9c369857114a218ec2f1846d087a163481d41f58b2e162c1ff90c10f6618ec51e408d80ae02320e9c6d30da21b3c5b78a030b5e2dca0e6c37b0046090a0cfc0570ab636aa0b9c03f0da61b3c1e28a9a82c300440bc80f28163120c2f6404f8162013c47640df8076178c01f40b191d6013e02b804f011b1b746de404f811a013a045c20d0171013e0e6804f0c76037c045858b19d9022e31d858b00e6354a027c04f01be02c41bb8371011a0c3c045840f02c21a64046814919f9058602b86d30d9e0ddc5918b010bd2058451b408b86e2037c1bb808d061e00ec0e6860f0da60f7c14881f504fe022c53e86df1549013e027856b06e2067c0e981730346037c04686d30d9e26fc1bb8371061e33f434a898a82e7067c0e6860f011a162c0b941d3833e037c0e6860f0162013c2b58371007600fc2f1823f081e068c01d803f0bc608fc2f280570d9a0ddc4ae826b04de02442c7815902e5067e06f804f00ae1b342b5837706e204ec0cf830f03f600ec01f85e503a625720fdc37101be0ddc09d830f009e15ac0cf81cd0c1e1b4c1ef829103ea09fc4b0896b05fe099a06fc1cd009e1b4c368856b06e2068c0fa808d03f633346e38cfd0306037c133866b1379099e02b8dbd0c7604562c58db481bf073402380b103ea013c0fd8ccd011a33f40c180571b7a15ac1b881a30d9a00ec01f887d0bca08fc4ae840f01be045409541fb8dba193c0e681f5009e33240468cf9030615ac1b881a30da61b3c2c581fb1b6618ec4df408d8afa02340f941fb839a162c3278db30c760e6a0fac05718e631f463c86b3007618ec2c58c70839b07d42be81cd03e6015c1bb837103f60c3c1338275095e0a540e9c26b03a60aaa14ac57f012e2b0c06442758afa010436986cd0c5e1b9a133c0570ae20ddc00880130c5205f4135809883eb02c42be81cd03e6013c2ba856b06ee0dc40fa81fb061e099c22c82ab09920a52133c37700ae09bc1b8830f0ad6067c6638cf51aae19f40c1853712b107ee2be804708d21b9a0fac57d03ea011c2348c7483eb15f40e681f30162013c02b85750ad60ddc1b8830f04de1b9c22c8c5318ba31946398c7d1826132417f839d04a628ca0f9c501039d07360e6808d8ae2015c058840f03fe0e8c22181f7009e15fc2ba856b06e2068c0ac808d000e0f3426441cd839a013c2b580b1081e15d426481f6839b15f42348cf500da31d20b8c693132105862cc826a822b15fc02b837706e20c3c0b8827103ee023c1e680068163013c2be857f00ae15ac1bd837706e2105c3ba819f01620c3c02383b1022a08f40b8827102c2023c6638cf51b82001c63a80230052060c16e822f0f1234f4164894c82e315f42cd83d482c31bcc2b58371033e015c369837b06ee09c4044808f000e00a416e8161053a19c4359901d18fa1a8c423416186f60dc416e8161043d0456023857d082e15fc02b80410ae2091c205800705020e9c221810b8b164332058c5970afa105c08580b1022a011c124824b07620f5420581f2822b1a646af40b18216)) (q (ReplayFast.packedGroup 6 0x10f404286b3007e1b4c02086d10b8e0f742e4820b09e6026c6b78d4107221d8c3b28fe30efa07a4306840c8137020c028857100ae011401d8087087a021430786d30d9e0dc43498b6f0c260a4c547408380a215c402b80450076021c21e80850d662b4c0418d1e810b037c11f407f8da61b3c03f8a4314ba178c52d4083808a00ec043803f0da6010436885c707ba172410589391ade0e443b4902503820abc026407f849a1b4c3678fe501690146022803b007e1b4c02086d10b8e17241fd837b21ae08bc3278051016e3702028c0510c9e00ec02280871add014601d90d70da21b4c020803f0b9213cc36e842104161b3c026865f055e121458180771a09013601f8ff280771b743bb804500761d0c02b803f08ee13cc1c180410da61b3c2b8864f1ab61e1c1c484210b0e10f411f85db1b8218ec3488b6e80772b1401d8777093e194c0228383007e01048308da080771a742b8856b0a06015c36986cf0ca6367c31d803b0d222eca022c04503c2011c279803f0da61b342b5837108c20a2c319804d080a13cc0d6825518e9013601f804d0f7a13ca022c03f009a011c2799039008e13cc1bd837706e2011469290d700ae34ec01f86d300821b442e383dd0b92082c1bd8d01045e09441fe80511a55011601f805509e601dc3d2403d89e61ddc01e804700e2317201ec03d0052316401180c90ad60dc401381a3007e010436986d106f60b746a08045079a0f1c2e3807f1a72016438480db10ca19c42b04045807a00a46a0837b06e2009c16e8c590eee0ddc69284f3007e010436986d1010617240b983c3008a11340888d3c810700f40148d4106f60dc401382dd18b2008c279803f0da61b3411a8707008a19cc22686331a7900f63bb84f3007e015c02086d30da21b342b880850b92171c0418027010e0f0c1e3803d0ce610f4319809b18f236e46e0893905061134545409b86f60dc40f082dd0da61b34319856b03460114180809b198e31d4164819f026d020e3bb80dd008e1b443698041007e02142e481e10ad611843398c5d03e2020a042c777007e0214023804d1aa502160f0877709e615d42b5837b06e2009c01190690346032411a810b07860f1c16e80850392313c5ec8c79042a0b240e6c94d13b603e445341c986f60dc40f082dd03921fd40e6821518160b245f041cd92a6281c053884283930dec1b881e105ba15d483481c9039a19e466441cd859203f407d8c0b042a226a0e4c6d30da2067c56b89d90b5e2b620cfc21f0da21134166866f1ab63704088c5db082d02161bd837103c20b742b581a30da20ddc63887511b660114164821f010a19bc166410b86f6078401182350192009c3bb800509e600fc020837105ba04441e6810b00b21c2406d88650b0e067c6ad8c790bb611346e0419f8ad60dc40d186d1059219c42b08c4e82230dec0f08023046a15ac1b8802703461ddc002803f00820f4c232811120c2354a088c37b06e2078416e803f00b21e2c08888651992302c07e821512a105ce69c81111a81042e0388c7081971cac1c9408d87f644d2027cb1d027e250a01fc03f009e13ca01fc75502e600fc000819f039100fe0658047007e023431a80410b16433415084c111d900fe065810b007e02dc02785750ae215ac1bd837105ba131c15482ad0cba0c3428481fe8217023431a80cb008e010408582a0839300fc06580b7008e0dec1b886a705ba0ab20cfc08d0196011c2be86d30d9a010401f862f0afe08f404b80bb21bd05ce02780570ae22f2a065c0770195030e02b80c31b79045606c8b6c8197166404685971a8e013c2b88057087a032c6aa86d30aea0454004912921be2fb40b981c90bca235443c8031005e1e6c0cf89fe8393437c027857100ae10f4367857511ae21ec018802f0f36280c0cfc5bd080d05ce5f6837700ae09ac42588b1006200bc37a41158c6a15f436986cd008200fc317862d009e15ac86584608197015c6aa84210b2e351a05ac6d30d9e11c2046c0b50b2e023205ac04f00ae15c4220823f06ee166413886cf016a04542c58dab1a3230ec12b8691149102d602b83770b3209c40278571088200fc36986d106f60dc42d580cb016a36f46908c470f7e095c05b8a45148e08c486740cb8b56015c1bb82710d9e0dec0e98a49046202dc1c540b5809e015c2b884410d2208fa046c37b06ee0dc4046842521661084046403f8b3200fa046c0571ad6108c61e40518842278201fc03f011a16f41bd823700a22bc431a408d807e02340e4858b02e502360468047009e00fc0208599016a07341a28280816b0dec2c58230811b1664027808d1a9a015c6c88d931a2209442b5837108ca0a4405a408d8b1600fc02b837b0b3208c404686bf0b32165c0cf8d1d019635b20cfc1f50c76067a0fac5990b2e34640658d68833f00fc1bd85990462013c2b880570b2e10f40b9808d046e1b4c2b5837706e200ec0cf84211a12351c128846505221e0c3784173807e015c1bb82710afe4352065c599009e15c402b8597087a108436886cf0196198c15786e7047e00fc10581c10e521c9c3bf848302e618ec308840d0d3a36d20b9c19f049a17b2065c03f06f61664118820b090a02340658d1d1aae09444e18ff48197165c2cc80cb0842013c2b88057087a05cc0cf40cb86f600fc11b8231004215fc02b85750ae2) (ReplayFast.packedGroup 6 0x15061bc8017001608ba065c02d09e630ac1bc81b5036206cc4108895005e243c29a82730a7e0b1c0f7822f184a005c0e581e5182a247c39a80d3019514fe0d981b1112a06bc47c8001022e248407b8c188a6b06c40d788f9036a208429b891889e7003c00a8bd30032305429a812109e514de0528c1089e7000400a8c19001e0e2413584f28a6b00540da81af036614be408889f0a2f027c60845038002048413f44f380020de40d781b106ea0dbc0d984f30036005400c8c21045e30545e98c25041a243c4a888a9027a04840678c1d183227540ab82a5022d13ce000857706f206bc0d883750ae60dbc0d990b31a522fbc00980111a0e08bc647820d121e2544454813d0242034466d8cbb13e2056412c811889a30fb41f18bf2899b0bd4176820689970c1402244c582ae12fe2938198895f20d407b8814893f162439e448986e60bb40ee81d70b2a09ba0cdc2a308ea066a238c623030111b617781ef046911a623482ad08ab41941a681a1097e1152234c3530226068422ac54d03ed113626f84d7054110a6293850684cb099402244278aa2060216dc02505b60822212c1cf0847152423344178a4a038206cc52f01b1102e12f8261088510162a58108851717741a8828a81b303640708327049104462aa811087ef193431643f38bba0ec4254828121720c062a3830087c3154c3ac43a78026097c1d383e103bd0fbe139824687c30c8402243df8bb6091a1eac5dd0586091c1a58044878f14c40cc43c58ec60e4a1e1c52d03310ea61f68390874f097c009874705ea077a1d1c4d709910e762a981a083e300a40f84329801a0884194439b86f600da1ccc529008d0ca60ed832903b90e2e11185a103b60004103437f805242e21bdc4c50ed10dde1f2839086e3155431543558b4e1d6a1a2c12100710d062a4854f03ed0c8e1258323048d0cb6114879e863b176c2d286368603136402b417d84c60e7c04c8097064a054c008817c85ff10bc1f9804685fb17742d3802904960814123834905d30bbc14e42cd84960a74123411386a6044c2a981a285871774124429d8646011214cc5a10b990a5610282010b020a2e1a4824a84ab06d40d9802104a909fe612826b183109d6669816319110956006825484d706bc0d986f884cf06bc0d8825b861a055a12ac22100b5090e00b81b1036641ba11fc2fd0941087e00c80ec83f718941d641f587c616d41dc903f0f4d07c62d3828083a704041de81c98ac61dca0d6c4d70357153c023419f865e05f20bdc4db037905ce26b853e82df16740fc41378a3e1b6482b90910b9e05d417f825a822b1544088c3550211042e218877a81b30cc430180e08193004407540c39246049205bc58f03b102d619680e081370a1c1b2408d848e0d2c12440878a4614a40ff408581920252041c5d9086e0ec201dc03b20f901fe01d82c280b300ec0bd405780760a6202ac03b02dd013601d8c86808f00ec2bc404580760dfa020c41f088a0ec201fc04f137100f60a0892c807700f434c86530d3a193c01d8385007e015c02086d10d9e0ddc6dc8787009a197c86b8587055e121468f85d90bba37046ad826b04a2070c39487270e561cfc1ca823b083e1e8c20a807e807b00ec1c2803f00ae010436986d106ee36f401e8db51b8e435c2c385d90bba370c29a826b0d8100f62448059008e357c6c3803f0da6010436885c707ba1724105803d00aa1c946a18fef1fc6011422283b880b300fc36980410da2171c1ee85c904161b3c86b80870cbe19846918d71090a0abc028c99f0725011636986cd03d209ec1398778807b00fc02086d30da215d42e485c7041610041168d230a6a06fa01dc57100ae026c86b8045007600f4061808700a236d401f870107ba189c607808506f6348c11b813700b21aec3928481021616da02cc6d30d9e02d201ec03d00a200ec0d58084807b00ec0888d7101063334028803d00ae010436986d10d9e15d41bb8b7316da036402c85e507ba023408a8db5080e18ec6e180b704d6088416c8206822b00ec01f80410da61b442e48ad304162784691408d80b2014436786d116e61b4c5b685e500760444022803f00820dec08a8db5011a172208ac03b1a860f746b890d71a46083c4f04111a1ae014401d8045010e36d401f84cb0706015c02086d30d9e0dec1bb8237026e27fc501863b0bca370c4e3906104d5036636986d1022902d62f485e71435020e04180b501ea014401d8045070600f4279803f00ae15d41bd86150c4e41a460780d90242440c65540d98da61b4436788e50bc623a2041d0d70105016601d803f00821b4c36885c7165a01646da4083816a04442b88057010602d4028803b008a00fc02086d30da21b3c5b68b730bca348c06c85c90b8e021c10583dd13c235c206cc03b06ee015c02880b50da61b445b680d904d6348c3678b730bca011401f8173099635c46da80590c7627846e1820f016e350a0b9c0b50da200ec1bd8237140204de6da8c0f0436348a088c05100ae1b4c368857106ee11041388114816b02d4085c03b0355037e49b899d027e2bfa06ec8f112b6051c4ac4083810610f206dcbf10e2902d62b8805700a2021404dc43d0882020e00a8045070600f4003405180ae36f401dc6dd00a215c402b80450076021c21e80850d6624e404180510ae2015c022803b010e))) (q (q (ReplayFast.packedGroup 6 0x28e0058011189206c40d7800b002206d404f8833104200245ed837506f2004c1b78c850146085c0d98811024615cc0378071031e323464b868101b6038443a40a3836a06bc41981b3102203dc42f8379108208bc0f7884f01563122050c1b5035e20cc0d98811023221bc07c8c7e813f000400580130022002406580d7014206bc0d880a3013e05644cb81451901028e000800b0026004400480cb01ae02840d781b1013e056409e8c8081432f6c0178379035e06c40d988f9121e08bc05081ef022e248407b8c7e814306c40d788f9014a246204fc00b0022032c04f80a1189206d40d781b100da01bc03880a31902323464b899301aa055a050c1af12c6028462440a5814a312206dc1b50ae610e40be40d78016004406581b3035e227c04fc09f1891035611e840f0131032e27985770ada06bc2b981b30196227c04f8753036606bc065889f03622254279800b027a004400980d5199e05640ab80d7119a121c6898501061a343c03b8d0281af06bc0d881590aee15cc25085011a1e01dc1338d0281ab06cc0d780cb113e06c444a84f3001604f400480110aee15cc06a8be302b2055c06b88cd094214045fb807704ce2faa06bc48717f614041868bf700ee2faa06ac1b3035e032c44f81b1112a002c09e809f03ca05640ab80d70a32035445d82a5117a0cfc06d831b053605d43878715178a2fc40cb855d0181036e0d981af0196227c45d800b054a22f419f81b1112a04f404f836f115e023c465846f0352151420288d281af0e4c3b1876908fe141401c80d7053e0c5c0dc88af011e232c28e846f02ea036c06041e5836606bc065889f0362225409e809f18a1072e2bb856d0b4e1322065c00b0012004400984f3000206bc0d980cb17de04840178cbb0232045c163826b09462fbc0908cbb0aee0de40d885731a5208bc05c890f1ac2034426084a113e1032e005800100260024065802f17ae06bc0d8806d00de2f8c12d8bea8197032c1bc81af036206cc02888f9121e08bc0e581ef022e248407b809f1899072e0d881af11f224640528bd7024209ac62640cb86f206bc0d881b317ca04840178cb1022e032c47c890f045e07bc0e58918819706cc0d78be5024232c408b802f06f2033c06589d512ea08bc0f78a6d0397029462a40cb836606bc08b8379036209ac152822f02ae278c4a8813f199d002e0da81af001620cc0d888f903ce072c4bd81fd047e25440f7896301423042005c1af0362002c17d815702923072005c00b03fa06d40d880cb1042219c0e580cf06e2217a065c00b03fa13cc615837906ea0dbc29b823f043230940f3853f01960b1c5e981e5001a1cb413f8c20843307f411f800b09e630ac1bc81b506ea0dbc0d9821917a609540318c2100a214d40f7853e84330784005850303f9002e60a800b17a6032c10c8517182a002c5e980cb039606d442f886704d20dc6152885a84d3002c5e980cb03ce13cc6158017000206c40d982af01de1214134839b072509a61b7837906ea30840da820b043630e42d082050372212411e826884ff3fe4806839301a6070211fc1b50366082c017806317a507f60d981b103fa225210cc1af03620bec09f8157183907f60f381cb036622f40da8811035e227c29b88b503fa156c0f080010aee15b41b7826b04fe310411f84c902e607c410c8371068e234a11fc1b3119e0a8425a8c2e843306d40d981e7039622f440881af113e14dc45a81ef00c613cc4668219019a03542b0801c843306d40d9881103ce072c45e81af113e14dc45a81ef11520a7c0318bd306f206c41ba836f182a005c0778c21054a0864463813f182a005c5e381af03620dd460e86a502ae0c3418b831b054a09a451641cb83ce00042bb856d036a06bc0d982c7022e30640e5820b00c6081c5e985a71882132461784b5095e00bc46741cb800206cc0d782c7022e306411f81e709e630ac2978221002e072c5e98c15024200e445d847f01aa0f12297c1b3035e13cc6158379036a0dd41b78c210a822f4c0058c150a5e014606880cf00a115062798c2b06de0de41ba8c21000206cc0d782c7022e30642bb856d036200b400e854108fe00e407b80fb132a30440368071183a30c449a81588a8306c40d987250ec6150211fc1af0366254407b88a883cf13cc615800106f206d40d7837506de06cc61281e700c62f4c11f8c15002e3084106884112a222a429b855503ca0b1c07b8117183115560d881b30e6a1cb4395900d0a830e4c0e08485055e03ba11fc1b50366079c0318bd309e60de41b780cd003a08fc2a082dd0aaa156c0f381b50366018c27980cd003a00040d7811904b2233406a8561857e22ea12cc5770ae609622adc1b3035e227c0d8815911a2050460e455583ce06d40d9806317a6309427980cd003a08fc0008577035e15cc06880cf0242306408c84a30aaa00bc4f880b9094213046174555836a0afc42d4541836a06cc4eb88bd005e217a11fc2c720d9079e6128001035e06cc2a08c1503ce0b1c08b8c19059231020f3c20b036a06bc0d9823f1022227c29b84f318560de41ba836f0aaa2f4c0068c2103ce1cd4396872b201a0e4c06a81c08aab00e481981e4847f082c2798c2b000215dc1bc81af06ea15cc1b781b301a2033c0288c21001a071c0e58bd31572048411f8c190232128c26080b9185d) (ReplayFast.packedGroup 6 0x4fc4da418b835e06c40ad856d06de0424095857706f206f4281804f036a06cc32385c10b7e018c14f818b005e00d4438429f835e06c4488813f12a90a362bb8379037a06d443481b31192013c32385c10b7e27940c6c063005e062e6068c090d663012087c5d3021d06260ad8189163500fe0ad81af036200fa0c4c1af0362145a0c3c59d0da9056e0d781b102b6063a0c2c64f19f505f62e9849e82e30dbc30f83ad0b420a320b6c2a30b71053e2ea81438872073a092c06f18a1002e66d857702461004005404f835e06c40ad804f19f6013c0d781b102b605f2081c72f0ca233da029c0530d361a544dd405382e22622027c053029e013a029c04f035e06c4029814511ed014e0a5804f835e06c40a1898900a62c640278347068604ac19c8a7a809f06c40a18927035e26240298b19075605b4027831f0a3e183c0d988c9053e2c6c26a82eb09a606d443484af034a040c09585450c961fa43f58785010211ac14b8b070c4a29ea081c3ab036a21a40d78989034a0ce43108a7b160e0a5c2a1846b0139014e0d9814311920a7c58d84d30362249c0da8869035e26240d283750ae6040c070804e8093061423a82a3013a0da40b3816b0092447c029818302490616151818482070a8c26a82eb063e040c0c2c18d0316061c1b48049223e14ba081c31f0a3e11d415184d505d602742238189030a1b94029816302050a7e2698143036623240d881b510d206bc4c484af0ac60a7c17382e313ca2adc2798541163204ac23a8545036623240d88927035e26240d286590cae2c3c0278519099e10ea269c4af17a10a7e0a185650ac60a7c0d988c90362249c0da8869035e262425781a506d242ac88f86d909a6279401783370ac22c3a269c1430aca158c14f81b510d212bc27984d308ea2c622b2c1af131206c41a380d48ac706c40a18927035e262418b831f156e195c02744d3836623240d88927035e26240d283692156447c36c8561161e146426780d1013a061c092421da23e0124269821c8ac31954027851f0c810a7e0da8869053e0a8c4f284f3163115760d782e30cb225e2116c1af0fc21954116455b835e06c419d80d58a8204aa062c2e7053e00bc1b480d5009203120cdc1af036204fc2a0812b036a20dc23a83130aee0de40d28657037a14144dc85ab1b8a19043ee87df0f761e1435a819a8673188c1d5422d8c8226e210ec03108e604a4062c1630189050e0a1821c81ab00bc14f80d5025108762b98375036208740708942843b06bc0d889030672140c18a822d12820bac26a821c8aab183c0c0421d8d8e06c40da8825035e240c257856d034a0dbc6dd81090256151410e85ab0c9a24fc151863b0e2108760d886c7036a20940d28555127e0a8c10e4555835e06c448185450756183c32587230fcd08b6281857706f206f42578dbb036206d441281af1206155449f85e30bca037c48a822d181a00c401789310b8a2442116c1b50ae606cc2ad822d0b8a0ff4822805a845b06d41ba81b300c60174116863e8ab7007c63d8183199515560d881b5104a06cc27985bf1222018c0178c0c8a8315b41b78108895f15b41b78109095d14fe0da81af10620a8c4c54537835e06c44c68141125500f60d781b1007914d60d781b10366224c0a0889c8a5f014c0b181248a2f250409f89b68a0b04fc28f89b88a0706bc0d881b3114604fc44b44f38b821932257c1af036204ac2b9837501c211fc202870488ff06bc0d886a10d2a00fa202c1af03621a4c01ec03d131d067e293819e860b0c1415543c5860609221cdc5dd07610dc604883c686bb4344180873286b718741d6433f861a1d3217dc30d05850ba628081f685330aac17682ac84ff10cc0ea41ad8692077c1748b6a810f021c0fb81ad03fd09a62ec81e284b7055c283425984b201940368c1c84b330440338c50847f0afc5b542318ae615b42bb875300f200242038bd704330fb400541a98352309c0378c10842f06bc0d98ae1136203dc47041fd835e06cc57389b301ee238a0f7c1170236009c26140a1814219443298dc483cf194462041e58ca231da0d4c06900ca316a0cbc577036a06cc02d8063001e0ffa0cac06d00ce304204fc0230aee06d40d983ff013e018a065c3dd00b902860ca80cb18d601b40504195832a01b463d864f18ed06560658501031f33ec0bec64f19ed05de81e81be82eb08344f040a18142339a091ccdf07ca2f8a065c0cb01ad036e1f2800a81af035c6cc864f1b29035e03b8d5d0c9e3562065c56d0ae6099c28440c3835e06cc2fa40a5814a352c0398ce2814b01d403b8cd681470afc33340a18a02369c3278da2813f0de411b80210461002e0da81af036206cc00084f30016004c0088009013e2084408883301420344067886d10b6196432d865d10e621d417584d5063e147c051825902b221c40a0817519b62f8c667871300a2425410d866c814706d40d78833036620440d8882106f20dd41b7811910de03e46588bdf19760144105821b041a1d4414c8cb4814306d40d7809f106606cc40881b11042002c00884f300020dbc05080a504b2028c4368519099e030c06580d7032a1514202887681af06d40d78833036204f441040d582a22e3a065c71d0e3e415c0a8817706c20492061c35b06ba030c0bb40a5836a06bc41981b11042056443881411901)) (q (ReplayFast.packedGroup 6 0xeea0c6c24d07dd021e04381e283170e5488883bc83131484023417380460fec1504171861a0aaa0b6c437008d05ae834906b02d313741e9415b8692132a03fc02100fd01f62ca807c82a30054118414d8b3206b20a5c34b074d05261778488828f002480d4143850a0a5209bc2fd06a9028e2cc80a28257151c0b941298b1e0e2a093c2870639037e186815e81bb0e1c3ba40d58bba073a069c34f0669034619783708187009c06140c58b4e0dfa060c5a70e9d02f62ee824a814f166c3ae4099804a0b4a040c533058901f62eb826103b2077c006824708da0aa203dc3ed0725014e19880518a560382027c3832109012622882830f19010e28685670a1500fe25a83ba807b0a0c80a861b020e1cc2017c1af0362056c06a802f02b600fc01e8147035e06cc0d8814d111e0bac26a81b510361b2402785e1034a1a8429c833b0086242428983150b9e1f7c3f08785010211bc23a829b11f624142ff80dc808700f419d803f0a721a84017815b028e06bc0d981b1029a223c17581b510361b2402785e10aee069402185110a1e23ec47f85fb0c06241406e82a30622050c04085ab0b5a1fac47c864b0cd20e5c308866f07fe23f41df89008087013c0ad803f007a051c0a68043067614e4350802f035e06cc0d8888f09aa1b240d2841b0fc616c2021c1b1036a06bc40d846f08ea23ec2fd8904807b00fc0ad814502b600fc0d781b1029623da017c02f007e056c0218141035e051c4c68515009e17840d88541017a04ac01e8539080a0c7c30387d50fc601241af853f0c96170430783ac8093010c0ad803f028e05040d7898d017a00f418f8515009e178430387dd0f7600bc0da88310aee0de40de85ab0b820124321898a805f00fc0ad8043028206bc0a3898d036622740da88310a2a013c2f0894f05ce00bc05e803d063e181c3ed815120fe0cdc4c3865912e6033c158404988ea11cc4c585bf1309010e01f815b01a606bc0d88537029a241a01fc1b1007e249c0ad81af0292240a01fc15b008600fc028855b009101460da81af02b6010c09f8837009e06c436586c7053e26e42fd85fd133a026403e8bc6807f06d40d7815b008604fc41b856d06de0a5c1518969053e11c40da81af02b6010c09f883705460a7c02781b1053603742ff899d00fa17f401f85f90be20a5c4b487ed00a631141cf81710b0d01260d7815b008604fc1898503034a06c4024855f099e13544d681890a8215740958081045a195423f4049835e056c021813f0a0606c402482eb05c606244bc85410256195c23f818b03360a7a024c1b5035e056c021813f106e0c4c281804f0bc215dc0d281b1083202048558369091a12943dd87e120ae447c10e8997009203140538051013a141428e81670a32037c09489ad0bf600b41cb829f080e16ac0a1405182b6010c09f81af12aa265c0da88370626013c2f08559018216e414f85c3075a014401f85cf00a6188431184a7134901460da81af02b6010c09f88370626140c02785e1036217f42fd80dd133a01ec12e812700a210b2060c1af02b6010c09f856d03620dbc3078453134a119c1df89af0a7a060409540a7834a010c18990ab009202043f084190f762fc40da81af02b604fc41b804f0bc215b40d8836f02d603042ac807b00fa037406f86030bfe00fc14f85cf02da15540294049836a06bc0ad8043027e20dc189804f0bc206c4237847501be0a7c2fd85ff007e037403d81368087056c02781b5035e06940d881b30fee2624464886902d2010c06881890d9213542c8854102560d1c0248b19031a16ac1d685d3014e2c1c1ad8586814f06940ad81af131206d443481b3119203440c486c909aa010c0b481b1009e1504095834700922c642a285e108d6029c0b5829b146a17f401f851f0f0a1db20b5c419013a2fc40b580c0831b1b242f0868f0cda2c743e785fd01020a6c51a40d182b615940218169036a21a40d988c9035e262402785e1034a06c42a0812b0d8a034458c82a3009202042af84cf0fc22c3c3038655163903460d781b102b61504146812a808705a40da8869036623240d7898902b6013c2f081a503620d9c17582e303122adc2a0812b0a8a195c32c803f161e147c26780d10c0e010c3ef807b00fa1e1451a80df08ea17fc58c416982b6013c1b08363063605a418b8165063e28d455b8b1d0bfa2c640c681b510d211d40d988c92266133c26a8b0f0cb206220c6ca35009e17cc55b81b510d206cc46487f706f200b4017803113ca2bdc0e290af046d050e151847505bd02f60d781b102b6013c19c80d30282150409585390d8a06d441885150a6a06940d986550cae03bc4c38973099e034417180bc81a7056c19c8535009e17840da81af034a06c40d9881f11ee150429d812b0d8a063432a865701de249448e850f099e0b8c06980bd995213c42778c97091617540a1878f0f3a3054386841d017a04a20c6c1af036223dc1a3853b036a207c29a857706f206cc01e84050a2618143ea87dd0fc61eec325860f037a16ac1f889290b8216fc0c6890c8673013c0ad85e10aee0de40da81af036206cc0a3814d1036223c2a0812b0d4214e419d833912120c5432287d50fba1f8c3dd864b0c1e06f42d583f1120a17042df818d11dd0ce60d781b30362223c32a865701de23fc47a80d319510a7e0d781b1127e) (ReplayFast.packedGroup 6 0xdc105820d047e333a0f2c3b504d606a413385770ada06d40d781b1036611dc26181ef02320b1c00f81e519a62f8c67b84ab017208346678561878209622afc1a904ce06d40d883c10126333c0ddc24d0375157600090a08ab71cdc0f64559836a06c4004809482c7324c0b18c2e8a8715642a18d368a7f00bc0d7836f03620dd429f4559841a085468b41bb841a06ea200cd330ca234fa06dc577076a100406d4175836a06cc0ba43fd835e06c40ac421f836206cc24c821e874b0e940ff43b78b421b5202ec3f5076d016e0da81b300b6017410583dd0171032e0da81b3001e016c02e83fd019515560508158895b12b425a8da28a832fdc0908c968817088c2d08202879f230c45f866f1189032e1bc81b50366082c11a80cb017105d600f805c813f174c3ca408f835205d42ee8385071215cc20581af0362023c05084a902b2027c0048258813f0e242b68007013e008c0b7846684e311441de41cb84d607dc0e5851a811f05d4050808e82eb06a41c485730dc210f2047c1af036206a40178159048208f41c4857308160934138808f04c605d45eb806d17c505d620f81af036205641c28007095205d41e681f7079e134667d865319cd0f3e19481e580da07920bac56d08ce05bc32681750b4a1504317427183520e242b9840b06ea09c43008603079d05d61bc822f071215dc20081af036213440ba854313c2254448789f50282333a0bacd1702ea34da2a1c21b042a33fa1e7c5550952111420f8559079e150c2ad806518de1e64631455b98721e646174559870a146a2aac4a9032615541c4847f058200722aac5770a860de40de86608a8715b42cf859d08cd14fe0ac830e835306a429ec0a1005e15dc2b681af06ea0dbc29e412580e60492268c4d117fe0f946bc453d80b20c3a29dc2b5055114e615f85990cc913561a684d4826b137409a45378a9607da29ac1f703fe135c2a784c882f706f40bd84e106f914ce193852f882e05fc070433583020cd42a881f68a570bdc15444dd89ba138c1be435389ae14ac023419d86a604740ce451f803e045a0edc59503b514761a482dc8a330bcc331414d857e053228bc2a503fe039c0ae451586560f0a0bfc49503fd03c637d821520660d12075c0eb01e214b40bf419184ca0642289c59f0b0d14462ee8309210d143e0128116893f097424f450d8bba091a285c5230a11076615f81d889e713cc02144f9859e009427c82a883b316640ec4505804e0a5a281c2ad20be0aaa197c32f02ad13e616882f7022d13ce2838523073513960ab84d586a60ab2269c2b90555133e13885d70495132e01282d9040112ee1868244895f0c2408444a780020afc154814d829a0aaa252c37d0002165c18040878b02021c0e7449f89ae06aa246c52109ae151c023430186024282244c2ed05e61982180c38d060207fa1ccd0a1075e135c1cc43f98b3e07e20c6c20d0dd606340f4408b87ca022a074c02101d105462d581508537176c14d42b3801e0aca146c59f051905ce2cf817284d70094135435786ae0a4a175c48909fe0baa0b4c4e502d1015e1fc8056891705e40ab448985d613e4023447f870a001a23dc44303a911b61078436858b116486842298b4208a4162445388a611b223ad0a50ede0ee2236cfef1fc60ee423681e885c70abc171414f829e3cec2ee8f50829f175c2ea8f348137026c0a742558e521cd412a447389de13b47e24471a06e0952235c5d708d50cee806833a88df1544071443b8baa10ea236c20b0b9511ae13184390c11114e31c8618889f01a470940ff824203fa223c0691c1910ee22b8047086a13e40e74437a1ee06fa216c7670cc90e5e1cb86530ca23eda20ecf290ca20fba1a1c3fb0ca23bb212ac20f068503a612a80e8883701dc0388e7e883319447a9440f8ca61944763440d8ca63d92194c06d18d5014e33280530cc1081e0368e7281d30ca40748221040e07741a884cd00891016266803a87ff199c32f82f985f205ea14bc5d9052d0fee770864f1dc50fc67ee864f1fb50fbe78d83bf8c9e3c721d3cf590c9e3d6a1cbcfa50c9e3e9a1c5c06d1e210d161f6834486ff019c706437b80d238fa175c1e305d6073a1b8c1e30762103c0f8830101890da610a81e882630bc4098435f83060d7a1b3c06d1c350d8e0328e6482ef083c0bb8716865f0cbc124436188561a0a1afc4b502010d760378f9086730f9419c435b80da3bca1aac3e30ee61da41dc80410d050d0e0df818d0e2d0cee15781c086731e5c1bb423787c637a2102c20504120bbc11b433787ca0ee2198cfc90c9e3f1a058c0b10ec901ee7df864f1f7900e610d812107da01ec1bd8038863f1aac23d431d87c640347fc844f037e1a0c2f385b486370f8c88a43178a921d7a18ac17901d90c4e0898156862315f418482ad06a2092a17ec1e30762151c291850685d7115c0b6409b81361e82049c1b1036a024a173c3b10a92141a171c20b03810b7e1f283ba85a715ec25b844d06f906ae0d581e2858b008410342b185e204d2151c35703450a860d981b101d50a7e25b83f901810a6e14383228137152404d8466852f11640f1835d07610a5616c82a8851b009c1fc84bb054109762908529039d08c6210840c843b15f42bd821c845b13ec264421d87f216ec023854b0c5907161f183ba835b0044078419b8ed6)))) (q (q (q (ReplayFast.packedGroup 6 0x4f40d781b3115603dc4a940a58aee0de40de836f0ada060409e80a503fa29cc57189db0c2616bc6d640a58aee0de40de836f0ada06040d780a512be260c4c086130cde36fa052c57706f206f409e81b301f2030c1e788a70b5e36c204ec13d035e06cc04e83b3042d027609e81af0366085c07e80fb1149024e1ba836f061e058a047c1b3000606d4159803106ea0dbc047858101260c3c052802f0a06176420a802905221bb41024093811e000c2b685730bba142483b408f80060e042bb856d06f20dd42b9808f037a165c37e84970b0e07fc32f83cb0a12042c20b408f8b3e1b5202cc003036a06c402581e68073000c00c82a08007000c005c1af03621552001c2590072028400180cb013a023c2bb80790236024c5f1800b024a335c2ee84a9048e02e42d38277080e0864675403980060e14065809d011e019c039806d032a046c0498c5b17ae05442ee80db18de0fe463140038006028402c40038ae6032c21f81b5036202941e0843d013a023c001856d0a12040c0ff84850b22146c0e58039024601d46674123830e15cc065843d0bae027420f83950ec61da403a8fe3204a2f8c0c68cd28073032c04e808f0ae610fc04981b503620f04091818700f204f464b8bf71a1e036c01c8d730b3e3632081c56d0ae614240c38123013a04f42bb81b30942040c6cc8c9719c636242a084ef090e2372081c37906ea0dbc03a81028247032c04e8573087e004409141878ae6032c21f811b0139016606585770ada06bc2b98059087d059e24d82c10ccd03561c3904c8197032c06a816682eb319c2788c7a82cf01b403a8c668197059c0ba80cb031d05d60d781b101420564671807118a1032e13380cb1aba194c6a740d5814203520a0c56d06ea15cc1b781630a0e050206ac0d50a7d02760b38d4504ce02720b3c069035e06c40b380a100e6056460e4167847214f20b2c5d320c502e61b780b882c700bc2b681af036215cc12d4145857e1ac20a0c0d5061d04fe14383de827b00c46268031014201b409e4123836a06c4091411b8012046c2ac40038006024a09ec3fd195900de00d803701ad048e04a811b811e024a065c50107f9030e46180f915c502e622c8292813b065c66d403784c2076a019c0a1005d00c6018803707ba06a4133803319ee30240ba8009006b019c6204033806200dc1ee81a904ce193c606817500123114327806719f500c601b826b0352099c2b681b5035e06c42b981b3013a334c0188033006a02e4405880d0186032c0a08d2d04ea205c1f28c251a52012c2844031813a09ac0188401019700dc13580c3043e048a018c03704d60de401680cb045e04fc0d48267013a334c13a8c25027a00c408d413d806e04fc13581a904ce334c2b681b5035e06c42b981b31136050445685070a12030c02581239a5a0f9469440cb84d606a4133809d19a606d40d883c100ce309204ec09d019600b401b826b0352099c2b681b506de06cc0618cdf02460fac66d8ceb18a2061c67984670526114414188b700622142065c09d0352099c268409d805a00dc0d781b3013a030c05c813d027e032c01881ba827f06d40d881b3103a00c4448413d804e0e0c01b83dd04d606a42b68379045e08d42cf858f0502064c2c385db08c9032e04e80c3017206bc0d98027022e00b413581a904ce15b41bc81b50ae6032c09e8829045e08d40db82430b3e163c283802f106e0a944168193019e325c276823e819706d40d781b3027a203205cc0370352099c2b681b5035e06c42b981b3006600d4405880d0282141c40b409d806e06a4133856d036a06bc0d88573036605140658033042600d410a8211101620340a0813f102e203c28384af103215141a3809d1a160f041218162813b1b1401b81a507ca0fa41f3809d0172323c65481ef0d66329a04ec16702ca0272065c379005a09ac0f2822f035206d40d883c10195079608d8037035e06c40d98031112206ee09e889a828b00b401b826b06f206c40d981b7041a08bc050811b006222440a288ac823702840da81b1103a05144224037806e016c0d48267023633dc0368c76823706a4061826702361944673411b8186046a0cbc06d18bd046e328832880b736143278d80806f00dc036805a8173090c10f8d0680b706bc0d9805b058e045c000851f17ae09ac62b811b09460eec3b5900d05520abc0d481b50362065c1e0809303763152059c49b06f9016e135805b006e01b462b405b83ca016c25180b3017108fe6898243193102e663580a103ed016e02d80b9041a06a413381b5036202cc2b08c5483df06a410f8ca3193a061e2ed818680b702cc5eb805b0012065e0d480cb84ce096202dc1b3035e007c08c84a304d6016c62b40b380da00de0f2826b076a06a413381af0366334c6738387006e2f8c00f851f02320b1c25180cb01720eec02d8cdb04161dac6288009032e3fe40248c1d072233cc215817d19dd00de0f281a904ce339c1c381af036600dc251811b06fa0b1c2428c5101661cd481f872b077211142258ce30736107c1c7849719b502ce13581a904ce334c37d81eb202a02ca01bc0370352099c1358cd318a20eec3b9903703ca339c1c380b90df60124059c20d19d633cc66785db0e8900de0d4826704d6334c62883bb0ed6403437481af03660b1c1548117055e00042af8c1d0166) (ReplayFast.packedGroup 6 0x39c1e141c9860600ca01fc03f059207241af417b83fe16442c582ab052e05ea121c20f048609640d5c77303550cb62c88e510c9e394a08ac20f059206c2088c115022242e20aec1ff055a0aac0ae85170a290636394873503190ca6004847e848740dc8128242826f009416c8136862315f4188819082f70aa433182f302f504de2bd817481130224063410185de0bd415440af826e1e7a056c2f10a5502ae0558101015e074a055c0ab0ee602b41de40aba06e02ac0f641d188a20742192c2cf00650c7622481d0862f10d401a43078ca239ea180c0671c510bfe3278f5e85db193c7a242eb8ca619447e042d3a04a11c2166c3ab0b8d0ace27a80348563198433384e10ecd0a9e10681b0818b148422680c483c70db40f142a586161392150c1df02f5030e1a580c2853b0c0c26940e9801a03a214bc327082d061626f818485231684196428d89b600d2145c5dd01c9094e3448032811b0a3c0468292849f094c12782511c1d095e2a785510c6d068612782571d1905562a6834d02aa0682140c34b007509e603b8e0a84eb148c2a3803484d713f401a41cb8a8e13242b7850883230c340c88248835b0adc15d803281df0b0415580b30936041407781ad0396149c3b042539c12094c73b4267801a000a026c595073e01341b24265861a06d211cc5d90471096e18682a684b31da481287631fc6090e0f586db0381090628081d508ae07fc0fb818709ae14b401a423f896a0b2402441238b2e048a11cc45b07ed08de01282d902e9071634191110389025e04b874c846b083c0d8422f89c219643b382a882eb05d415440dd89f6159c06e81d50baa110a112c4fb0ace06540fb85d50a9e11ea0b6c59d02d9087e83687670a7108762c68018819305e406441cb88fa054c077400b8982009c005837c833f12f42498034812f0af40e582a8812b02540cf8096843737ec3278df88433193c6fd42178af619920d5c3e303560712109c557054508462cb849705ca0e94850420989b20df2102d021086615f41d841fd88ba00d20fdc00d01770e0c05d41ef85820aa20f3c5470a110796228847483c70b5411a41df859e14ea0eec1f703b70df485c85490a42113401a41cd8706144a0e5c34903be07741778054826b04d427182b10a5506d615581b5055906f61b2846b03f61e820ddc501086610bc24c848f006a06ec2a982e88377057c0ac8325078d06d617682c3051600ea0d9c2df22220dda0d8d0f70381061e0ac818702b906be0bc86a9030e05620d5c4a30e960e4a020d03f0e560ee4020839081b7140406d81f68063130401841a99dba13047e140db8afa140406d41a587c609e41b0419b87da086c18e819a806307dc0138030833b15240008413074211840cbc37d09ea00e20cac1f701b7036c0ff419185560a6401d418f85de00ca084c3590211062624981fe8007000c83640fd81fa385c77782531ded061e1a681a2830b14a401a4181850609ec7494175841213341568321069600ca0b6c6470f01058e247803482b71614305403780020ec401b81ce819f125c067415180ce0d8a0a6cde5046e378a0a5c4bd0069047e0ce81a081fb03f412b824f1e0903f670e82511c31006600c849901f9031606285490069002e08c811f09c6002a0a2c59f07ae1b8c260828d0a92049427b8034828301dc0348e30820307b437f8100827b0c1c1974137844a00ca092c37d062e07da091c49701f9046e20e865307dd03f607e837c8007000c0a641038006129a07ec003060103ee001840481f3000c1cc40f780060d4a06dc003093d035e00181aa819f000c25240878006021a065c0030919030e00181908183000c28240578006015a05cc00305d5029e001843a80ff000c03f40a580060dc2050c00302d90276001821c8127000c14b408f8006056a02ec00304c9016e00182cc80b3000c1ea405580060a72026c0030295012e00182fe808f000c1f94045800604da01dc003007500e60018054806f000c02640358006011a019c003008900c6001857b217215241be82d3031100be001802f091a078a005c2f10271000e0058002805f167c82840078b2619fa001c00700b6063c2b68573000614242bb8031000e132401781f7027a12b40d781b300da00d446f89af006603dc56f82a5007100d6001806d02e900ce2b685730006142401785770062001c264813d035e06c40d988df135e24f407b8adf054a2afc0678c488007000c0da81b1009600cc01a8cf68067061400181b1036a012c2bb80310ada001c26480a100ce01640fb8c34800f00cc001838100ba166c003858701260512003c00300ba006c1bc81b3036a0acc2d3859f046a0e040d88573011e00dc06b83c10882001c1e480a6811f000c02e801b06f206cc0da82b30b4e167c11a85a3075a0dbc01882dd011e0a4c23f83d1014a0272049c37506de0904187408f858e41b402ec1b3000606d415980310aee15b41bc836f011e131c04982dd045e030c02e80b90279024e049856d006215dc04784c70366000c0da82b30702169c01480c1018a1bdc102828708ca17748398140818715b40188577098e06cc00181b505660de41b782dd045e030c02ec0cb0b1a167c1fa86d70b9a000402e86590551032e2a18bff17ca083c5f44093811e024a061c13d035e06cc0e640b9817203f407d90788173)) (q (ReplayFast.packedGroup 6 0x3ac20abc387061a0c4406f81570a3611f404083fe88033eb43278faa87df0fbc1fec07107950fde3278f7287eb193c73d43f39e82193c79f43ef88120a7c1f6c07504e90f26749864f1d210a7e02b84bd053e0f221f4c64f1f250f9e731864f1cc10f867c4864f1f0d0f7e797864f1e590f663278f7687af01b473a43d580da39f21e9c0711ced03de29280f703fd0f460388e6e879f193c74d43cb9d0a193c74143c982fe00d20edc4c10b3e076a0bfc4f702fd0f1e0d682a88783005409143af80d2390a1d4c1ad0066122415443a5898a057a1d0c27b03d90a36228828305190e662c481cc86ff01d4036837e872301a4703438f80ce01b4704438d84f61bba1c0c3e500810de603980671c490da60378f3686bb194479f418d87ca01040c64343811a091a1a0c06700e601b4705432180460ca20f3c01f0651059e79385a51e0104160b3810520ea079c14b431f8c9e39aa0f3c167020a02cc35681e686333c4c18ac64f1e290bf62cb8018815302a435d42eb8582126c0bd42c5858e09a2146c79108a5084624b82110dfa0b942a3850a85130e042c9851a800f0e0400340a5892e1bf483b80a503cd0a06786827f8c9e3c3a13ac1e504ea01c4734427583ca193c13a4277870e0f6a13ac0711cd502ee00480ba84d30abc153424f822e0f8408e405d83be01740ec4241835a0aaa11cc3090391085e2cc82bf20da0aac1588349052e1abc03e830e8187088c0ef82bf0006040c0ec82ab0026030c38d4097802e025a094c40b050204a2104c4852229003e007812283e713040edc02703b61b8a0f2cf170c9e3c620f1c597092e41dc37e86670a8e149428441a3857e166483682b103c6063c19382aa833f0a0c0f241979df6193c77e41898a8e0a32055c2c9015505b63278e02823f193c7804119823e04620b5c3eb205a0da2099c4dd0265014619380508073165c24b86fd00720b9206bc0c5091e124c0fb80d704fe00e42be83ae82d30e840cb838c82cb14040f98fe90481042626f820881f313d40c440f38bb20acc0e740e5842e02d432f409d8c760272062c48f056503061438202817312dc0cf82b303fd029e00a847e80b3004c23f4055836a0404181830900aa0162052c59707fe149483b409d86d20c6412740938106175405383b08107175421a827501ad015e2d3837d018a07da01bc501010d00be017803700ae029422c85d901ca0baa02bc0a50732168c22c85d901721d5c0b4831504d213fc1d8841f09d21e84060805707a6128c18f8487081d012e23b8653068500de22c85d9005e09a404187a1014a11dc2d182fd0a0e0f4c0b2809d039900be22c8269073211642ec80930b2e00bc2a380f900960ec2017c4590b46176416283d3005e00dc27f80f28127024c05286531c7a019474e402f88b2168c2ec8109005e042c1d8816501e700bc21880c081db03cc0b580ec8127024c22c826909fe0e142d185d90b0e043c2c580c08213029423b84590b461764162802304d20ec4291850708860e3c084409388b217641d884590126148c1344093814a11dc22c80930ad2141c13440938712029423b84590b461764049826905fa008c28383d30a96110c0b68406814b11640528268816310ac05840bf855a0c8415440a5814a17642d18276816302c41c840a5817e11642ec83b10a460f2c2d180a51d5601bc7d1816504ca141a0b2c54b0471030622c85a30bb20f22052c5d90b4611640d183cb014a024c01183b1083e02fc2918385018237546f9828902ca1cd43958587072201bc1ee8df707a6151c1a0428984e60d720b2c717209a379a060c1a30bb2168c22c83cb014a024c1d8841f017e0fb41d487631fc612040b2870b00da3bfc3268631018213fc15181a30796176422c80a501261c2c1d88389051201bc7b7416586d21ae412741098ad2151c20383d2817f11642ec83b1070a02fc2fb8164817f11642d185d90c6202fc1bc810883470f2c0d142b389f60aca0d1c4590bb20ec40d184590b4617641e383a507a6431c76b8269005e012c2a583f6874b0f1c0d1839908b2168c2ec80c11dae00bc1d283f70aa2165c07c41a383460f2c1e083c788623a5422c87a1078d0f2e1e5845904d213ec27a8035096e0df21e5c4590b4617643ab826904ba13ec01a41a3834611642ec83b108b2168c2ec83cb07a609a427d805707910f2e22c84b704ea09a20d1c459034609a21d2c5a3005e012c2a88238834711642d185d9074a13fc0d1802f07930fdc084835d8c9a18c20d1ce9506ba0f040d183a48513148c17d830d02ae03440bc8442834713fc07a830d1d2a0b0c05e82890346055c0688179078f019471c43a58782148c2d185070a9608e401783a4878311642ec83b087730b2407843b380da3b221d2cf0b00da3a52127c2150b6905ae17b816a8343093c70581a11cd90e660008092871f16241c2816486f311642a58268805f11641fa858d005e1574376402f8bb21164017437786a20d241b584cf04890dd621085ee86e30afc29c906d05561a2428e436f861200ca17fc2ff1eb90d061888506832f15f41a0845f06de065c0ff436f84ba137c01a436380ea01c470343618c9e39221afc64f1c650d6671d864f1c790d4e708864f1c250d3671a83478c9e38da062c02901890cbe3278e4682c713ec27a816306f902a605483d881cf) (ReplayFast.packedGroup 6 0x13c7bf807f0b460044005802902ea023c013407f809e002c03f8f7e809f002c05c810f009d02e6005804f00ff00442d3802902ea0b540ef81fd01aa01fc2ef81a300b9009e03681e48023009c00880938172058c0fb404f8c9e3e02013c04f012639ec0498011009e0e0c0ad81570bba009c74d8e6107f217740c88e691d62083c12a84b100ce384417583211cb60d146eb41578126013c00881570a0205940fb84b7097a3a44050817780d238420adc093009e00440ad815701fe3a0a0adc04d1d05055e02780931d2204ae0398e688127013c0d7864f01260044027802f1d723a740958e6b0a0205940ff832b0dc6107c24281811cc60e5455686ee8257013c008802f01260e0c0398e930bba06d401383091cc604ac1fc8eb282570b240f0815a81270044027864f1d0a013407f8e6b00e63a4a027c011009e04ac0498501065601bc79f4093809e024c095c64f0022013c0958501065601bc7a0412b809e01b477e40e78c9e024e0368efa81070f5477e404f80220e0c027859f010617740fc40838022013c04181d700de024a05dc5d50731024e32781148107167c0f9802f0a02059406d804d03fe07dc25b84bd0126061c0c280a1059a039c0ae868905520c2c16e408180de3dd2027c011005e02ec02780810bba06d40c88309010601b42ee81911e4e3c7c141815702ed020e0368f008103013c008808101061404371812a810701bc0278172810303d40eb850102ca036c0ff81f7045e12dc25e8083030e028404080e70cc1075e037817380da3c1a027c0bb0022013c013864f036a0c242ee8191005e048c2ee8191029601b41648f2102b711b40abc24d052614320a5c06d1e05013e03780110176013c3278ed503e600dc08ac06d1e11013e037804e81c711bc29b80e2809f00bc327804e820314040ca404f81ea0a3c7d68fb51eea083c08a8181055e0aa41558349066a0b7408082f313a619ac4e84027802217740c88027009e11fa05dc01101fe02ec036804d00de3c1a05dc0ff0175048e0368eca81ff00a42d38175059e06d40e48044817701b4327804d00de3c22008c01100160512008c00b002202ec01183fb02a903b6327812281770044011864f07f6002c09140118016051400881f30b02002c01181910246193c0aa40118016004402bcf550c9e3d4a008c00b00223a9c07680570022002c05d806f1f3e43740b8819103ba0b1c157815b054e37f205dc00b00ae3dfc008c057001603b4043800b0292002c0a5800b0022167c3278f8102ae3f4a008c00b0c9e3e0414182c903da1cd425981571fa6004403781731f4237fc13481708023128c0328e47017600446ff80ff1d89055e08a82af02e2048a02bc00b00ae05160438ea680af015c25e80290b4e05d435e80ed028a0a7c00585a700ae055c0aac06f1f3d05160a280ec8297193c76f41498c9e3f5a0a2c057097a00a42d381750d7a002c327829f0b4e015c0ab812380de3e8208cc06d1ce103b613a800b01da008c75341138c9e3eea076c00b00da021e3278ea8809f07cc04384fb0002130408c84dd0565013606d81650a02015c02781ff097a10440c281f0807b3d8c3278f6480271acc01e400b81da044c0f080170026000c15f800d00160aaa009c0ed0226078400b800301d6004c088804d06e20d8a00dc01b024503ae83682bf0b320aac1a482dd06e603262978488813f0e0c2d1809f029102b610b86e280171b8c0aa800a8063175c0a24017812e0af43a680170afa00c4154834905ba0dcc08080ad03ae032400b82bd032203aa0a4c14b20da0afc2cc82b10a660aaa064c30f01920522075c25f01d50516130824681db01c42028071046a03b473081f30b020f3413c40ed80e2051411a8113081203d417580771d2203b41f6423580e20b1411a81f30b02193c20a83cd881206441f642c5828a01c4089840900ea09d43278eb3022a0abc0b88414828b01c4202859f070607e4038814500d6384413c81130812056c6eb807504ea05c416290dc828b10240a28071046a044c164840900e20fbc327806b00ea384c13a80bb02e209a46ec42358c9e398a0d7c64f1cf904ae0378ed281db07840b890dd06e20abc16380bb054e08d4701402380da09d2008c4bd00221ce40d7817900460f3409580ec882f01ac70441618936058220ac0771d25104e3278eea881f193c76a43ef80ee0f22193c64f1f29044e1fe802907de169c02b81750226102403a827502ae01c413c83fd0b4e015c014817507de044c204807504ea055c03880770c9e3a4a13cc0771d2107f614e8032822301ac0388278821f0e0c2d3810f005205d402b84b70ece0b3c16a811100660aec32682ab064e0ac4331857d092a07f2047c2cf05aa023c269803285d7126c05984b705d50fee2ed819085d70bac0f782c108590dde15f807c86e30c340b881dd0a06057415c84bf05490cfe186833f0a061354245433f867e077618690dd06ee140a0a5c59f02060dc424a8491029607721fbc3f71ee9088e009800283fb07f431641a38446068a082c2eb020908462cb821081af005406b40e58af6039207bc56701ed072614281c8810b0004042404b80960fea205c599032d0d8e0358362865717740ca40e78656039a203c64f1f1510161fa8e7c85db0bb47a343cf879e3a720c8d0dd03220d4413e43118c9e))) (q (q (ReplayFast.packedGroup 6 0x592053c0ff076a194432980a700ca3aea07fc0ff03e7073404241f18c9e3aba0e6c65102cb194c75d409985b202640b240ff810603fc0e681e983ae076e0388fcc83af193c0388fce839b03fc32881bd8ca601c47ec41af80de0e5a04cc09903920ab207fc06f01fe0e5a0d5c2cf039106763b481aa82a7175408040a9896a02a206dcea503263a3a030c0db00c103162cb8060814f3f040208e54810b3abc3278eac80c30e142d2908e80831774219828b014e01040e780c5033901062ee838508660a2c03080a7035e073c042854902a6010414380bc835f17741c284330516018405381cf010a152421441a980ee111a0d3c5910379067e723864f1c89065e0328366830f16840c2c38703f106060098f4882eb0fa47ca4169852a0b8c26540078b4a001a0b1c64f1f3104de03480fb8ca23952073c6531fb1034632980691c8d020e19886510ca63f2a023c0691c9501160348e48807f165c24e82e48027183c0098119001600fa014c0570052169c02285dd0a220bec02380fb0426096c09e832480af0c3435b402180420ca2020c467051500f601e801380ae10241f681190082015c00980fd010643740c885d707a20c341da840908c6112407180e7067e140c1a882a5097603441e9842116b21a7c57e40e78322175c1e88449070e01c40c090c302c5004e02b84090082046407e83ed08920e1c0c890dd0bae0b1c16c8083002601c40c0814702c5004e7378f4500263caa041c0711cf9015e02b811901fa0cac28080e7023203f41958501010503c61b68168816305a40194041823201041e08180808304640208e7100ca02c2020c119076a00540788040803304dc00c82d9055a437422a82cb09f2143c25c800f0271058e73b81631b9d05ae01c816b02e90606038841682eb0ed42cb849720ee1bf407c819309f6132426d80e482d741dc37e80f909f612e401a416985a20f1a046c5dd04c602341b24165813216842ee82db00b5058e210833882b713cc25441598bba0dac1498322821b07bc059810d01dd04be0848491025e12e40abc68709cd05560ff83a303ed05461ca83bd083e11140ea40dd8a0207fc0fb84d70992153c06e414f83ee07fc2518208829b0c2c85340cb819613242a98158828310347ab413b824222ca08cc1190c9e19447ad41199ece194c7ac4039886203e401c40d78b22124415b868b0cc900b6016805701ae042e32886531ecd00e601c810a81af035c202806d032d043e0368eee81fb0fcc07e806f1cf903f61f9864f00de39ea06bc5d902020e9a016c02d0832035c01686530105035e01680d704ca0d7206bc06f060d00b602b802d07be035c01f850103ee128c0ff8485032a0cac07880fd1cea01bc79c40fd821e03f40378f3c81fb01bc07e410f863639ba07ece6d1e62053c1f1819e81e3140483b40d79e9e39cc1328368805b00b408c81e481630f04713402d805a00fa04ec64f1e990056219801501ae05a4102403f9e9a193c7a5402d805a081c779402d87be00b401f81a700830e3c0a88e16807f00f417f80411dfa00b401f832900ce38aa020c0410bc200b401f83290162385c0348eef0b220272058c32906f20274033832c813b16a40c94041805a0104194809d1de2102c77b8e1707c618ec05885a9032603f204ec64f06010106119840301c601041f5814c808301046f58f61042a1acc4fe40418c9e18ec6f78f45042a02744fe861703e900fe1198040805b033c01683d71de900b601680f11bda3d0c73c8ef9003e0f8c766803f1ec503c601680f1003e039c73e8f67047e3b3a073c0e707e900b601682330806038c17f83eb042a27f401e810f08a20a0c0b5410f9cfa1acc73d404188060104078cdf10c9e37ba020c21507d6065c03980e313fa0bb410a83eb021e03c430b814f03d2010439a410f842a05ac30981f481e3085431d83ad13ed03b67c1864f1f0903ae1b08e4a8177077c16a81fc813f16040c840938a5e0ac2043c64f1f41013e3278fb0802f05047b6401180d601dc716400d80ee01a4722400b8022002c006808701250036006804f0016004407585d50176085c0ca400d802e002c008802901fe003402c804d013d02b6784864f1e0d005e008813b002e024e0ed80ac802f002c00880170bba0cac0aa813b042d005e03683e7002203b400b806d0016024c078810f00e639fc7488e871d1637441dc8e5682ab163c0e6413180ce3852087c0bb01d503c6133801081db002c008802901fe01641a040b9881e3b4a04fc31f1cd1021e28086e2809f002c174800b02ca140425b84bd030e14c401a404d80ca01bc70c400d809a002e005800d1d4e002c043800d8022006c008800d0b3e030c02781f3013d013e006859f001602e40278011001a030c2cf838301ea13ac075404f801a167c005804f017307cc03fcedf0c9e3b72027c011001a030c147800b009e07ec2c7809701c601bc07a8fa11f3a37d47cf8ebf05060b24359812114ee04c445c404f8016004400680c3004f3e043278f7e801b013c00683b50016009c0d480111dba07dc0f985810322085a013c0f5004e0044027837700220784075404f801a002c0aa400d8022002c03f800d0c9e3b7c37182bf02e2085a006c00b0022013c01381e1002e0b243278fd31d8a03c4001800d1bfd01fe00580ec809f002c08940278016) (ReplayFast.packedGroup 6 0x9cc0ec8031013b094c02940998bb61cf204bc0970446005a04bc073044601bc1c840918bb21cf203fc4d5061613f40af40298bb200a203dc37f06c6079203cc599012d019603b83ae80c30aa428e82aa809b08840d14017809a01fa008c011002d015e0058534809f01bc0d4404d80da0132003c1b7000d008e20280230231012e0b7802c805300e41c38597092e41dc2c380f901ca062437e402588b612a2011c00b00463d2c005809c8047004c01e806f001601c4016859d07e6176c0c240218bb20612009c007080a009401080070046004a012c025000e002c0378f3300ae0602012c007007a0094037802900e2013c025810e809f013c79a4029807a01ec1f94025800e00f4010802380de3cdc03d835a8043001c0854013800e004c0a0400780c200a40118007004a008405340618046009403080651d21018632780651d25008600580610202140401b80e30baa07dc0ff82370946121426b80cb01ba14d40bc80790042075409a841f0122026405483950ec63fbc01f83bb07ca376432781f481533a6c74e8e5f1d323a5c72c8dd30d66094409d40998bba0f22012c02504ea008c03a8144804b0094011802f805e193c095402f80e639aa012c023079200660da8511060600cc16783c6800f00a400c85a5046e001c0128061005d009601480190b4a08dc01280c5003300640118099014f01dc0a240998052008c00c801580160054227864f02ed015e03d804b009d006602b80230792008c014801907cd015e01480570132029c1e08110814f00a401c80f501be009204cc02900ae00e4011814480af03d40148057081200bc02b840901ea0094014405780ae008c014809900c201ec74440998052008c02b8099009e3a2204cc0c500af03d40148057081200bc05380578046015c0a2407f8682399a02bc029001e008c01480e30016005402b80f500fe0edc10e858d0bba395c0998e911d2606841368dd1024222cc2d086b301b501fe0b58e91034237440548e8a80af002c01fce9f0c9e3a82017c00b02fe0f0483b86fd09fa13240848441007d0096005802e804701bc0388025004601ec0148061010d013e2d2823700160a1c2ed804f03960df4092875f0a96049a027c00b03ee095c0aa402380460094025806d015900960378029004a013c04c807f00ae026e0388087810e3e7a03fc04f0052009404c807100fd026608080370bba08dc05c402fa0ee072c37e402580de008c0148469009e026c25182cb005e0094768402f809e00bc01484690136128c165837d090a1144060833d07c60f9405c81b50132193c77280ff1bb5026677380ff01310306027802f005211a404d84a3059602e4060864f02d63b62060c00b1d963b6c00a8130813700bc027809b004a02be7d9864f1f69009601284131dd1026e138876b201a026c05c82d902d20ab405f906681370094091864f0765013e037804f013602bc0328164815f008c04dc04f01ea00bc014800b0136040428085dd03ee07fc29a8fb3094612140ea8451083e06ec0c58f928137013c0178029015e128c1be8485013605cc0da806d1e4e114419e83e307ca3c7c07f8dde815f00a4017804f013605cc005832b0bba13ec03681871e3e071420f84670735026e0278173005200bc036816b1e19013e0388029015e013c07180870182019686e82d5061a0902027c02f0052039c03281010bba175402740658c9e0454005806d1e4a026c0328e2281cf0e2425a80f50016039c080850101ba177429a802103aa107c0d9821881cf193c07340ff852206ac11440e7822a12d42ee806d030e3c840cd81a51bc2008471140df813e0a22057c029015e044c032864f0782391a060c0290016118c017846904ea060c0a484b508a226ac33b81d2815f00bc07a8029018201b4057827e8183002c08085010bba07fc29a81d503760c9a057c64f02d63c22025c5a500aa012c06040a788120fb2017c071005d016e02d8fc2805f00a400580a7005e00a2053cfc30052029c037800b1f31029e036832b0a02002c789402f801600bc02dc64f1f8900be017806f0016029a017c5dd032201b40058314805300bc042805b005e00a40eb405b805e00a40ed402f805e0732020c6531d5100be038865101ce00a607f808500de010407f8029005e0e5c2ec85a50a220a1c09f829b015e093402582030416016c0df82270e5240941c083551c01012e14d8511064900be0178f9700f60e2a014c02901fe3ab407f81f1005301bc014804b072e00962ee8265004900a607f802900de037c0fe82651f49037e03781f907e203d40e8876b201a193c7d385110bba037c13e82fb09fe0a8c126813d0392070a014c0ff03f601bc7e38fa5005207f60368f1a83f701bc0fd41c9839200ca0fdc1fb0bba0e5a0fdc1f903f606447cb41fb80520e5a0fcc06d077d07d66eb80211c2103fe07f81af80de073207fc1f50399009601282d9036a0a5407f81af05ea08020fac06d072e07a62ee81910235072616782af04b5037e2ee827d01be084c25441af80ae144407f805a8133377404c8e04814f193c7cd407b850e176c13e40418082029c03d4041814e02140d780a70082065e0f4808481ff0b6401281c88083029c07f8265010a0ed402081968393072417b824e82cb01c47cf40a7814e19440d78164814f029c0dec651037a)) (q (ReplayFast.packedGroup 6 0x1d402f8de0815700042ee81910122029c014801b007a3c3403a805f1bbd029e04880010052006c01e806706b201d4053864f00be3732053c001003600f4014809100ce0d6403a805f1b950296036803e812317740c8805380a6046a022c303036900a601485dd001e0242014c00f008a00a200cc071007d000e069834f084e07da000c0a50006000400c80a503be0a7401982850612050c0e38244814b004c00cc01900f50216017800f07b1017e2ee80a6808f17740ca80470565006600c805f065606d41598297061212441be84db035a198a023c56f092202140c9804706fa0be40724025804a028407940818016065411680b28033020400c80ec808b177413285970089017e040801901da00640178153023e00642c8805f005e019c1af40858922199426d837c81030064042407b87fa009a017c02f079500ee00d8026805f00ec017814b0a020cac0404045a04210cc12e8044805f00bc7c240758bba0632032c00f1ed1017e1b2846b0f421894046405380ce00a201ccf7b0c9e3de2007c49703fe0bf41e08053057612fc1be8597001e15bc08484db0cbe038401c82a50359003e02982b7092e07fc1be8547001e033c17e800b099204e417081ac80a7125c0ff837d0b2e199c33280f70311010e00a8f9a807701c40134005800a051a00fc06f07950016133807b00ca007c002803b002a0e1c2c282dd06920d4412583968077001403280a5055a02fc1b74005856e0dcc1b68065070a02ac13a8387000a0e0c2c2800905520aac16382f105de0bcc02f802307ba010c187803b048e09cc029807508e611e42ad40758fe61fbc0dc87f080a70e1c1c28196807715fc1318052803f02ac00f858500ea0ab415582d7017600ec12440bb814a019203ac06504720292032c385015609d4032838700f60e1403a8f7c80cb0e14055827500ea0e1403d806481570e1403d8585032202ec05583ca817716140c880a5870e00541cb407b8afe160c074801280bb00fc0f9404da0da013416a805c807f02f40a280bd007e01ec327806b1c2101ee754806b1c2500fe05e80c1001e099c011807b0176002c1c380a50b16031404c8147018e0aac28182af2152091412681c30e4a1ca43938fef0efe120c01f83cf028a032c75d8eb9063a398a065c64f1d6a3adc1ba84490d2e08c2063c303061214bc1d440bd80f602ec1c380a50b16031404c81b5065605641848297075101ee1c380a50b16031404c80bb0182175c03d808d014d01ee0628277013e02ec1c380a50b16026403d8365017a0e7a060c0bb01820f2a01cc0390421030600580c50036008c01f80c1041a01041e786fd02d6128c06382af03620704163872521ba3fbc3818210818f05c40f140c19bb2193c6eb40a58016030406280a5007d030606083cb0177004c06280bb20d90306005803f079e006c0608022814b05ac1e085970dfa125c17e83ff014a0ccc86e830d0625031602880c50795014600980c3011e166483682bf05420b541558b750cca0c3c3578050818b00541e440c184860c44759408f811e41b205ec34b052502e62d28236816f0dbc05e40ab80de106c7b6401f86da007c168812d023a0e7408b40a9870e05f2053c195018e0acc031c0550212137403140a3896a02aa04ec10100da3c52049c20f041a3812048c19100ce046a045c0731e010216329802e80cb19447bf4059839e108c1d8404585ce073a017c6511f1d00560d780150016011200ac09d002a019402c808b005e01bc0f9404580de0212017c04500de00ba022c041070a04040a9807d0bb21cd43a0806f0122193c6ec8eb9071a0112048ceb71d6a09ec1d08251058e1ec411d408b80d201bc1a9407d8e5640fc28081f703fe128c242815080cb006c02c8409070a0784032803c80b301dc0378144809f0b040b08104808308341f28259072612141be84a301160b7c163876b06760aa200ac015009d00c61c28058802b01040378014805300c4075401583e600a400a40418082013a03cc0711f75013e03783ce8083013c03b806f00823a8a027c3c1009d01962ec804a801b01dc197800c80b3162c0484037806e0352023c3850121009627d8024808b051c731401b857e006c022804704c2175c0ec83c5055608ac1b74047808a006c15f859920da0aac18483030066122434480510a71011600d82bf00fa0aac18182bf055641b42cc82b100a203842b7821e8037006c1cb8223008a04dc329804580ca040c02c801b008e193c00d804480cb01e4111807701a2006c032407980360e5a018c65301f5006e00d8031057e05c2018c09300360afc155830b006202c415f801b05560c2c03c8031044605fc0cc906d0016078416e82f301ae14e4065826b03ed024e00d80310a5e024c051409d80de00fa049c01b0062088c03c83c3013a41b415f82a50125027600d80310a5e41b42cc82bf0561025e035834c8127063c13780b680630ae4182401b803600c400580a71e2a002c3278f128063099c04980a7012e163c018809d03c900c61c380970b1e02640548223014e00c439a903f01720cdc224806b1c3d02e60358dc881530a04053c0a70127025c8368599057e01f414e8092814f163c04b80a7013b06d402a829d06120afc0ec82610139029e03a80670446067a018c58f20da0afc16382ab053a07ac0f683090416) (q (ReplayFast.packedGroup 6 0xc0ba82430801002601680528007013c00140078006004400380030b3a0082003c025010a001401283cb000e00241f1814f00e2009c280802f0c9e022c02c4009804a0f82003c00b004a00e2002c0250046006c0018019004e1764002860f01aa00dc017864f00e6059a002c01b0002009400282231c590016012800b00023dac00b8f7100520112001c007001a0ab41548009000a004c00180348027012c002c01f000700040158015015e00ac01d80010036004c007800d03de00f400a8477007e0a3c018800300a23e547608029003a38da001c01308a20a0c00b80150002003405f852f055a000c204864f1f263ebc0148e3503ce01b402f8057000900ee00d80150002003c0098041007900c600a8001043500ae00682a9055e004c00b802f0096193c00782bf1eee00f47c5825100e6070c780807d0e5100360078001001a0054009802b058e05d40578015000200fc80a80490506114439a873100fa041c30d806d0cea3c1a006c00d000200b41fb402b801a01ec00fc001002a00ea009c02b001b004c06180068013004c15a8128800f0034026801f0012001c034800b1c81007e00480070016193c1bd400d8012001c005801500710026000800b0012001e0128001000e03f400f800d0036003c1118042800f007c018806f000d00c600a801f808e003600680010802005400f8013044600340188e4d0c9e393a006c03100b60184006803100b601841f1814f0a02018c0398e2280c7193c0398e2080c3000471a8001068d016e111802d007a004c02cc243009501361118012800f001c1e540318062004c0148067002e013479280170c9e3c8a026c08f006300c401480171f1a00a402640318052005c000801b002a00f41218fa8805301ac034806700020164030805b085612141ca87631fde01a40148001006202bc0fb84a304e200fa030c06b00d20004200806900ce00040d284a300b207da02fc0011e0e14047cf405b80d2019c0ff806b0002016605680010a02021a028c01700023ec2026c407002f009400b8015006a054c00b8015005e01cc08f402d80de00fa012c00100a1005e00b800107ee01340094017802e16ac00d81e1004a0004005800f00b200b4121817480b3003c00b80250036000407e824300e23a1a00bc0010802000402c805b010e054c00b405b8002025a020c04102e9016601f80a90002026c00585d508720162014c001010d00960128029009a004c01440538002002c004404f80620042022c00100c9010e0348e2e80230004008803b8032021a008c0110172005401ac077004d0046008807700750046008800107e6011402180470002002c0048035009700041fb40358002090c200858b015200d418282a90192018201ac0a90b1605fc05a804b0cbe124401a404b80161a1c32c837d03fe13f42644035806a01fc0d64047801e00040ba40458026004600d80430002023c111801080770004043803b002a009a01dc0130086023c01d402b804a00a60058038804b000400580150013058c7cd4001807e01c4000400595361a4454e4001800a177400781b5008a0c240148009006200940588000804b06d418481a7004a011c24881ad02f50006000801b03c2002c02f8074805303bc08684dd010100160158001003607840058387000a00f42ed804a800b003c000802b003607840028fbb008237fc014819f009e019c0ee8274809f003c000802b1f7601046ff802904863f4c027806704e9013e097805a800b003c01580010c9e3ee412180411fa237f40278005025e014c13a805b861a05fc135815c80a7193c0028052809f193c0278299061a010a027c0010056003c7dc82431fa20e1c2c580991faa078403082af009e010a029c0671c89013e00081e1013e0c34281814d0976093401f81c3051a1c92015c00b00b617740c8800b014a0c62014c0050052013c72e802b1d79010e05282748053000400d802308ee00740148e9c8057000400580291d86028c76340298002006c011847700f200760298029003a3f3c19081e7005500760148053001600747e280430bba027200ec06300a600740028ede803b079c06680151daa1774004801d00623b9a031c02900a6028c7ec8029002a028c7db85dd032201b4794405380e200a2015cee31f92028c7ef4029807e3aba00ec00105a60672004c063003a00040f0800900520234029401d836a00241c283db0b22020c00081e102b202342ee801b001e08942d48089003a11fc01580f1016e08f4304831709ba042425c849102ad022600081e10012023402f40838bba00040f080590bfe14341618309052501d600e802b08fd018e014800b00ab07cc019c06d023500a600081e102b2002404685dd061a09f41ab83a480130024014800b03d100a6004800b00da07ca004c00900aa020a004c265005200041da85dd03c205640da83090012024402c85670ad2036425083c7035a14640194009876a01d4044800103c205642978093065613ec004806301420252049c00103c205640da8309003600f42ee8343000209341e383a9058e162c2368437012608340b640558002078402a832b036a0acc11c81090756029c2d4819309220adc0bd40a78d1a1742044c5dd000207841a18089084a0e6a048c46702b501d60488001005217740c8801b007a029c055864f1e1e) (ReplayFast.packedGroup 1 0x1740378003000a00040de8196800b00142ee8191000200cc0e64005800200142ee819100a90016000819680070e5c000c02d0012001c0028001001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32840 : (runProg 6 (evenMask 217) (s32840,get4 s32840 0) p32840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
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
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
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
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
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
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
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
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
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
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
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
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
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
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h57 h71 h73 h88 h89 h104 h122 h123 h125
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s32840 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z983 u81 81),Z5387,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1866 u104 104),Z6008,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2779,Z6863,Z2779,Z2779⟩⟩,⟨⟨Z267,Z4880,Z267,Z267⟩,⟨Z1165,Z5543,Z1165,Z1165⟩,⟨(R (R Z2134 u73 73) u121 121),Z6174,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R Z3075 u58 58),(R Z7100 u71 71),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5067,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1487 u25 25),Z5721,(R Z1487 u25 25),(R Z1487 u25 25)⟩,⟨Z2339,Z6352,Z2339,Z2339⟩,⟨Z3428,(R Z7421 u123 123),Z3428,Z3428⟩⟩,⟨⟨Z723,Z5255,Z723,Z723⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5827,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2511 113),(R Z6594 u123 123),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3672,(R Z7611 u125 125),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4758,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1018,Z5416,Z1018,Z1018⟩,⟨Z1930,Z6046,Z1930,Z1930⟩,⟨Z2821,(R Z6944 u123 123),Z2821,Z2821⟩⟩,⟨⟨(R u5 Z303 5),Z4929,(R u5 Z303 5),(R u5 Z303 5)⟩,⟨(R u32 Z1219 32),Z5574,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2184,Z6216,Z2184,Z2184⟩,⟨Z3121,(R (R Z7144 u71 71) u125 125),Z3121,Z3121⟩⟩,⟨⟨Z567,Z5128,Z567,Z567⟩,⟨(R u96 Z1546 96),Z5747,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2375 112),(R Z6398 u125 125),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3464,(R Z7478 u125 125),Z3464,Z3464⟩⟩,⟨⟨(R Z774 u71 71),Z5285,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1754,Z5854,Z1754,Z1754⟩,⟨(R u113 Z2605 113),Z6640,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3764,(R Z7666 u125 125),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z175,Z4789,Z175,Z175⟩,⟨Z1077,Z5473,Z1077,Z1077⟩,⟨(R Z1974 u104 104),(R Z6094 u123 123),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2864,(R Z7008 u125 125),Z2864,Z2864⟩⟩,⟨⟨Z377,Z4998,Z377,Z377⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5648,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨Z2230,Z6270,Z2230,Z2230⟩,⟨(R Z3262 u123 123),(R Z7237 u125 125),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z622,Z5184,Z622,Z622⟩,⟨(R u32 Z1579 32),Z5778,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2409 48),(R Z6444 u123 123),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3524,(R Z7511 u125 125),Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5309,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1797,Z5871,Z1797,Z1797⟩,⟨Z2672,(R Z6696 u123 123),Z2672,Z2672⟩,⟨Z3854,(R (R Z7768 u123 123) u125 125),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z192,Z4843,Z192,Z192⟩,⟨Z1128,Z5503,Z1128,Z1128⟩,⟨(R (R Z2025 u71 71) u104 104),(R Z6132 u71 71),(R (R Z2025 u71 71) u104 104),(R (R Z2025 u71 71) u104 104)⟩,⟨(R u122 (R Z2994 u121 121) 122),(R (R Z7066 u71 71) u123 123),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z501,Z5043,Z501,Z501⟩,⟨(R u32 Z1420 32),Z5694,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2280 112),Z6316,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3335,(R Z7381 u123 123),Z3335,Z3335⟩⟩,⟨⟨Z671,Z5224,Z671,Z671⟩,⟨(R u32 Z1632 32),Z5805,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2462 48),Z6534,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3632,(R Z7559 u123 123),Z3632,Z3632⟩⟩,⟨⟨Z936,Z5362,Z936,Z936⟩,⟨Z1820,Z5968,Z1820,Z1820⟩,⟨Z2734,(R Z6792 u125 125),Z2734,Z2734⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4732,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z988 u81 81),Z5393,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1871,(R Z6022 u123 123),Z1871,Z1871⟩,⟨Z2783,(R Z6887 u71 71),Z2783,Z2783⟩⟩,⟨⟨Z289,Z4900,Z289,Z289⟩,⟨Z1189,Z5550,Z1189,Z1189⟩,⟨Z2154,Z6182,Z2154,Z2154⟩,⟨(R u122 Z3093 122),(R Z7110 u71 71),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z546,Z5071,Z546,Z546⟩,⟨(R u89 Z1503 89),Z5728,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R Z2345 u125 125),Z6364,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3436,(R Z7433 u125 125),Z3436,Z3436⟩⟩,⟨⟨Z738,Z5263,Z738,Z738⟩,⟨Z1712,Z5831,Z1712,Z1712⟩,⟨(R u113 Z2549 113),Z6602,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3697,(R Z7622 u125 125),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4768,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1025,Z5428,Z1025,Z1025⟩,⟨Z1941,Z6056,Z1941,Z1941⟩,⟨Z2832,(R Z6957 u123 123),Z2832,Z2832⟩⟩,⟨⟨Z310,Z4942,Z310,Z310⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5581,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2202,(R Z6230 u125 125),Z2202,Z2202⟩,⟨Z3182,(R (R Z7151 u71 71) u125 125),Z3182,Z3182⟩⟩,⟨⟨Z591,Z5144,Z591,Z591⟩,⟨(R u96 Z1556 96),Z5752,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2385 112),Z6410,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3495,(R (R Z7488 u123 123) u125 125),Z3495,Z3495⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5289,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1758,Z5858,Z1758,Z1758⟩,⟨(R Z2626 u123 123),(R Z6652 u125 125),(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3800,Z7673,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z179,Z4803,Z179,Z179⟩,⟨(R (R Z1093 u69 69) u81 81),Z5479,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1989,(R Z6102 u71 71),Z1989,Z1989⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7020 u123 123),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z404 u71 71) u88 88) u104 104),Z5007,(R (R (R Z404 u71 71) u88 88) u104 104),(R (R (R Z404 u71 71) u88 88) u104 104)⟩,⟨Z1380,Z5662,Z1380,Z1380⟩,⟨(R Z2240 u123 123),(R Z6288 u123 123),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7305 u123 123),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u5 Z632 5),Z5191,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u96 Z1599 96),Z5784,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2429 112),Z6460,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3566,Z7535,Z3566,Z3566⟩⟩,⟨⟨Z922,Z5330,Z922,Z922⟩,⟨Z1801,Z5922,Z1801,Z1801⟩,⟨Z2676,Z6716,Z2676,Z2676⟩,⟨Z3861,(R Z7781 u125 125),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z4854,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨(R Z1142 u88 88),Z5507,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u48 Z2038 48),(R Z6140 u71 71),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u122 Z2998 122),(R (R Z7080 u71 71) u123 123),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z505,Z5054,Z505,Z505⟩,⟨(R u32 Z1431 32),Z5701,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2295,Z6324,Z2295,Z2295⟩,⟨Z3351,(R Z7393 u123 123),Z3351,Z3351⟩⟩,⟨⟨Z679,Z5230,Z679,Z679⟩,⟨(R u32 Z1642 32),Z5809,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2473 112),Z6548,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3641,Z7568,Z3641,Z3641⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5370,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1827,Z5978,Z1827,Z1827⟩,⟨Z2754,Z6800,Z2754,Z2754⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4741,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z995,Z5405,Z995,Z995⟩,⟨Z1900,(R Z6030 u71 71),Z1900,Z1900⟩,⟨Z2795,(R (R Z6899 u71 71) u123 123),Z2795,Z2795⟩⟩,⟨⟨Z293,Z4905,Z293,Z293⟩,⟨(R (R Z1198 u71 71) u88 88),Z5558,(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨(R u122 Z2165 122),Z6196,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u57 Z3106 57),(R (R Z7116 u71 71) u123 123),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z556,Z5083,Z556,Z556⟩,⟨(R u32 Z1521 32),Z5738,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2350 48),Z6372,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3452,Z7454,Z3452,Z3452⟩⟩,⟨⟨Z742,Z5267,Z742,Z742⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5835,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u122 (R u113 Z2553 113) 122),Z6612,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,⟨Z3733,Z7645,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z159,Z4773,Z159,Z159⟩,⟨(R Z1037 u88 88),Z5453,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1956,Z6070,Z1956,Z1956⟩,⟨Z2836,Z6963,Z2836,Z2836⟩⟩,⟨⟨Z320,Z4957,Z320,Z320⟩,⟨(R (R Z1330 u25 25) u58 58),Z5585,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨Z2207,Z6238,Z2207,Z2207⟩,⟨(R Z3208 u125 125),(R (R Z7161 u71 71) u123 123),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z612,Z5152,Z612,Z612⟩,⟨(R u96 Z1560 96),Z5760,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2389 112),Z6420,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3501,Z7502,Z3501,Z3501⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5299,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1762,Z5863,Z1762,Z1762⟩,⟨Z2647,(R Z6666 u123 123),Z2647,Z2647⟩,⟨Z3823,(R Z7681 u125 125),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z183,Z4818,Z183,Z183⟩,⟨Z1102,Z5484,Z1102,Z1102⟩,⟨Z1996,(R Z6110 u71 71),Z1996,Z1996⟩,⟨(R u57 (R u49 Z2907 49) 57),(R Z7029 u123 123),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z472,Z5016,Z472,Z472⟩,⟨(R u89 Z1389 89),Z5671,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u48 Z2259 48),Z6296,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7339,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z647,Z5198,Z647,Z647⟩,⟨(R u96 Z1603 96),Z5788,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2433 112),Z6468,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3613,Z7541,Z3613,Z3613⟩⟩,⟨⟨Z926,Z5337,Z926,Z926⟩,⟨Z1811,(R Z5951 u125 125),Z1811,Z1811⟩,⟨Z2680,(R Z6736 u71 71),Z2680,Z2680⟩,⟨Z3866,(R Z7806 u123 123),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z4863,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R Z1147 u88 88),Z5524,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u48 Z2047 48),(R Z6148 u71 71),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3006,(R Z7087 u71 71),Z3006,Z3006⟩⟩,⟨⟨(R Z509 u73 73),Z5058,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u96 Z1445 96),Z5706,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2315,Z6332,Z2315,Z2315⟩,⟨Z3392,Z7401,Z3392,Z3392⟩⟩,⟨⟨Z693,Z5234,Z693,Z693⟩,⟨(R u96 Z1647 96),Z5813,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2479 112),(R Z6568 u125 125),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3649,Z7573,Z3649,Z3649⟩⟩,⟨⟨Z968,Z5375,Z968,Z968⟩,⟨Z1844,Z5992,Z1844,Z1844⟩,⟨Z2764,(R Z6805 u125 125),Z2764,Z2764⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4750,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1003,Z5411,Z1003,Z1003⟩,⟨(R Z1920 u69 69),Z6038,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6934,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z297 u69 69),Z4920,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1210 32),Z5563,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2171,Z6206,Z2171,Z2171⟩,⟨(R u57 Z3112 57),(R Z7133 u71 71),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z560 u73 73),Z5105,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u32 Z1532 32),Z5743,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2361 48),Z6380,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3458,(R Z7467 u125 125),Z3458,Z3458⟩⟩,⟨⟨Z749,Z5274,Z749,Z749⟩,⟨Z1750,Z5849,Z1750,Z1750⟩,⟨(R u122 (R u113 Z2557 113) 122),(R Z6626 u125 125),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3760,(R Z7658 u123 123),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4780,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1042,Z5463,Z1042,Z1042⟩,⟨Z1960,Z6078,Z1960,Z1960⟩,⟨Z2840,Z6994,Z2840,Z2840⟩⟩,⟨⟨Z359,Z4978,Z359,Z359⟩,⟨(R u89 Z1338 89),Z5610,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2219,Z6248,Z2219,Z2219⟩,⟨Z3235,(R (R Z7169 u71 71) u125 125),Z3235,Z3235⟩⟩,⟨⟨Z617,Z5164,Z617,Z617⟩,⟨(R u32 Z1575 32),Z5767,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2404 48),Z6428,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3510,Z7506,Z3510,Z3510⟩⟩,⟨⟨Z894,Z5305,Z894,Z894⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5867,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2664,(R Z6684 u123 123),Z2664,Z2664⟩,⟨Z3828,(R Z7746 u123 123),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z187,Z4825,Z187,Z187⟩,⟨Z1116,Z5496,Z1116,Z1116⟩,⟨Z2015,(R Z6120 u71 71),Z2015,Z2015⟩,⟨(R u122 Z2988 122),(R Z7043 u71 71),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z497,Z5028,Z497,Z497⟩,⟨(R u89 Z1400 89),Z5684,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u112 Z2273 112),Z6304,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3326,(R Z7360 u123 123),Z3326,Z3326⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5211,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1607 96),Z5795,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2456 48),(R Z6486 u123 123),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3617,(R Z7550 u123 123),Z3617,Z3617⟩⟩,⟨⟨(R Z931 u81 81),Z5355,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1815,(R Z5960 u71 71),Z1815,Z1815⟩,⟨(R u113 Z2719 113),(R (R Z6747 u71 71) u125 125),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3875,(R (R Z7817 u123 123) u125 125),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z247,Z4872,Z247,Z247⟩,⟨Z1160,Z5534,Z1160,Z1160⟩,⟨(R u57 Z2095 57),(R (R Z6164 u71 71) u123 123),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3015 57),(R Z7091 u71 71),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z519,Z5063,Z519,Z519⟩,⟨(R u96 Z1452 96),Z5713,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2330,(R Z6344 u123 123),Z2330,Z2330⟩,⟨Z3397,Z7407,Z3397,Z3397⟩⟩,⟨⟨Z702,Z5242,Z702,Z702⟩,⟨(R u96 Z1653 96),Z5823,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 (R Z2487 u104 104) 112),Z6578,(R u112 (R Z2487 u104 104) 112),(R u112 (R Z2487 u104 104) 112)⟩,⟨Z3656,(R Z7603 u123 123),Z3656,Z3656⟩⟩,⟨⟨Z972,Z5379,Z972,Z972⟩,⟨Z1852,Z6000,Z1852,Z1852⟩,⟨Z2773,(R Z6827 u123 123),Z2773,Z2773⟩,Z4572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z984 u81 81),Z5388,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1867 u104 104),Z6012,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2780,(R Z6872 u123 123),Z2780,Z2780⟩⟩,⟨⟨Z284,Z4881,Z284,Z284⟩,⟨Z1167,Z5545,Z1167,Z1167⟩,⟨(R (R Z2135 u73 73) u121 121),Z6176,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3077,(R (R Z7105 u71 71) u123 123),Z3077,Z3077⟩⟩,⟨⟨Z543,Z5068,Z543,Z543⟩,⟨(R u89 Z1497 89),Z5724,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R Z2342 u125 125),Z6354,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3430,(R Z7422 u125 125),Z3430,Z3430⟩⟩,⟨⟨Z735,Z5257,Z735,Z735⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5828,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),(R Z6596 u123 123),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3675,(R Z7616 u123 123),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4760,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1019,Z5417,Z1019,Z1019⟩,⟨Z1931,Z6048,Z1931,Z1931⟩,⟨Z2822,(R Z6945 u125 125),Z2822,Z2822⟩⟩,⟨⟨(R u5 Z304 5),Z4932,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨(R u32 Z1221 32),Z5576,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2189,Z6218,Z2189,Z2189⟩,⟨(R Z3179 u58 58),(R Z7145 u71 71),(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨Z573,Z5137,Z573,Z573⟩,⟨(R u96 Z1547 96),Z5748,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2376 112),(R Z6400 u125 125),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3488,(R Z7481 u123 123),Z3488,Z3488⟩⟩,⟨⟨(R Z775 u71 71),Z5286,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1755,Z5855,Z1755,Z1755⟩,⟨(R u113 Z2613 113),(R Z6646 u123 123),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3793,Z7667,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z176,Z4793,Z176,Z176⟩,⟨Z1083,Z5476,Z1083,Z1083⟩,⟨(R Z1976 u104 104),(R Z6096 u123 123),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2865,Z7009,Z2865,Z2865⟩⟩,⟨⟨Z378,Z4999,Z378,Z378⟩,⟨(R u122 Z1351 122),Z5649,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R Z2236 u123 123),Z6272,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3264,(R Z7264 u125 125),Z3264,Z3264⟩⟩,⟨⟨(R u5 Z626 5),Z5185,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u32 Z1580 32),Z5779,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2410 48),(R Z6448 u125 125),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3528,Z7527,Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5311,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1798,Z5872,Z1798,Z1798⟩,⟨Z2673,(R Z6700 u125 125),Z2673,Z2673⟩,⟨Z3858,(R Z7774 u123 123),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z193,Z4846,Z193,Z193⟩,⟨Z1131,Z5504,Z1131,Z1131⟩,⟨(R (R Z2026 u71 71) u104 104),(R Z6134 u71 71),(R (R Z2026 u71 71) u104 104),(R (R Z2026 u71 71) u104 104)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R (R Z7067 u71 71) u125 125),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z502,Z5046,Z502,Z502⟩,⟨(R u32 Z1425 32),Z5695,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2281 112),Z6318,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3337,(R Z7382 u125 125),Z3337,Z3337⟩⟩,⟨⟨Z676,Z5225,Z676,Z676⟩,⟨(R u32 Z1633 32),Z5806,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2465 48),Z6536,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3633,(R Z7562 u123 123),Z3633,Z3633⟩⟩,⟨⟨Z941,Z5363,Z941,Z941⟩,⟨Z1821,Z5970,Z1821,Z1821⟩,⟨Z2748,Z6796,Z2748,Z2748⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4733,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,Z5394,Z989,Z989⟩,⟨Z1873,(R Z6024 u123 123),Z1873,Z1873⟩,⟨Z2784,(R Z6889 u71 71),Z2784,Z2784⟩⟩,⟨⟨Z290,Z4902,Z290,Z290⟩,⟨(R (R Z1195 u71 71) u88 88),Z5551,(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨(R Z2159 u58 58),Z6184,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u122 Z3094 122),(R Z7112 u71 71),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z547,Z5072,Z547,Z547⟩,⟨(R u89 Z1504 89),Z5730,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R Z2346 u125 125),Z6366,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3437,Z7446,Z3437,Z3437⟩⟩,⟨⟨Z739,Z5264,Z739,Z739⟩,⟨Z1723,Z5832,Z1723,Z1723⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6604,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3708,(R Z7625 u123 123),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4770,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1030,Z5430,Z1030,Z1030⟩,⟨Z1943,Z6062,Z1943,Z1943⟩,⟨Z2833,(R Z6958 u125 125),Z2833,Z2833⟩⟩,⟨⟨(R u5 Z314 5),Z4946,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5582,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2203,(R Z6232 u125 125),Z2203,Z2203⟩,⟨(R Z3184 u58 58),(R Z7152 u71 71),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z593,Z5145,Z593,Z593⟩,⟨(R u96 Z1557 96),Z5757,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2386 112),Z6412,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3496,Z7491,Z3496,Z3496⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5291,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1759,Z5859,Z1759,Z1759⟩,⟨Z2628,Z6656,Z2628,Z2628⟩,⟨Z3813,(R Z7676 u123 123),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z180,Z4804,Z180,Z180⟩,⟨(R (R Z1094 u69 69) u81 81),Z5480,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1990,(R Z6104 u71 71),Z1990,Z1990⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7021 u125 125),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z5012,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1381 u25 25),Z5666,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u48 Z2248 48),(R Z6290 u125 125),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7306 u125 125),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u5 Z633 5),Z5192,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u96 Z1600 96),Z5785,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2430 112),Z6462,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3572,(R Z7537 u123 123),Z3572,Z3572⟩⟩,⟨⟨Z923,Z5332,Z923,Z923⟩,⟨Z1808,Z5930,Z1808,Z1808⟩,⟨Z2677,(R Z6729 u123 123),Z2677,Z2677⟩,⟨Z3862,(R (R Z7796 u123 123) u125 125),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z4860,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R Z1143 u88 88),Z5508,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u48 Z2039 48),(R Z6142 u71 71),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 Z3000 57),(R (R Z7081 u71 71) u125 125),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z506 u73 73),Z5055,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u32 Z1432 32),Z5702,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2312,Z6326,Z2312,Z2312⟩,⟨Z3352,(R Z7394 u125 125),Z3352,Z3352⟩⟩,⟨⟨Z680,Z5231,Z680,Z680⟩,⟨(R u96 Z1643 96),Z5810,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2475 112),Z6552,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3642,Z7569,Z3642,Z3642⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5372,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1828,Z5982,Z1828,Z1828⟩,⟨(R (R Z2756 u50 50) u53 53),Z6801,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4743,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z997,Z5407,Z997,Z997⟩,⟨Z1905,(R Z6032 u71 71),Z1905,Z1905⟩,⟨Z2796,(R (R Z6900 u71 71) u125 125),Z2796,Z2796⟩⟩,⟨⟨(R Z294 u69 69),Z4910,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1199 u71 71) u88 88),Z5560,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2167,Z6198,Z2167,Z2167⟩,⟨Z3108,(R (R Z7117 u71 71) u125 125),Z3108,Z3108⟩⟩,⟨⟨Z557,Z5087,Z557,Z557⟩,⟨(R u32 Z1522 32),Z5739,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2351 48),Z6374,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3454,(R Z7459 u123 123),Z3454,Z3454⟩⟩,⟨⟨Z746,Z5269,Z746,Z746⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5836,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2554 113),Z6616,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3756,(R Z7650 u123 123),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z160,Z4774,Z160,Z160⟩,⟨(R Z1038 u88 88),Z5458,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1957,Z6072,Z1957,Z1957⟩,⟨Z2837,(R Z6969 u123 123),Z2837,Z2837⟩⟩,⟨⟨Z354,Z4965,Z354,Z354⟩,⟨(R Z1333 u58 58),Z5586,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2208,Z6240,Z2208,Z2208⟩,⟨Z3222,(R (R Z7162 u71 71) u125 125),Z3222,Z3222⟩⟩,⟨⟨Z613,Z5156,Z613,Z613⟩,⟨(R u96 Z1561 96),Z5762,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2390 112),Z6422,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3503,Z7503,Z3503,Z3503⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5302,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1763,Z5864,Z1763,Z1763⟩,⟨Z2648,(R Z6668 u123 123),Z2648,Z2648⟩,⟨Z3824,(R Z7683 u123 123),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z184,Z4820,Z184,Z184⟩,⟨Z1105,Z5486,Z1105,Z1105⟩,⟨Z1997,(R Z6112 u71 71),Z1997,Z1997⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z7030 u125 125),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z475,Z5020,Z475,Z475⟩,⟨Z1394,Z5679,Z1394,Z1394⟩,⟨(R u48 Z2260 48),Z6298,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7341 u123 123),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z654,Z5202,Z654,Z654⟩,⟨(R u96 Z1604 96),Z5791,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2434 112),Z6472,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3614,(R Z7544 u123 123),Z3614,Z3614⟩⟩,⟨⟨Z927,Z5339,Z927,Z927⟩,⟨Z1812,Z5954,Z1812,Z1812⟩,⟨(R u113 Z2708 113),(R Z6738 u71 71),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3868,(R Z7807 u125 125),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z4865,(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨Z1148,Z5526,Z1148,Z1148⟩,⟨(R u48 Z2048 48),(R Z6152 u71 71),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3009,(R Z7088 u71 71),Z3009,Z3009⟩⟩,⟨⟨(R Z510 u73 73),Z5059,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u96 Z1446 96),Z5707,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2317,Z6334,Z2317,Z2317⟩,⟨Z3393,Z7404,Z3393,Z3393⟩⟩,⟨⟨Z694,Z5236,Z694,Z694⟩,⟨(R u96 Z1648 96),Z5814,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2480 112),Z6570,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3651,(R Z7576 u123 123),Z3651,Z3651⟩⟩,⟨⟨Z969,Z5376,Z969,Z969⟩,⟨Z1846,Z5994,Z1846,Z1846⟩,⟨Z2769,Z6811,Z2769,Z2769⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4751,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1005,Z5413,Z1005,Z1005⟩,⟨(R Z1922 u69 69),Z6040,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6939,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R Z298 u69 69),Z4921,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1215 32),Z5564,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u122 Z2172 122),Z6208,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z3115,(R (R Z7135 u71 71) u123 123),Z3115,Z3115⟩⟩,⟨⟨(R Z561 u73 73),Z5114,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1533 32),Z5744,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2362 48),Z6384,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3460,(R Z7472 u123 123),Z3460,Z3460⟩⟩,⟨⟨(R Z771 u71 71),Z5277,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1751,Z5850,Z1751,Z1751⟩,⟨(R u113 Z2558 113),(R Z6628 u125 125),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3761,(R Z7659 u125 125),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z172,Z4781,Z172,Z172⟩,⟨(R (R Z1064 u17 17) u53 53),Z5464,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1969,Z6080,Z1969,Z1969⟩,⟨Z2841,(R Z6999 u123 123),Z2841,Z2841⟩⟩,⟨⟨Z360,Z4981,Z360,Z360⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5621,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨Z2224,Z6254,Z2224,Z2224⟩,⟨(R (R Z3258 u123 123) u125 125),(R (R (R Z7172 u71 71) u123 123) u125 125),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨Z618,Z5171,Z618,Z618⟩,⟨(R u32 Z1576 32),Z5775,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2405 48),Z6432,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3512,Z7507,Z3512,Z3512⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5306,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5868,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2666,(R Z6686 u125 125),Z2666,Z2666⟩,⟨Z3829,(R Z7747 u125 125),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z188,Z4828,Z188,Z188⟩,⟨Z1119,Z5499,Z1119,Z1119⟩,⟨Z2017,(R Z6122 u71 71),Z2017,Z2017⟩,⟨(R u122 Z2991 122),(R (R Z7051 u71 71) u123 123),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z498,Z5035,Z498,Z498⟩,⟨Z1403,Z5686,Z1403,Z1403⟩,⟨(R u112 Z2274 112),Z6310,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3328,(R Z7361 u125 125),Z3328,Z3328⟩⟩,⟨⟨(R Z668 u69 69),Z5217,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1627 32),Z5798,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2457 48),(R Z6488 u123 123),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3618,(R Z7551 u125 125),Z3618,Z3618⟩⟩,⟨⟨(R Z932 u81 81),Z5357,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1817,Z5962,Z1817,Z1817⟩,⟨(R u113 Z2720 113),(R Z6777 u123 123),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3876,(R Z7828 u123 123),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z261,Z4874,Z261,Z261⟩,⟨Z1161,Z5537,Z1161,Z1161⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6166 u71 71) u125 125),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3018,(R (R Z7093 u71 71) u123 123),Z3018,Z3018⟩⟩,⟨⟨Z522,Z5064,Z522,Z522⟩,⟨Z1466,Z5714,Z1466,Z1466⟩,⟨Z2332,(R Z6346 u125 125),Z2332,Z2332⟩,⟨Z3399,(R Z7409 u123 123),Z3399,Z3399⟩⟩,⟨⟨Z706,Z5248,Z706,Z706⟩,⟨(R u96 Z1654 96),Z5824,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2506 113),Z6580,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3658,(R Z7604 u125 125),Z3658,Z3658⟩⟩,⟨⟨Z979,Z5380,Z979,Z979⟩,⟨Z1854,Z6002,Z1854,Z1854⟩,⟨Z2774,(R Z6828 u125 125),Z2774,Z2774⟩,Z4620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4720,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z985 u81 81),Z5389,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1869 u104 104),Z6014,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2781,(R Z6873 u125 125),Z2781,Z2781⟩⟩,⟨⟨Z285,Z4882,Z285,Z285⟩,⟨Z1185,Z5547,Z1185,Z1185⟩,⟨Z2136,Z6178,Z2136,Z2136⟩,⟨(R Z3078 u58 58),(R (R Z7106 u71 71) u125 125),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z544,Z5069,Z544,Z544⟩,⟨(R u89 Z1498 89),Z5726,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2343,Z6356,Z2343,Z2343⟩,⟨Z3433,Z7429,Z3433,Z3433⟩⟩,⟨⟨Z736,Z5258,Z736,Z736⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5829,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6598 u125 125),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3677,(R Z7617 u125 125),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4763,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1023,Z5423,Z1023,Z1023⟩,⟨Z1934,Z6050,Z1934,Z1934⟩,⟨Z2823,Z6947,Z2823,Z2823⟩⟩,⟨⟨Z308,Z4933,Z308,Z308⟩,⟨(R u89 Z1281 89),Z5577,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2193,Z6220,Z2193,Z2193⟩,⟨(R Z3180 u58 58),(R Z7148 u71 71),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z588,Z5141,Z588,Z588⟩,⟨(R u96 Z1548 96),Z5749,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2377 112),Z6402,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3489,(R Z7482 u125 125),Z3489,Z3489⟩⟩,⟨⟨Z777,Z5287,Z777,Z777⟩,⟨Z1756,Z5856,Z1756,Z1756⟩,⟨(R u113 Z2614 113),(R Z6648 u123 123),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3794,(R Z7671 u123 123),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z177,Z4794,Z177,Z177⟩,⟨(R (R Z1089 u69 69) u81 81),Z5477,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1977,(R Z6098 u125 125),Z1977,Z1977⟩,⟨Z2866,(R Z7014 u123 123),Z2866,Z2866⟩⟩,⟨⟨Z379,Z5001,Z379,Z379⟩,⟨(R u122 Z1353 122),Z5652,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2237,Z6276,Z2237,Z2237⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7271 u125 125),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u5 Z627 5),Z5186,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u32 Z1581 32),Z5780,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2411 48),Z6454,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3531,(R Z7529 u123 123),Z3531,Z3531⟩⟩,⟨⟨Z920,Z5312,Z920,Z920⟩,⟨Z1799,Z5874,Z1799,Z1799⟩,⟨Z2674,(R (R Z6710 u123 123) u125 125),Z2674,Z2674⟩,⟨Z3859,(R Z7775 u125 125),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z4848,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1139,Z5505,Z1139,Z1139⟩,⟨(R (R Z2027 u71 71) u104 104),(R Z6136 u71 71),(R (R Z2027 u71 71) u104 104),(R (R Z2027 u71 71) u104 104)⟩,⟨(R u122 (R Z2996 u121 121) 122),(R Z7068 u71 71),(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨Z503,Z5051,Z503,Z503⟩,⟨(R u32 Z1426 32),Z5696,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2286 112),Z6320,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3339,(R Z7386 u123 123),Z3339,Z3339⟩⟩,⟨⟨Z677,Z5227,Z677,Z677⟩,⟨(R u32 Z1636 32),Z5807,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2471 48),Z6540,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3635,(R Z7563 u125 125),Z3635,Z3635⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5368,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1822,Z5974,Z1822,Z1822⟩,⟨Z2749,Z6797,Z2749,Z2749⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4734,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z992,Z5396,Z992,Z992⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6026 u125 125),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2786,(R Z6893 u71 71),Z2786,Z2786⟩⟩,⟨⟨Z291,Z4903,Z291,Z291⟩,⟨(R Z1196 u88 88),Z5555,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2162 u58 58),Z6186,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3098,(R Z7113 u71 71),Z3098,Z3098⟩⟩,⟨⟨Z548,Z5077,Z548,Z548⟩,⟨(R u89 Z1509 89),Z5731,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R Z2347 u125 125),Z6368,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3439,(R Z7451 u123 123),Z3439,Z3439⟩⟩,⟨⟨Z740,Z5265,Z740,Z740⟩,⟨(R (R Z1733 u33 33) u50 50),Z5833,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2551 113),Z6606,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3710,(R Z7626 u125 125),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,Z4771,Z141,Z141⟩,⟨Z1031,Z5433,Z1031,Z1031⟩,⟨Z1950,Z6064,Z1950,Z1950⟩,⟨Z2834,Z6959,Z2834,Z2834⟩⟩,⟨⟨(R u5 Z315 5),Z4947,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5583,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2204,Z6234,Z2204,Z2204⟩,⟨(R u122 Z3201 122),(R (R Z7156 u71 71) u123 123),(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨Z599,Z5146,Z599,Z599⟩,⟨(R u96 Z1558 96),Z5758,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2387 112),Z6414,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3498,(R Z7499 u123 123),Z3498,Z3498⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5293,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1760,Z5861,Z1760,Z1760⟩,⟨Z2645,Z6658,Z2645,Z2645⟩,⟨Z3820,(R Z7677 u125 125),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z181,Z4812,Z181,Z181⟩,⟨Z1095,Z5482,Z1095,Z1095⟩,⟨Z1993,(R Z6106 u71 71),Z1993,Z1993⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7025 u123 123),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z459,Z5014,Z459,Z459⟩,⟨(R Z1383 u25 25),Z5668,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u48 Z2254 48),(R Z6292 u125 125),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7316,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z634,Z5196,Z634,Z634⟩,⟨(R u96 Z1601 96),Z5786,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2431 112),Z6464,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3579,(R Z7538 u125 125),Z3579,Z3579⟩⟩,⟨⟨Z924,Z5334,Z924,Z924⟩,⟨Z1809,Z5934,Z1809,Z1809⟩,⟨Z2678,(R Z6730 u125 125),Z2678,Z2678⟩,⟨Z3863,(R Z7801 u123 123),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z4861,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R Z1144 u88 88),Z5511,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u48 Z2044 48),(R Z6144 u71 71),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z3002 57),(R Z7083 u71 71),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z507 u73 73),Z5056,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u96 Z1440 96),Z5703,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2313,Z6328,Z2313,Z2313⟩,⟨Z3357,(R (R Z7397 u123 123) u125 125),Z3357,Z3357⟩⟩,⟨⟨Z689,Z5232,Z689,Z689⟩,⟨(R u96 Z1644 96),Z5811,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2476 112),Z6556,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3644,Z7570,Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5373,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1834,Z5984,Z1834,Z1834⟩,⟨(R (R Z2757 u50 50) u53 53),Z6802,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4745,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z999,Z5408,Z999,Z999⟩,⟨Z1911,Z6034,Z1911,Z1911⟩,⟨Z2797,(R Z6931 u125 125),Z2797,Z2797⟩⟩,⟨⟨(R Z295 u69 69),Z4911,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1203 32),Z5561,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u122 Z2168 122),Z6200,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z3109,(R Z7130 u71 71),Z3109,Z3109⟩⟩,⟨⟨Z558,Z5097,Z558,Z558⟩,⟨(R u32 Z1523 32),Z5741,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2352 48),Z6376,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3455,(R Z7460 u125 125),Z3455,Z3455⟩⟩,⟨⟨Z747,Z5271,Z747,Z747⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5837,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2555 113),(R Z6622 u123 123),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3758,(R Z7651 u125 125),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z161,Z4778,Z161,Z161⟩,⟨(R Z1040 u88 88),Z5459,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1958,Z6074,Z1958,Z1958⟩,⟨Z2838,(R Z6980 u123 123),Z2838,Z2838⟩⟩,⟨⟨Z356,Z4969,Z356,Z356⟩,⟨(R u89 Z1335 89),Z5597,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2209,Z6242,Z2209,Z2209⟩,⟨Z3228,(R (R Z7165 u71 71) u123 123),Z3228,Z3228⟩⟩,⟨⟨Z614,Z5157,Z614,Z614⟩,⟨(R u32 Z1573 32),Z5764,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2402 48),Z6424,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3505,Z7504,Z3505,Z3505⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5303,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1765,Z5865,Z1765,Z1765⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6672 u125 125),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3826,(R Z7684 u125 125),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z185,Z4822,Z185,Z185⟩,⟨Z1112,Z5487,Z1112,Z1112⟩,⟨Z2001,(R Z6114 u71 71),Z2001,Z2001⟩,⟨(R u122 Z2984 122),(R (R Z7036 u123 123) u125 125),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z478,Z5025,Z478,Z478⟩,⟨(R u89 Z1397 89),Z5681,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2261 48),Z6300,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3318,(R Z7342 u125 125),Z3318,Z3318⟩⟩,⟨⟨Z660,Z5203,Z660,Z660⟩,⟨(R u96 Z1605 96),Z5792,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2435 112),Z6476,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3615,(R Z7545 u125 125),Z3615,Z3615⟩⟩,⟨⟨Z928,Z5342,Z928,Z928⟩,⟨Z1813,Z5956,Z1813,Z1813⟩,⟨(R u113 Z2713 113),(R Z6741 u71 71),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3873,(R Z7813 u123 123),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z4866,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨Z1152,Z5529,Z1152,Z1152⟩,⟨(R u48 Z2050 48),(R Z6156 u71 71),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z3011 57),(R Z7089 u71 71),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z512,Z5060,Z512,Z512⟩,⟨(R u96 Z1450 96),Z5711,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2326,Z6336,Z2326,Z2326⟩,⟨Z3394,Z7405,Z3394,Z3394⟩⟩,⟨⟨Z695,Z5237,Z695,Z695⟩,⟨(R u96 Z1650 96),Z5815,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2482 112),Z6572,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3652,(R Z7577 u125 125),Z3652,Z3652⟩⟩,⟨⟨Z970,Z5377,Z970,Z970⟩,⟨Z1847,Z5996,Z1847,Z1847⟩,⟨Z2770,Z6821,Z2770,Z2770⟩,Z4512⟩⟩⟩,⟨⟨⟨⟨Z87,Z4752,Z87,Z87⟩,⟨Z1014,Z5414,Z1014,Z1014⟩,⟨(R Z1923 u69 69),Z6042,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2819,Z6941,Z2819,Z2819⟩⟩,⟨⟨Z299,Z4926,Z299,Z299⟩,⟨(R u32 Z1216 32),Z5565,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u122 Z2176 122),Z6210,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u57 Z3117 57),(R (R Z7136 u71 71) u125 125),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z562 u73 73),Z5116,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u32 Z1534 32),Z5745,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2363 48),Z6388,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3462,(R Z7473 u125 125),Z3462,Z3462⟩⟩,⟨⟨(R Z772 u71 71),Z5280,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1752,Z5852,Z1752,Z1752⟩,⟨(R u113 Z2602 113),Z6632,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3762,Z7663,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z173,Z4782,Z173,Z173⟩,⟨Z1070,Z5469,Z1070,Z1070⟩,⟨(R Z1971 u104 104),Z6084,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2843,(R Z7000 u125 125),Z2843,Z2843⟩⟩,⟨⟨Z366,Z4992,Z366,Z366⟩,⟨(R u89 Z1341 89),Z5624,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2226,Z6260,Z2226,Z2226⟩,⟨(R (R Z3260 u123 123) u125 125),(R Z7187 u125 125),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨(R u5 Z620 5),Z5178,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u32 Z1577 32),Z5776,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2407 48),Z6436,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3519,Z7508,Z3519,Z3519⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5307,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5869,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2670,(R Z6688 u125 125),Z2670,Z2670⟩,⟨Z3830,(R Z7752 u123 123),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z189,Z4830,Z189,Z189⟩,⟨Z1121,Z5501,Z1121,Z1121⟩,⟨Z2020,(R Z6124 u71 71),Z2020,Z2020⟩,⟨(R u122 Z2992 122),(R (R Z7052 u71 71) u125 125),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z499,Z5037,Z499,Z499⟩,⟨(R Z1411 u123 123),Z5692,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u112 Z2275 112),Z6312,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3331,(R Z7375 u123 123),Z3331,Z3331⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5221,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1628 32),Z5801,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2458 48),(R Z6490 u125 125),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3619,(R Z7555 u123 123),Z3619,Z3619⟩⟩,⟨⟨(R Z933 u81 81),Z5359,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1818,Z5964,Z1818,Z1818⟩,⟨(R u113 Z2726 113),(R Z6778 u125 125),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3877,(R Z7829 u125 125),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z262,Z4875,Z262,Z262⟩,⟨Z1163,Z5538,Z1163,Z1163⟩,⟨Z2110,(R (R Z6168 u71 71) u125 125),Z2110,Z2110⟩,⟨(R Z3073 u58 58),(R (R Z7094 u71 71) u125 125),(R Z3073 u58 58),(R Z3073 u58 58)⟩⟩,⟨⟨Z531,Z5065,Z531,Z531⟩,⟨Z1482,Z5717,Z1482,Z1482⟩,⟨Z2334,(R Z6348 u125 125),Z2334,Z2334⟩,⟨Z3420,(R Z7410 u125 125),Z3420,Z3420⟩⟩,⟨⟨Z720,Z5252,Z720,Z720⟩,⟨(R u96 Z1657 96),Z5825,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2507 113),Z6584,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3665,Z7605,Z3665,Z3665⟩⟩,⟨⟨Z980,Z5381,Z980,Z980⟩,⟨Z1860,Z6004,Z1860,Z1860⟩,⟨Z2775,(R Z6861 u123 123),Z2775,Z2775⟩,Z4632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z4724,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R Z986 u81 81),Z5391,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1870 u104 104),Z6016,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2782,(R Z6886 u71 71),Z2782,Z2782⟩⟩,⟨⟨Z287,Z4899,Z287,Z287⟩,⟨Z1187,Z5548,Z1187,Z1187⟩,⟨Z2145,Z6180,Z2145,Z2145⟩,⟨(R u122 Z3092 122),(R Z7108 u71 71),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z545,Z5070,Z545,Z545⟩,⟨Z1500,Z5727,Z1500,Z1500⟩,⟨(R Z2344 u125 125),Z6362,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3434,(R Z7432 u123 123),Z3434,Z3434⟩⟩,⟨⟨Z737,Z5261,Z737,Z737⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5830,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z6600 u125 125),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,⟨Z3680,(R Z7621 u123 123),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4767,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1024,Z5427,Z1024,Z1024⟩,⟨Z1936,Z6054,Z1936,Z1936⟩,⟨Z2829,Z6951,Z2829,Z2829⟩⟩,⟨⟨Z309,Z4940,Z309,Z309⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5580,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2201,(R Z6226 u123 123),Z2201,Z2201⟩,⟨(R Z3181 u58 58),(R (R Z7150 u71 71) u123 123),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z590,Z5143,Z590,Z590⟩,⟨(R u96 Z1549 96),Z5751,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2378 112),Z6404,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3491,(R Z7484 u123 123),Z3491,Z3491⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5288,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1757,Z5857,Z1757,Z1757⟩,⟨(R u113 Z2617 113),(R Z6650 u125 125),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3799,(R Z7672 u125 125),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z178,Z4796,Z178,Z178⟩,⟨(R (R Z1091 u69 69) u81 81),Z5478,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1984,(R Z6100 u125 125),Z1984,Z1984⟩,⟨Z2867,(R Z7015 u125 125),Z2867,Z2867⟩⟩,⟨⟨(R (R (R Z403 u71 71) u88 88) u104 104),Z5002,(R (R (R Z403 u71 71) u88 88) u104 104),(R (R (R Z403 u71 71) u88 88) u104 104)⟩,⟨Z1360,Z5659,Z1360,Z1360⟩,⟨(R Z2238 u123 123),Z6280,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7292 u123 123) u125 125),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z628,Z5189,Z628,Z628⟩,⟨(R u32 Z1582 32),Z5782,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2428 112),Z6456,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3533,(R Z7530 u125 125),Z3533,Z3533⟩⟩,⟨⟨Z921,Z5318,Z921,Z921⟩,⟨Z1800,Z5879,Z1800,Z1800⟩,⟨Z2675,(R (R Z6712 u123 123) u125 125),Z2675,Z2675⟩,⟨Z3860,(R Z7780 u123 123),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z4849,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1140,Z5506,Z1140,Z1140⟩,⟨(R (R Z2028 u71 71) u104 104),(R Z6138 u71 71),(R (R Z2028 u71 71) u104 104),(R (R Z2028 u71 71) u104 104)⟩,⟨(R u122 (R Z2997 u121 121) 122),(R Z7070 u71 71),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z504,Z5053,Z504,Z504⟩,⟨(R u32 Z1430 32),Z5697,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2292,Z6322,Z2292,Z2292⟩,⟨Z3341,(R Z7387 u125 125),Z3341,Z3341⟩⟩,⟨⟨Z678,Z5229,Z678,Z678⟩,⟨(R u32 Z1638 32),Z5808,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2472 112),Z6544,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3639,(R (R Z7566 u123 123) u125 125),Z3639,Z3639⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5369,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1825,Z5976,Z1825,Z1825⟩,⟨Z2750,Z6799,Z2750,Z2750⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4740,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z993,Z5404,Z993,Z993⟩,⟨Z1899,(R Z6028 u125 125),Z1899,Z1899⟩,⟨Z2787,(R Z6896 u71 71),Z2787,Z2787⟩⟩,⟨⟨Z292,Z4904,Z292,Z292⟩,⟨(R (R Z1197 u71 71) u88 88),Z5557,(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨Z2164,Z6194,Z2164,Z2164⟩,⟨(R Z3103 u123 123),(R Z7114 u71 71),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z555,Z5078,Z555,Z555⟩,⟨(R Z1516 u125 125),Z5733,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u48 Z2349 48),Z6370,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3451,(R Z7452 u125 125),Z3451,Z3451⟩⟩,⟨⟨Z741,Z5266,Z741,Z741⟩,⟨(R (R Z1734 u2 2) u33 33),Z5834,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u113 Z2552 113),Z6608,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3715,(R (R Z7632 u123 123) u125 125),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z158,Z4772,Z158,Z158⟩,⟨(R Z1036 u88 88),Z5448,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1955,Z6066,Z1955,Z1955⟩,⟨Z2835,Z6961,Z2835,Z2835⟩⟩,⟨⟨(R u5 Z316 5),Z4956,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨Z1307,Z5584,Z1307,Z1307⟩,⟨Z2205,Z6236,Z2205,Z2205⟩,⟨(R u122 Z3202 122),(R (R Z7157 u71 71) u125 125),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨Z600,Z5147,Z600,Z600⟩,⟨(R u96 Z1559 96),Z5759,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2388 112),Z6416,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3500,(R Z7500 u125 125),Z3500,Z3500⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5298,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1761,Z5862,Z1761,Z1761⟩,⟨Z2646,Z6660,Z2646,Z2646⟩,⟨Z3821,(R Z7680 u123 123),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z182,Z4816,Z182,Z182⟩,⟨Z1101,Z5483,Z1101,Z1101⟩,⟨Z1994,(R Z6108 u71 71),Z1994,Z1994⟩,⟨(R u57 (R u49 Z2904 49) 57),(R Z7026 u125 125),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z471,Z5015,Z471,Z471⟩,⟨(R u89 Z1388 89),Z5669,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2255 48),Z6294,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7319 u125 125),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u5 Z638 5),Z5197,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u96 Z1602 96),Z5787,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2432 112),Z6466,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3589,Z7539,Z3589,Z3589⟩⟩,⟨⟨Z925,Z5336,Z925,Z925⟩,⟨Z1810,Z5938,Z1810,Z1810⟩,⟨Z2679,(R Z6734 u71 71),Z2679,Z2679⟩,⟨Z3864,(R Z7802 u125 125),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z4862,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨(R Z1145 u88 88),Z5520,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u48 Z2045 48),(R Z6146 u71 71),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3005,(R Z7085 u71 71),Z3005,Z3005⟩⟩,⟨⟨(R Z508 u73 73),Z5057,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1444 96),Z5704,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2314,Z6330,Z2314,Z2314⟩,⟨Z3359,Z7399,Z3359,Z3359⟩⟩,⟨⟨Z692,Z5233,Z692,Z692⟩,⟨(R u96 Z1646 96),Z5812,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2477 112),(R Z6564 u123 123),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3645,Z7571,Z3645,Z3645⟩⟩,⟨⟨Z967,Z5374,Z967,Z967⟩,⟨Z1839,Z5990,Z1839,Z1839⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6804 u123 123),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4746,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1001,Z5409,Z1001,Z1001⟩,⟨(R Z1919 u69 69),Z6036,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2807,Z6932,Z2807,Z2807⟩⟩,⟨⟨(R Z296 u69 69),Z4916,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1209 32),Z5562,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u122 Z2170 122),Z6202,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u57 Z3111 57),(R Z7132 u71 71),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z559 u73 73),Z5101,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u32 Z1531 32),Z5742,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2360 48),Z6378,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3456,(R Z7466 u123 123),Z3456,Z3456⟩⟩,⟨⟨Z748,Z5272,Z748,Z748⟩,⟨Z1749,Z5848,Z1749,Z1749⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z6624 u123 123),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,⟨Z3759,Z7653,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4779,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1041 u88 88),Z5460,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1959,Z6076,Z1959,Z1959⟩,⟨Z2839,(R Z6981 u125 125),Z2839,Z2839⟩⟩,⟨⟨Z357,Z4971,Z357,Z357⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5603,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨Z2217,Z6244,Z2217,Z2217⟩,⟨Z3234,(R (R Z7168 u71 71) u123 123),Z3234,Z3234⟩⟩,⟨⟨Z616,Z5160,Z616,Z616⟩,⟨(R u32 Z1574 32),Z5765,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2403 48),Z6426,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3506,Z7505,Z3506,Z3506⟩⟩,⟨⟨Z883,Z5304,Z883,Z883⟩,⟨Z1770,Z5866,Z1770,Z1770⟩,⟨(R (R Z2652 u50 50) u51 51),Z6676,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3827,(R (R Z7687 u123 123) u125 125),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z186,Z4823,Z186,Z186⟩,⟨Z1114,Z5494,Z1114,Z1114⟩,⟨Z2014,(R Z6118 u71 71),Z2014,Z2014⟩,⟨(R u122 Z2985 122),(R Z7041 u71 71),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5027,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 Z1398 89),Z5683,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u112 Z2269 112),Z6302,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3320,Z7355,Z3320,Z3320⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5205,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1606 96),Z5794,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2436 112),Z6480,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3616,Z7548,Z3616,Z3616⟩⟩,⟨⟨(R Z930 u81 81),Z5353,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1814,(R Z5958 u71 71),Z1814,Z1814⟩,⟨(R u113 Z2714 113),(R (R Z6746 u71 71) u123 123),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3874,(R Z7814 u125 125),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z4867,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨Z1154,Z5531,Z1154,Z1154⟩,⟨Z2083,(R (R Z6162 u71 71) u123 123),Z2083,Z2083⟩,⟨(R u57 Z3012 57),(R Z7090 u71 71),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z518,Z5062,Z518,Z518⟩,⟨(R u96 Z1451 96),Z5712,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2328,(R Z6342 u123 123),Z2328,Z2328⟩,⟨Z3395,Z7406,Z3395,Z3395⟩⟩,⟨⟨Z697,Z5239,Z697,Z697⟩,⟨(R u96 Z1651 96),Z5816,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2483 112),Z6576,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3654,(R Z7595 u123 123),Z3654,Z3654⟩⟩,⟨⟨Z971,Z5378,Z971,Z971⟩,⟨Z1848,Z5998,Z1848,Z1848⟩,⟨Z2772,Z6822,Z2772,Z2772⟩,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4757,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1015,Z5415,Z1015,Z1015⟩,⟨Z1924,Z6044,Z1924,Z1924⟩,⟨Z2820,Z6942,Z2820,Z2820⟩⟩,⟨⟨(R u5 Z302 5),Z4927,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R u32 Z1218 32),Z5573,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u122 Z2182 122),Z6212,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u57 Z3118 57),(R (R Z7143 u71 71) u123 123),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z564 u73 73),Z5117,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u32 Z1535 32),Z5746,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2364 48),(R Z6396 u123 123),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3463,(R Z7477 u123 123),Z3463,Z3463⟩⟩,⟨⟨Z773,Z5284,Z773,Z773⟩,⟨Z1753,Z5853,Z1753,Z1753⟩,⟨(R u113 Z2604 113),Z6636,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3763,(R Z7665 u123 123),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z174,Z4783,Z174,Z174⟩,⟨Z1072,Z5470,Z1072,Z1072⟩,⟨(R Z1972 u104 104),Z6088,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2862,(R Z7007 u123 123),Z2862,Z2862⟩⟩,⟨⟨Z372,Z4996,Z372,Z372⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5638,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨Z2228,Z6268,Z2228,Z2228⟩,⟨(R Z3261 u125 125),Z7230,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z621,Z5183,Z621,Z621⟩,⟨(R u32 Z1578 32),Z5777,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2408 48),(R Z6442 u123 123),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3521,(R Z7510 u123 123),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5308,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1796,Z5870,Z1796,Z1796⟩,⟨Z2671,(R Z6694 u123 123),Z2671,Z2671⟩,⟨Z3831,(R Z7753 u125 125),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z191,Z4839,Z191,Z191⟩,⟨Z1127,Z5502,Z1127,Z1127⟩,⟨(R Z2024 u104 104),(R Z6130 u71 71),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u122 (R Z2993 u121 121) 122),(R Z7058 u71 71),(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z500,Z5042,Z500,Z500⟩,⟨(R u32 Z1419 32),Z5693,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2279 112),Z6314,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3333,(R Z7376 u125 125),Z3333,Z3333⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5223,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1629 32),Z5803,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2461 48),(R Z6492 u125 125),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3620,(R Z7556 u125 125),Z3620,Z3620⟩⟩,⟨⟨(R Z934 u81 81),Z5360,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1819,Z5966,Z1819,Z1819⟩,⟨(R Z2731 u125 125),(R Z6791 u123 123),(R Z2731 u125 125),(R Z2731 u125 125)⟩,⟨Z3878,(R (R Z7832 u123 123) u125 125),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z263,Z4877,Z263,Z263⟩,⟨Z1164,Z5541,Z1164,Z1164⟩,⟨(R (R Z2133 u73 73) u121 121),Z6170,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R Z3074 u58 58),(R Z7095 u71 71),(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5066,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1486,Z5720,Z1486,Z1486⟩,⟨Z2336,Z6350,Z2336,Z2336⟩,⟨Z3427,Z7416,Z3427,Z3427⟩⟩,⟨⟨Z721,Z5254,Z721,Z721⟩,⟨(R u96 (R Z1658 u88 88) 96),Z5826,(R u96 (R Z1658 u88 88) 96),(R u96 (R Z1658 u88 88) 96)⟩,⟨(R u113 Z2509 113),Z6588,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3668,(R Z7610 u123 123),Z3668,Z3668⟩⟩,⟨⟨Z981,Z5386,Z981,Z981⟩,⟨(R Z1865 u104 104),Z6006,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2776,(R Z6862 u125 125),Z2776,Z2776⟩,Z4676⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32840 ok32840)
