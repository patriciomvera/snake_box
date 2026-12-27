import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s23035 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 9371783757939645825076) (lf 22541666230281) (lf 22541666230281)) (node (lf 65424633258023) (lf 1157562557281550418) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711884953) (lf 765696606296424474) (lf 16711884953) (lf 16711884953)) (lf 3506491)) (node (node (lf 117659959279767) (lf 10805583892) (lf 117659959279767) (lf 117659959279767)) (node (lf 9224227824150620029098) (lf 891790796242665484) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777873) (lf 137447141638180) (lf 1777873) (lf 1777873)) (lf 8043492064049366286352)) (node (node (lf 270365) (lf 108862456250388) (lf 270365) (lf 270365)) (node (lf 1630279) (lf 693632415188598798) (lf 1630279) (lf 1630279)) (node (lf 2007157) (lf 1126015363751706706) (lf 2007157) (lf 2007157)) (lf 6641584557038233780252)) (node (node (lf 97318524510351) (lf 137447611514916) (lf 97318524510351) (lf 97318524510351)) (node (lf 6040485971) (lf 945853783786012692) (lf 6040485971) (lf 6040485971)) (lf 68177976049722) (lf 8043735266125826129950))) (node (node (node (lf 43432789811215) (lf 9298239977124063477814) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802505322663) (lf 78066265194504) (lf 135802505322663) (lf 135802505322663)) (node (lf 138003407855771) (lf 9076743924857162055706) (lf 138003407855771) (lf 138003407855771)) (lf 3490145)) (node (node (lf 50031738724379) (lf 137449758998536) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058221) (lf 84669643309068) (lf 12685058221) (lf 12685058221)) (node (lf 16577781959) (lf 945847188461338662) (lf 16577781959) (lf 16577781959)) (lf 8043618164838932889616)) (node (node (lf 3624255527) (lf 801729254424723478) (lf 3624255527) (lf 3624255527)) (node (lf 14564270279) (lf 7748398200965493506062) (lf 14564270279) (lf 14564270279)) (lf 1117027414004367540) (lf 6863008536317934354460)) (node (node (lf 3288670225) (lf 1157560355305472038) (lf 3288670225) (lf 3288670225)) (node (lf 16443449557) (lf 693636808403271702) (lf 16443449557) (lf 16443449557)) (lf 114852675792889672121417788) (lf 8855247897879028072492))) (node (node (node (lf 26939175854089) (lf 9150566947541339553850) (lf 26939175854089) (lf 26939175854089)) (node (lf 16711622839) (lf 93461307228168) (lf 16711622839) (lf 16711622839)) (node (lf 16980353229) (lf 1098969576328445988) (lf 16980353229) (lf 16980353229)) (lf 3416479)) (node (node (lf 51129237069845) (lf 135250735710220) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819325087) (lf 891806189405683724) (lf 12819325087) (lf 12819325087)) (node (lf 8389533805) (lf 9002956957358282653738) (lf 8389533805) (lf 8389533805)) (lf 7600770210677578252312)) (node (node (lf 101166882300070) (lf 747686059164614682) (lf 101166882300070) (lf 101166882300070)) (node (lf 1712333) (lf 1098956382189486094) (lf 1712333) (lf 1712333)) (lf 136905775308983) (lf 9371909845535072895004)) (node (node (lf 3624304691) (lf 891810593559330866) (lf 3624304691) (lf 3624304691)) (node (lf 122609976631495) (lf 9076545764274534137878) (lf 122609976631495) (lf 122609976631495)) (lf 1056895) (lf 9298276000423524368428))) (node (node (node (lf 1237015) (lf 9298239990318203011150) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 945853783786012680) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17114587343) (lf 1107983372787269668) (lf 17114587343) (lf 17114587343)) (lf 8043465042451602014224)) (node (node (lf 86441664369572614550798358) (lf 945844441963970574) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548473) (lf 7382859788) (lf 1548473) (lf 1548473)) (node (lf 69276682272814) (lf 97863917731890) (lf 69276682272814) (lf 69276682272814)) (lf 6346391615862070296604)) (node (node (lf 103365905588394) (lf 141298384551972) (lf 103365905588394) (lf 103365905588394)) (node (lf 7583965263) (lf 97859890610196) (lf 7583965263) (lf 7583965263)) (lf 13872528070710259286072) (lf 8043591150937750011934)) (node (node (lf 64324987412517) (lf 141300532609094) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973401625) (lf 747682203089272858) (lf 5973401625) (lf 5973401625)) (lf 3522833) (lf 9371864819434403758126)))) (node (node (node (node (lf 21991843299337) (lf 7600896327959819272246) (lf 21991843299337) (lf 21991843299337)) (node (lf 93696104730989123407855638) (lf 135250735710316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626072694811) (lf 7748434236359582302234) (lf 67626072694811) (lf 67626072694811)) (lf 3473729)) (node (node (lf 84628054252200188107210772) (lf 88520215609352) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227823600260169882) (lf 2416082956) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1712289) (lf 1108019656671526948) (lf 1712289) (lf 1712289)) (lf 8043537100045640073232)) (node (node (lf 1319069) (lf 17247879188) (lf 1319069) (lf 1319069)) (node (lf 118211393167559) (lf 765690004797423630) (lf 118211393167559) (lf 118211393167559)) (node (lf 8121131061) (lf 134148204118124) (lf 8121131061) (lf 8121131061)) (lf 6641602571436743295004)) (node (node (lf 105015105904783) (lf 801732003941990438) (lf 105015105904783) (lf 105015105904783)) (node (lf 1089990970954121427) (lf 108858899480596) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 140204578660539) (lf 9298140884738121613342))) (node (node (node (lf 42882966880271) (lf 9372080996614564446262) (lf 42882966880271) (lf 42882966880271)) (node (lf 9076653869361651925142) (lf 7382073352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369947) (lf 1107970178648211482) (lf 8389369947) (lf 8389369947)) (lf 3441009)) (node (node (lf 49481915793435) (lf 88521021014028) (lf 49481915793435) (lf 49481915793435)) (node (lf 16980091053) (lf 93461307228172) (lf 16980091053) (lf 16980091053)) (node (lf 16712081609) (lf 1107976775717978150) (lf 16712081609) (lf 16712081609)) (lf 9298275985030361579536)) (node (node (lf 100067236446375) (lf 1157540563022135318) (lf 100067236446375) (lf 100067236446375)) (node (lf 1712329) (lf 7748434229762512535566) (lf 1712329) (lf 1712329)) (lf 69827109511255) (lf 7379535384781250838556)) (node (node (lf 11879702697) (lf 1157522972178006058) (lf 11879702697) (lf 11879702697)) (node (lf 48934106587207) (lf 765694402843934742) (lf 48934106587207) (lf 48934106587207)) (lf 69827243729007) (lf 8043618180232095678508))) (node (node (node (lf 96767761850510) (lf 9298239979323086733370) (lf 96767761850510) (lf 96767761850510)) (node (lf 12416524441) (lf 7248052232) (lf 12416524441) (lf 12416524441)) (node (lf 6376087631) (lf 891806189405683748) (lf 6376087631) (lf 6376087631)) (lf 3359103)) (node (node (lf 103364831715482) (lf 725162012908371982) (lf 103364831715482) (lf 103364831715482)) (node (lf 17114325175) (lf 1107978974740693004) (lf 17114325175) (lf 17114325175)) (node (lf 68727060930605) (lf 1107978974741233706) (lf 68727060930605) (lf 68727060930605)) (lf 6641584554839210524696)) (node (node (lf 3892674603) (lf 801729254693158938) (lf 3892674603) (lf 3892674603)) (node (lf 61028331806735) (lf 1107963581578461198) (lf 61028331806735) (lf 61028331806735)) (lf 140204310323383) (lf 9371927859933582409756)) (node (node (lf 133602945179827) (lf 97867340283954) (lf 133602945179827) (lf 133602945179827)) (node (lf 118211661586583) (lf 801723204292198422) (lf 118211661586583) (lf 118211661586583)) (lf 2105599) (lf 7896026214343152943150))) (node (node (node (lf 47832447049751) (lf 9298239993616737894484) (lf 47832447049751) (lf 47832447049751)) (node (lf 138001394393267) (lf 108858899480584) (lf 138001394393267) (lf 138001394393267)) (node (lf 761945) (lf 108859033698340) (lf 761945) (lf 761945)) (lf 6346382602065745772560)) (node (node (lf 105014032031895) (lf 88520216395790) (lf 105014032031895) (lf 105014032031895)) (node (lf 1515697) (lf 134148204118028) (lf 1515697) (lf 1515697)) (node (lf 140753663295664) (lf 1107983372787761202) (lf 140753663295664) (lf 140753663295664)) (lf 6862900449926877265948)) (node (node (lf 12617883818) (lf 108862456250404) (lf 12617883818) (lf 12617883818)) (node (lf 14027448525) (lf 7382269972) (lf 14027448525) (lf 14027448525)) (lf 16712130777) (lf 7379535385880762466334)) (node (node (lf 134702859460787) (lf 1107994370789785670) (lf 134702859460787) (lf 134702859460787)) (node (lf 8120901705) (lf 945840589646364698) (lf 8120901705) (lf 8120901705)) (lf 3490073) (lf 9298086850338686091310)))) (node (node (node (node (lf 42334217707533) (lf 9371846809433940754486) (lf 42334217707533) (lf 42334217707533)) (node (lf 101717107859607) (lf 141303619682414) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439131) (lf 9076599809669085937690) (lf 121510733439131) (lf 121510733439131)) (lf 3359055)) (node (node (lf 101165808427158) (lf 91270269943816) (lf 101165808427158) (lf 101165808427158)) (node (lf 8389107771) (lf 945838390622994444) (lf 8389107771) (lf 8389107771)) (node (lf 1990891) (lf 9224137740059081523238) (lf 1990891) (lf 1990891)) (lf 7822194185559232315408)) (node (node (lf 3557105701) (lf 141303753916436) (lf 3557105701) (lf 3557105701)) (node (lf 117661570236615) (lf 78072573624334) (lf 117661570236615) (lf 117661570236615)) (node (lf 136905641320629) (lf 1126034055449444460) (lf 136905641320629) (lf 136905641320629)) (lf 8855211860285916020764)) (node (node (lf 792729753094504590) (lf 945847192018108454) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1744981) (lf 1098993765584617492) (lf 1744981) (lf 1744981)) (lf 9372081034554964132026) (lf 7822230227550390878248))) (node (node (node (lf 113811198828687) (lf 9298086856935755857978) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639543) (lf 2416082952) (lf 8120639543) (lf 8120639543)) (node (lf 8389369885) (lf 1125984577426145306) (lf 8389369885) (lf 8389369885)) (lf 3539313)) (node (node (lf 102265185861787) (lf 108862456250380) (lf 102265185861787) (lf 102265185861787)) (node (lf 4228341791) (lf 7248052236) (lf 4228341791) (lf 4228341791)) (node (lf 136355549855944) (lf 801734199542693930) (lf 136355549855944) (lf 136355549855944)) (lf 6346382606463792283672)) (node (node (lf 1384489) (lf 1098966829831716886) (lf 1384489) (lf 1384489)) (node (lf 15772377293) (lf 9076599803072016171022) (lf 15772377293) (lf 15772377293)) (lf 69277286588502) (lf 8855274910680699322396)) (node (node (lf 11879686289) (lf 1157540564364312618) (lf 11879686289) (lf 11879686289)) (node (lf 65426781003799) (lf 82470620135446) (lf 65426781003799) (lf 65426781003799)) (lf 69826975227999) (lf 9371864818334892130348))) (node (node (node (lf 114361021759633) (lf 9372081006510169096264) (lf 114361021759633) (lf 114361021759633)) (node (lf 33539064487979) (lf 137447141048328) (lf 33539064487979) (lf 33539064487979)) (node (lf 8523603999) (lf 1098971775351734308) (lf 8523603999) (lf 8523603999)) (lf 3506559)) (node (node (lf 120958896832669) (lf 747686058359308302) (lf 120958896832669) (lf 120958896832669)) (node (lf 516153) (lf 97863917256716) (lf 516153) (lf 516153)) (node (lf 68726792233005) (lf 1125993373519167530) (lf 68726792233005) (lf 68726792233005)) (lf 7379481339386699038744)) (node (node (lf 128654538801323) (lf 88521021685786) (lf 128654538801323) (lf 128654538801323)) (node (lf 14027448519) (lf 82470620020756) (lf 14027448519) (lf 14027448519)) (lf 9372063017957968363702) (lf 8043537107742221467678)) (node (node (lf 133053122248883) (lf 1098976176418750514) (lf 133053122248883) (lf 133053122248883)) (node (lf 135804116066455) (lf 945838392368316438) (lf 135804116066455) (lf 135804116066455)) (lf 3416479) (lf 7600896323561772761134))) (node (node (node (lf 47282624118807) (lf 9371927891819419615318) (lf 47282624118807) (lf 47282624118807)) (node (lf 138001528610995) (lf 134148204101640) (lf 138001528610995) (lf 138001528610995)) (node (lf 1827037) (lf 115455969345572) (lf 1827037) (lf 1827037)) (lf 7600761199080276983824)) (node (node (lf 105014031999119) (lf 1125988427059118094) (lf 105014031999119) (lf 105014031999119)) (node (lf 2105521) (lf 765690004797292558) (lf 2105521) (lf 2105521)) (node (lf 16443662515) (lf 1098987168515063878) (lf 16443662515) (lf 16443662515)) (lf 7822131141761518780444)) (node (node (lf 61026184060971) (lf 8657944612) (lf 61026184060971) (lf 61026184060971)) (node (lf 16174948557) (lf 91266713174036) (lf 16174948557) (lf 16174948557)) (lf 9445854497302812229816) (lf 8043618172535514284062)) (node (node (lf 134152768102578) (lf 115459526328402) (lf 134152768102578) (lf 134152768102578)) (node (lf 14564384969) (lf 1107970178647621658) (lf 14564384969) (lf 14564384969)) (lf 3408159) (lf 9371909855430677545006)))) (node (node (node (node (lf 41784394776589) (lf 8043744286519220420662) (lf 41784394776589) (lf 41784394776589)) (node (lf 100617327796375) (lf 1126034058066739316) (lf 100617327796375) (lf 100617327796375)) (node (lf 16846151899) (lf 9076689881661633511450) (lf 16846151899) (lf 16846151899)) (lf 3375457)) (node (node (lf 118759605141657) (lf 115459526115336) (lf 118759605141657) (lf 118759605141657)) (node (lf 12685107381) (lf 84664811470860) (lf 12685107381) (lf 12685107381)) (node (lf 958501) (lf 7748524314949199642662) (lf 958501) (lf 958501)) (lf 7527055287578597376016)) (node (node (lf 30239724216359) (lf 747686058896179222) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 1125977980355772430) (lf 1646665) (lf 1646665)) (lf 136905641074869) (lf 7527055294175667142684)) (node (node (lf 3288719405) (lf 91270270533670) (lf 3288719405) (lf 3288719405)) (node (lf 14564368595) (lf 137447141638164) (lf 14564368595) (lf 14564368595)) (lf 68727732084845) (lf 7527055302971760164908))) (node (node (node (lf 927837191354318991) (lf 8043744288718243676218) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8120639513) (lf 84664811470856) (lf 8120639513) (lf 8120639513)) (node (lf 14832853149) (lf 891803990382395428) (lf 14832853149) (lf 14832853149)) (lf 3449251)) (node (node (lf 119859250970779) (lf 17247862796) (lf 119859250970779) (lf 119859250970779)) (node (lf 4228243487) (lf 137447141048332) (lf 4228243487) (lf 4228243487)) (node (lf 136355549610152) (lf 9002902914162754109482) (lf 136355549610152) (lf 136355549610152)) (lf 9371648634557661675544)) (node (node (lf 10920724719606218145800) (lf 1157562553255018518) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 15705161932) (lf 945833994321805326) (lf 15705161932) (lf 15705161932)) (lf 140204444672243) (lf 8043681221830785957916)) (node (node (lf 16174686353) (lf 1157559256062263338) (lf 16174686353) (lf 16174686353)) (node (lf 119311441748119) (lf 1125982378402283542) (lf 119311441748119) (lf 119311441748119)) (lf 9445881521099733975230) (lf 8855419034664868462636))) (node (node (node (lf 28589181566997) (lf 9298276018015710412876) (lf 28589181566997) (lf 28589181566997)) (node (lf 32439015923739) (lf 945849385739436040) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967070879) (lf 945853783786012708) (lf 14967070879) (lf 14967070879)) (lf 6198790635077291409424)) (node (node (lf 52228882915351) (lf 801729253887852558) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564857) (lf 108859033698316) (lf 1564857) (lf 1564857)) (node (lf 69826438094895) (lf 891810590002561074) (lf 69826438094895) (lf 69826438094895)) (lf 9371864807339775852568)) (node (node (lf 24741897609229) (lf 1107974029354909722) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893165199) (lf 84669643309076) (lf 13893165199) (lf 13893165199)) (lf 9372058511608756486326) (lf 8043555122140730982430)) (node (node (lf 31339638579237) (lf 1125997774183022642) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076770979996205891734) (lf 1107967979624955926) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3547567) (lf 9150422825756193669166))) (node (node (node (lf 100066162573463) (lf 9298276037806919712880) (lf 100066162573463) (lf 100066162573463)) (node (lf 138001260109995) (lf 693632409685573644) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826977) (lf 1126015363751493668) (lf 1826977) (lf 1826977)) (lf 6346391609265000529936)) (node (node (lf 8191210140627843104910) (lf 91270269943828) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1679561) (lf 693632410356760590) (lf 1679561) (lf 1679561)) (node (lf 16846315731) (lf 9224471024023693590598) (lf 16846315731) (lf 16846315731)) (lf 9150296715071022415900)) (node (node (lf 61026049810447) (lf 135250735710244) (lf 61026049810447) (lf 61026049810447)) (node (lf 16174948497) (lf 93465870680084) (lf 16174948497) (lf 16174948497)) (lf 68727731871803) (lf 9371783745845017919518)) (node (node (lf 31339772796967) (lf 1098993768604794962) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885013) (lf 9076545766473557393434) (lf 16711885013) (lf 16711885013)) (lf 3424553) (lf 9372062977818008420398))))) (node (node (node (node (node (lf 40133852274697) (lf 9298239976024551850036) (lf 40133852274697) (lf 40133852274697)) (node (lf 65424633258007) (lf 8657944684) (lf 65424633258007) (lf 65424633258007)) (node (lf 1794139) (lf 9002776804577094483994) (lf 1794139) (lf 1794139)) (lf 3375425)) (node (node (lf 1253401) (lf 93469293944874) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 945833992576417804) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2105561) (lf 134148204118052) (lf 2105561) (lf 2105561)) (lf 6346436645261274316816)) (node (node (lf 270361) (lf 115459526115348) (lf 270361) (lf 270361)) (node (lf 5235081287) (lf 693632415322816526) (lf 5235081287) (lf 5235081287)) (node (lf 8389599349) (lf 1108000964973805650) (lf 8389599349) (lf 8389599349)) (lf 6862945485923151052828)) (node (node (lf 97318524477583) (lf 141304022384676) (lf 97318524477583) (lf 97318524477583)) (node (lf 6040502355) (lf 97863783038996) (lf 6040502355) (lf 6040502355)) (lf 69277487677498) (lf 8043744273325080887326))) (node (node (node (lf 43433863553039) (lf 9372026953419035902006) (lf 43433863553039) (lf 43433863553039)) (node (lf 135801968320663) (lf 82464848576520) (lf 135801968320663) (lf 135801968320663)) (node (lf 16846119067) (lf 9224317877447106904090) (lf 16846119067) (lf 16846119067)) (lf 3514795)) (node (node (lf 50031738740763) (lf 88520215609356) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058205) (lf 1107970178647539724) (lf 12685058205) (lf 12685058205)) (node (lf 16577781927) (lf 9076743931454231822374) (lf 16577781927) (lf 16577781927)) (lf 7600977371862391160848)) (node (node (lf 100617059377319) (lf 1157522970835828758) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646791) (lf 765690009226657806) (lf 1646791) (lf 1646791)) (lf 1135041812513849524) (lf 7896026204447548293148)) (node (node (lf 7583703081) (lf 1125991177113255974) (lf 7583703081) (lf 7583703081)) (node (lf 16443482325) (lf 7305604289999667413014) (lf 16443482325) (lf 16443482325)) (lf 1153060609606975676) (lf 9371756731943835041836))) (node (node (node (lf 82209907429036952849072140) (lf 9298140900131284402234) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622761) (lf 97859890610184) (lf 12416622761) (lf 12416622761)) (node (lf 14832738461) (lf 1107976775717404708) (lf 14832738461) (lf 14832738461)) (lf 3473789)) (node (node (lf 33537051025421) (lf 141303753916428) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325179) (lf 945849385739436044) (lf 17114325179) (lf 17114325179)) (node (lf 7584194637) (lf 9224317886243199926314) (lf 7584194637) (lf 7584194637)) (lf 7895918115857467949080)) (node (node (lf 1400875) (lf 1157516374034399258) (lf 1400875) (lf 1400875)) (node (lf 1810637) (lf 1107963581578444814) (lf 1810637) (lf 1810637)) (lf 140204310421719) (lf 8855419025868775440412)) (node (node (lf 3892740147) (lf 1157533967831318578) (lf 3892740147) (lf 3892740147)) (node (lf 135804653068499) (lf 9224119716864478986262) (lf 135804653068499) (lf 135804653068499)) (lf 1056893) (lf 9372080991117006307372))) (node (node (node (lf 30238650343447) (lf 9298276019115222040654) (lf 30238650343447) (lf 30238650343447)) (node (lf 94905178124558541550600218) (lf 97863783038984) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14966972575) (lf 1125997771565187108) (lf 14966972575) (lf 14966972575)) (lf 9371630615761105649680)) (node (node (lf 86441664369572614550798350) (lf 1157540562485264398) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548465) (lf 134148204101644) (lf 1548465) (lf 1548465)) (node (lf 1974385) (lf 1098976173398786098) (lf 1974385) (lf 1974385)) (lf 6420178592157042720796)) (node (node (lf 103365905588394) (lf 93469293232164) (lf 103365905588394) (lf 103365905588394)) (node (lf 7583965257) (lf 108856349065236) (lf 7583965257) (lf 7583965257)) (lf 13872528070710125068344) (lf 7600878300367170224158)) (node (node (lf 64324987412501) (lf 108862456578118) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973385289) (lf 765696601867190298) (lf 5973385289) (lf 5973385289)) (lf 3375385) (lf 7896134300734210031662)))) (node (node (node (node (lf 39585103151113) (lf 8043618185729653817398) (lf 39585103151113) (lf 39585103151113)) (node (lf 93696104730989123407757334) (lf 141303753916524) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765696389844770185242) (lf 801725403315453978) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 3506497)) (node (node (lf 84628054252200188107210760) (lf 17247141896) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124085) (lf 7247921164) (lf 4094124085) (lf 4094124085)) (node (lf 9445732885817342951584) (lf 1126034055449444388) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 9371702673355143708688)) (node (node (lf 1319065) (lf 134151224066068) (lf 1319065) (lf 1319065)) (node (lf 127007486189767) (lf 801718802353258510) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528305913909) (lf 135247849963628) (lf 66528305913909) (lf 66528305913909)) (lf 6862963500321660567580)) (node (node (lf 105015105872015) (lf 1157522971909570598) (lf 105015105872015) (lf 105015105872015)) (node (lf 133055269994707) (lf 1098987168514752532) (lf 133055269994707) (lf 133055269994707)) (lf 9372081034555501134042) (lf 9371927861033094037534))) (node (node (node (lf 42884040622095) (lf 8043681238323460374586) (lf 42884040622095) (lf 42884040622095)) (node (lf 9076653869361651826838) (lf 135247849160712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869853) (lf 1125984577426128922) (lf 6241869853) (lf 6241869853)) (lf 3457393)) (node (node (lf 49481915809819) (lf 91270269943820) (lf 49481915809819) (lf 49481915809819)) (node (lf 16980091037) (lf 97859890610188) (lf 16980091037) (lf 16980091037)) (node (lf 16712081577) (lf 1125991174495895590) (lf 16712081577) (lf 16712081577)) (lf 9372080975723843518480)) (node (node (lf 126455515512999) (lf 88520753250326) (lf 126455515512999) (lf 126455515512999)) (node (lf 1777865) (lf 801718806245687310) (lf 1777865) (lf 1777865)) (lf 69827109511223) (lf 7822257242551085383708)) (node (node (lf 11879702673) (lf 891806195512819754) (lf 11879702673) (lf 11879702673)) (node (lf 52232641470535) (lf 801723200399769622) (lf 52232641470535) (lf 52232641470535)) (lf 69827243728991) (lf 8855274919476792344620))) (node (node (node (lf 114359947894926) (lf 9298276008120105762874) (lf 114359947894926) (lf 114359947894926)) (node (lf 16711622825) (lf 7382269960) (lf 16711622825) (lf 16711622825)) (node (lf 8523604059) (lf 945849385739436068) (lf 8523604059) (lf 8523604059)) (lf 3383707)) (node (node (lf 120957017759898) (lf 725164211931660302) (lf 120957017759898) (lf 120957017759898)) (node (lf 12819226783) (lf 1125993373518610444) (lf 12819226783) (lf 12819226783)) (node (lf 62129722466349) (lf 1125993373519151146) (lf 62129722466349) (lf 62129722466349)) (lf 7895981166252251250712)) (node (node (lf 3892690987) (lf 1157522971104264218) (lf 3892690987) (lf 3892690987)) (node (lf 61029271330887) (lf 82465788182548) (lf 61029271330887) (lf 61029271330887)) (lf 140204310192311) (lf 9372026939125384740892)) (node (node (lf 133603213631667) (lf 141299190431794) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164759) (lf 9224173760060007530518) (lf 135804116164759) (lf 135804116164759)) (lf 2105597) (lf 9150404811357684154414))) (node (node (node (lf 29688827412503) (lf 9372026969911710318676) (lf 29688827412503) (lf 29688827412503)) (node (lf 103916399583387) (lf 115455969345544) (lf 103916399583387) (lf 103916399583387)) (node (lf 1056857) (lf 1098987168514752548) (lf 1056857) (lf 1056857)) (lf 6420169578360718196752)) (node (node (lf 122606218076311) (lf 141296774529038) (lf 122606218076311) (lf 122606218076311)) (node (lf 1515681) (lf 135247849963532) (lf 1515681) (lf 1515681)) (node (lf 16577896691) (lf 1125997771565678642) (lf 16577896691) (lf 16577896691)) (lf 7379409283991684235292)) (node (node (lf 12617908397) (lf 17247862820) (lf 12617908397) (lf 12617908397)) (node (lf 14027448521) (lf 134148203511828) (lf 14027448521) (lf 14027448521)) (lf 16712130745) (lf 7527109338470707314718)) (node (node (lf 103366442524850) (lf 1157560357452955718) (lf 103366442524850) (lf 103366442524850)) (node (lf 5973286937) (lf 84669643391002) (lf 5973286937) (lf 5973286937)) (lf 3522841) (lf 9371873826633658515502)))) (node (node (node (node (lf 42334217805837) (lf 9371864823832450269238) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802102669479) (lf 141303753916526) (lf 135802102669479) (lf 135802102669479)) (node (lf 16846135515) (lf 891797395863027738) (lf 16846135515) (lf 16846135515)) (lf 3457359)) (node (node (lf 118757994471574) (lf 93469293232136) (lf 118757994471574) (lf 118757994471574)) (node (lf 4094074909) (lf 82470620020748) (lf 4094074909) (lf 4094074909)) (node (lf 16242262246) (lf 801732000385220646) (lf 16242262246) (lf 16242262246)) (lf 9371720687753653223440)) (node (node (lf 3557138469) (lf 137449758998548) (lf 3557138469) (lf 3557138469)) (node (lf 126457663258823) (lf 78072707842062) (lf 126457663258823) (lf 126457663258823)) (node (lf 139104664576213) (lf 1126035154961088620) (lf 139104664576213) (lf 139104664576213)) (lf 9297933718055750565916)) (node (node (lf 855780697969082510) (lf 1157540564095877158) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 51132995624981) (lf 7382859796) (lf 51132995624981) (lf 51132995624981)) (lf 9298289549712696230074) (lf 8043618178033072422952))) (node (node (node (lf 95668115996815) (lf 9371873833230728282170) (lf 95668115996815) (lf 95668115996815)) (node (lf 3825639449) (lf 135247849226248) (lf 3825639449) (lf 3825639449)) (node (lf 14832853205) (lf 9076897047244492931098) (lf 14832853205) (lf 14832853205)) (lf 3375481)) (node (node (lf 119857371906203) (lf 115459526115340) (lf 119857371906203) (lf 119857371906203)) (node (lf 8523341883) (lf 7382269964) (lf 8523341883) (lf 8523341883)) (node (lf 136355549855912) (lf 9002812842170206535722) (lf 136355549855912) (lf 136355549855912)) (lf 6715317487938654404632)) (node (node (lf 22542605918217) (lf 1107974029086474262) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772377295) (lf 9224173755661961019406) (lf 15772377295) (lf 15772377295)) (lf 69277286588470) (lf 9150422815860589019164)) (node (node (lf 16174686381) (lf 141298653560874) (lf 16174686381) (lf 16174686381)) (node (lf 65426780905495) (lf 82470754353174) (lf 65426780905495) (lf 65426780905495)) (lf 115457138711704186634616894) (lf 8855364991469339918380))) (node (node (node (lf 29139004497941) (lf 8855419052257054507084) (lf 29139004497941) (lf 29139004497941)) (node (lf 67624059232299) (lf 1125991174495322120) (lf 67624059232299) (lf 67624059232299)) (node (lf 14967070935) (lf 1107978974740693028) (lf 14967070935) (lf 14967070935)) (lf 3539327)) (node (node (lf 1302559) (lf 1157516373229092878) (lf 1302559) (lf 1302559)) (node (lf 516145) (lf 1107983372787269644) (lf 516145) (lf 516145)) (node (lf 69826572574799) (lf 9076897056040585953322) (lf 69826572574799) (lf 69826572574799)) (lf 7896026202248525037592)) (node (node (lf 128655344107691) (lf 88521021702170) (lf 128655344107691) (lf 128655344107691)) (node (lf 14027448463) (lf 1107967979624251412) (lf 14027448463) (lf 14027448463)) (lf 9372063017957968232630) (lf 6862963501421172195358)) (node (node (lf 133053390684339) (lf 1157559256599134258) (lf 133053390684339) (lf 133053390684339)) (node (lf 9076798002144061571270) (lf 9002956946363166375958) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3449251) (lf 7896044228741662457902))) (node (node (node (lf 118208171548823) (lf 9298239994716249522262) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015911211163) (lf 135247849947144) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827033) (lf 115456103563300) (lf 1827033) (lf 1827033)) (lf 8043483056850111528976)) (node (node (lf 7010483411371519295630) (lf 1157562552718147598) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 2105505) (lf 78072573493262) (lf 2105505) (lf 2105505)) (node (lf 16846348531) (lf 1107994367904022598) (lf 16846348531) (lf 16846348531)) (lf 7895918118056491204636)) (node (node (lf 25841409253391) (lf 17247879204) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027432081) (lf 1125991174495322132) (lf 14027432081) (lf 14027432081)) (lf 2056315) (lf 8855274911780210950174)) (node (node (lf 134153036538034) (lf 141301337915474) (lf 134153036538034) (lf 134153036538034)) (node (lf 16711885015) (lf 1125984577425539098) (lf 16711885015) (lf 16711885015)) (lf 3490079) (lf 9298239972726016966702)))) (node (node (node (node (lf 41784394874893) (lf 8855401025763917086774) (lf 41784394874893) (lf 41784394874893)) (node (lf 135801968418983) (lf 1157562559563251828) (lf 135801968418983) (lf 135801968418983)) (node (lf 14967070875) (lf 945840591391571994) (lf 14967070875) (lf 14967070875)) (lf 3408225)) (node (node (lf 1269787) (lf 17247862792) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 765696601867108364) (lf 12685107373) (lf 12685107373)) (node (lf 2023655) (lf 891803992932794406) (lf 2023655) (lf 2023655)) (lf 9371756716550672252944)) (node (node (lf 29689901285415) (lf 1157516373765963798) (lf 29689901285415) (lf 29689901285415)) (node (lf 44535120453641) (lf 747675610717143054) (lf 44535120453641) (lf 44535120453641)) (lf 139104664330421) (lf 7600842270470639566876)) (node (node (lf 3288703017) (lf 141298385141798) (lf 3288703017) (lf 3288703017)) (node (lf 14832804051) (lf 134148204118036) (lf 14832804051) (lf 14832804051)) (lf 68727329366109) (lf 7600842279266732589100))) (node (node (node (lf 113261375897743) (lf 9298122885732774887482) (lf 113261375897743) (lf 113261375897743)) (node (lf 12416639157) (lf 801725399422943240) (lf 12416639157) (lf 12416639157)) (node (lf 14832804045) (lf 945847186716147748) (lf 14832804045) (lf 14832804045)) (lf 3506553)) (node (node (lf 1286173) (lf 10805428236) (lf 1286173) (lf 1286173)) (node (lf 8523341855) (lf 91266713174028) (lf 8523341855) (lf 8523341855)) (node (lf 2056427) (lf 9076689890457726533674) (lf 2056427) (lf 2056427)) (lf 6198817661073102192664)) (node (node (lf 10920724719606218129416) (lf 84664811528218) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 15705260236) (lf 945833994456023054) (lf 15705260236) (lf 15705260236)) (lf 136905775538391) (lf 9371864809538799108124)) (node (node (lf 1466419) (lf 1107978977626996778) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 7305658333195195957270) (lf 135804250415303) (lf 135804250415303)) (lf 1153061709118423230) (lf 9298140892434703007788))) (node (node (node (lf 46181367611413) (lf 9372081008709192351820) (lf 46181367611413) (lf 46181367611413)) (node (lf 67623924949035) (lf 93465736462344) (lf 67623924949035) (lf 67623924949035)) (node (lf 14967038159) (lf 97863783039012) (lf 14967038159) (lf 14967038159)) (lf 6346364587667236257808)) (node (node (lf 34636696870927) (lf 1157522970298957838) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564849) (lf 115455969345548) (lf 1564849) (lf 1564849)) (node (lf 69276749652046) (lf 9002902918560800620594) (lf 69276749652046) (lf 69276749652046)) (lf 9371909843336049639448)) (node (node (lf 59926403964965) (lf 1157560354500165658) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966972559) (lf 84669777526804) (lf 14966972559) (lf 14966972559)) (lf 2039929) (lf 6715398556030482104350)) (node (node (lf 31339638579221) (lf 1157562555134066738) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061472918) (lf 1125982378402873366) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3440913) (lf 9297996778346138517550))) (node (node (node (lf 117658348617879) (lf 9372063014101892137072) (lf 117658348617879) (lf 117658348617879)) (node (lf 138001260109979) (lf 78067741605900) (lf 138001260109979) (lf 138001260109979)) (node (lf 1810649) (lf 7382859812) (lf 1810649) (lf 1810649)) (lf 6862900443329807499280)) (node (node (lf 8191210140627843072142) (lf 141298384551956) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1745097) (lf 6272586617472006963214) (lf 1745097) (lf 1745097)) (node (lf 16846315699) (lf 115456103776338) (lf 16846315699) (lf 16846315699)) (lf 9297870667660967264284)) (node (node (lf 34637770711055) (lf 141303753916452) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728595) (lf 1098971775351734292) (lf 1728595) (lf 1728595)) (lf 69827243499579) (lf 8043681222930297585694)) (node (node (lf 65424767508503) (lf 1157559258746617938) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564368537) (lf 9224119719063502241818) (lf 14564368537) (lf 14564368537)) (lf 3359031) (lf 9372080992216517935150))))) (node (node (node (node (node (lf 40134926016521) (lf 9372026952319524274228) (lf 40134926016521) (lf 40134926016521)) (node (lf 65425170161687) (lf 17247879276) (lf 65425170161687) (lf 65425170161687)) (node (lf 67626206978131) (lf 9076563780872066908186) (lf 67626206978131) (lf 67626206978131)) (lf 3408193)) (node (node (lf 13745439023113) (lf 137449759055994) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150619963546) (lf 78072573444108) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777825) (lf 135247849963556) (lf 1777825) (lf 1777825)) (lf 6420223621556246741008)) (node (node (lf 270353) (lf 10805411860) (lf 270353) (lf 270353)) (node (lf 5771952199) (lf 9002704740385986658318) (lf 5771952199) (lf 5771952199)) (node (lf 68727597867093) (lf 1126015363751723090) (lf 68727597867093) (lf 68727597867093)) (lf 8043537106642709839900)) (node (node (lf 105015105904807) (lf 765703206922960934) (lf 105015105904807) (lf 105015105904807)) (node (lf 120410953392339) (lf 1107983372787269652) (lf 120410953392339) (lf 120410953392339)) (lf 140204713140467) (lf 8855419026968287068190))) (node (node (node (lf 43433863667727) (lf 9298276005921082507318) (lf 43433863667727) (lf 43433863667727)) (node (lf 7010591510958326464662) (lf 2416017416) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 84669778198554) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3539297)) (node (node (lf 31887850700827) (lf 88520752545804) (lf 31887850700827) (lf 31887850700827)) (node (lf 16980091061) (lf 1125984577425457164) (lf 16980091061) (lf 16980091061)) (node (lf 15503777959) (lf 91266847965222) (lf 15503777959) (lf 15503777959)) (lf 9371864802941729341456)) (node (node (lf 127005875314855) (lf 891801246972297238) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027399367) (lf 9002776797980024717326) (lf 14027399367) (lf 14027399367)) (lf 1135043461982617780) (lf 8043600157037493141532)) (node (node (lf 7583703057) (lf 1157562554328760358) (lf 7583703057) (lf 7583703057)) (node (lf 1098999269854716114) (lf 693636813235109910) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1153060609606779068) (lf 9371765739143089799212))) (node (node (node (lf 82209907429036952849072136) (lf 9371927876426256826426) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622745) (lf 108856349065224) (lf 12416622745) (lf 12416622745)) (node (lf 16980353181) (lf 1125991174495322148) (lf 16980353181) (lf 16980353181)) (lf 3506557)) (node (node (lf 51129237069837) (lf 137449758998540) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819292335) (lf 93465736462348) (lf 12819292335) (lf 12819292335)) (node (lf 7584194605) (lf 93465871220778) (lf 7584194605) (lf 7584194605)) (lf 8043492068447412797464)) (node (node (lf 31888924573739) (lf 765700457674129434) (lf 31888924573739) (lf 31888924573739)) (node (lf 1695823) (lf 1125977980356362254) (lf 1695823) (lf 1695823)) (lf 135805995245751) (lf 9150566931048665137180)) (node (node (lf 3892756531) (lf 945853789087875122) (lf 3892756531) (lf 3892756531)) (node (lf 122609976631447) (lf 765694407273168918) (lf 122609976631447) (lf 122609976631447)) (lf 1056889) (lf 6863008546213539004462))) (node (node (node (lf 47830836387863) (lf 9372062995410194464846) (lf 47830836387863) (lf 47830836387863)) (node (lf 103916399648939) (lf 1107983372787269640) (lf 103916399648939) (lf 103916399648939)) (node (lf 17114587295) (lf 945864778902454308) (lf 17114587295) (lf 17114587295)) (lf 5829873768000938803216)) (node (node (lf 86441664369572614550765582) (lf 88520216379406) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548449) (lf 135247849947148) (lf 1548449) (lf 1548449)) (node (lf 13577380161132323012656) (lf 1107983372787744818) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 6641539521041959993372)) (node (node (lf 11812577450) (lf 141298653020196) (lf 11812577450) (lf 11812577450)) (node (lf 5436416017) (lf 115454224138260) (lf 5436416017) (lf 5436416017)) (lf 16712130805) (lf 7896026205547059920926)) (node (node (lf 64324987297813) (lf 141300532625478) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901717) (lf 801725399423025178) (lf 8120901717) (lf 8120901717)) (lf 3408153) (lf 8855364992568851546158)))) (node (node (node (node (lf 24740957921293) (lf 8855274924974350483510) (lf 24740957921293) (lf 24740957921293)) (node (lf 101717107957927) (lf 137449758998636) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853203) (lf 801725403449671706) (lf 14832853203) (lf 14832853203)) (lf 3522881)) (node (node (lf 84628054252200188107194376) (lf 88520752545800) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094124077) (lf 693636807732150284) (lf 4094124077) (lf 4094124077)) (node (lf 1925351) (lf 1126035154961088548) (lf 1925351) (lf 1925351)) (lf 6420241635954756255760)) (node (node (lf 1319057) (lf 141303619682324) (lf 1319057) (lf 1319057)) (node (lf 127008023060679) (lf 891790796242845710) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389566517) (lf 137447141654636) (lf 8389566517) (lf 8389566517)) (lf 7379472334386467536924)) (node (node (lf 7010555477762724118670) (lf 891803996489564198) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 133055538430163) (lf 115455969345556) (lf 133055538430163) (lf 133055538430163)) (lf 9372081034555501134010) (lf 9372026940224896368670))) (node (node (node (lf 42884040736783) (lf 9150503897146556252218) (lf 42884040736783) (lf 42884040736783)) (node (lf 3825655849) (lf 765690004797243400) (lf 3825655849) (lf 3825655849)) (node (lf 8389369941) (lf 1098962979259269146) (lf 8389369941) (lf 8389369941)) (lf 3482023)) (node (node (lf 102815008792731) (lf 93469293232140) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341815) (lf 108856349065228) (lf 4228341815) (lf 4228341815)) (node (lf 16174882985) (lf 7748434245155675324458) (lf 16174882985) (lf 16174882985)) (lf 5829873772398985314328)) (node (node (lf 126456052383911) (lf 88520753266710) (lf 126456052383911) (lf 126456052383911)) (node (lf 14698537165) (lf 801718806379905038) (lf 14698537165) (lf 14698537165)) (lf 66528440148023) (lf 7896044218846057807900)) (node (node (lf 16174686383) (lf 1157533967294447658) (lf 16174686383) (lf 16174686383)) (node (lf 65426781003847) (lf 891795194289356822) (lf 65426781003847) (lf 65426781003847)) (lf 69827243663455) (lf 9297996777246626889772))) (node (node (node (lf 936845490254913678) (lf 9372062984415078187066) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 16711622809) (lf 134148203511816) (lf 16711622809) (lf 16711622809)) (node (lf 6376087583) (lf 93465736462372) (lf 6376087583) (lf 6376087583)) (lf 3441023)) (node (node (lf 990895282853224602) (lf 1157509776159227918) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 17114325167) (lf 945853783786012684) (lf 17114325167) (lf 17114325167)) (node (lf 8389500973) (lf 1098971775352291370) (lf 8389500973) (lf 8389500973)) (lf 9150359763266782461976)) (node (node (lf 102816082665643) (lf 891801247240732698) (lf 102816082665643) (lf 102816082665643)) (node (lf 61028197523471) (lf 765694402843820052) (lf 61028197523471) (lf 61028197523471)) (lf 135805189939383) (lf 9372080982320913285148)) (node (node (lf 102266796671155) (lf 97867340300338) (lf 102266796671155) (lf 102266796671155)) (node (lf 135804653068487) (lf 891795196839772182) (lf 135804653068487) (lf 135804653068487)) (lf 2105593) (lf 9371765740242601426990))) (node (node (node (lf 47281013456919) (lf 9372081013107238862932) (lf 47281013456919) (lf 47281013456919)) (node (lf 105015911276715) (lf 1108000964973576200) (lf 105015911276715) (lf 105015911276715)) (node (lf 729121) (lf 1107994367903711268) (lf 729121) (lf 729121)) (lf 6862891436130552741904)) (node (node (lf 105014032031887) (lf 1107974028549603342) (lf 105014032031887) (lf 105014032031887)) (node (lf 2105529) (lf 1126034055449444364) (lf 2105529) (lf 2105529)) (node (lf 16846332147) (lf 945864780647383110) (lf 16846332147) (lf 16846332147)) (lf 7526983236581629083676)) (node (node (lf 1433647) (lf 7382269985) (lf 1433647) (lf 1433647)) (node (lf 16174948559) (lf 135247849357332) (lf 16174948559) (lf 16174948559)) (lf 16712114393) (lf 7822257243650597011486)) (node (node (lf 1098981675520925874) (lf 1126008769299300422) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8120901657) (lf 84669777608730) (lf 8120901657) (lf 8120901657)) (lf 3375389) (lf 8855401021365870575662)))) (node (node (node (node (lf 24191134990349) (lf 9150512902146787754038) (lf 24191134990349) (lf 24191134990349)) (node (lf 135802102669463) (lf 141304022384750) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832853147) (lf 891797395997245466) (lf 14832853147) (lf 14832853147)) (lf 3391829)) (node (node (lf 972878685320454294) (lf 97867339808776) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094009373) (lf 82470754238476) (lf 4094009373) (lf 4094009373)) (node (lf 958573) (lf 9002812839971183280166) (lf 958573) (lf 958573)) (lf 6715398548333900709904)) (node (node (lf 28590255439909) (lf 725164212468531222) (lf 28590255439909) (lf 28590255439909)) (node (lf 126458200129735) (lf 1098956382188896270) (lf 126458200129735) (lf 126458200129735)) (node (lf 139104933028053) (lf 1126034055449444462) (lf 139104933028053) (lf 139104933028053)) (lf 9371720694350722990108)) (node (node (lf 855780697969049742) (lf 91270270517286) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 64327135158293) (lf 134148204101652) (lf 64327135158293) (lf 64327135158293)) (lf 9372076526007534436538) (lf 9371864816135868874792))) (node (node (node (lf 113260302041231) (lf 8043735281518988918842) (lf 113260302041231) (lf 113260302041231)) (node (lf 8120639541) (lf 82465788182536) (lf 8120639541) (lf 8120639541)) (node (lf 14832853197) (lf 765703198936973348) (lf 14832853197) (lf 14832853197)) (lf 3408249)) (node (node (lf 981886983952629915) (lf 141301337702412) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228309023) (lf 134148203511820) (lf 4228309023) (lf 4228309023)) (node (lf 131956832010408) (lf 9076599818465178959914) (lf 131956832010408) (lf 131956832010408)) (lf 6862891440528599253016)) (node (node (lf 26940786663433) (lf 1157560354231730198) (lf 26940786663433) (lf 26940786663433)) (node (lf 128657491869900) (lf 891790798793261070) (lf 128657491869900) (lf 128657491869900)) (lf 65978684325942) (lf 9297996768450533867548)) (node (node (lf 11879653521) (lf 93469293789226) (lf 11879653521) (lf 11879653521)) (node (lf 119311441748167) (lf 1098960780235407382) (lf 119311441748167) (lf 119311441748167)) (lf 1153061709118619870) (lf 9371873825534146887724))) (node (node (node (lf 46731190542357) (lf 9298140910026889052236) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576115755) (lf 801734195516096520) (lf 34638576115755) (lf 34638576115755)) (node (lf 14967070927) (lf 1125993373518610468) (lf 14967070927) (lf 14967070927)) (lf 5756068777307456864272)) (node (node (lf 17044242358287) (lf 765700456868823054) (lf 17044242358287) (lf 17044242358287)) (node (lf 96718788214909369626001440) (lf 1125997771565187084) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 69826572574767) (lf 9224471008630530801706) (lf 69826572574767) (lf 69826572574767)) (lf 9371765728147973521432)) (node (node (lf 128655344124075) (lf 141297579835418) (lf 128655344124075) (lf 128655344124075)) (node (lf 114912858267791) (lf 1125982378402168852) (lf 114912858267791) (lf 114912858267791)) (lf 9150697582724241866934) (lf 7379472335485979164702)) (node (node (lf 133053390700723) (lf 1107983375673507890) (lf 133053390700723) (lf 133053390700723)) (node (lf 8191327264458147414166) (lf 82470754942998) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3482023) (lf 8043618181331607306286))) (node (node (node (lf 118209782161559) (lf 9372026971011221946454) (lf 118209782161559) (lf 118209782161559)) (node (lf 138001528610987) (lf 137447141638152) (lf 138001528610987) (lf 138001528610987)) (node (lf 1827025) (lf 1098993765584617508) (lf 1827025) (lf 1827025)) (lf 9371648630159615164432)) (node (node (lf 8191075032088930599054) (lf 88520752545812) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9445588753034933305504) (lf 675618011847245838) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16577880275) (lf 1126008766681940038) (lf 16577880275) (lf 16577880275)) (lf 8043492070646436053020)) (node (node (lf 61026049810471) (lf 134151224066084) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174948553) (lf 945849385739436052) (lf 16174948553) (lf 16174948553)) (lf 69827377979483) (lf 9150422816960100646942)) (node (node (lf 134153036562613) (lf 115459526344786) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564384921) (lf 7305658335394219212826) (lf 14564384921) (lf 14564384921)) (lf 3522847) (lf 9372026949020989390894)))) (node (node (node (node (lf 1171471) (lf 9298122883533751631926) (lf 1171471) (lf 1171471)) (node (lf 135801968418967) (lf 1126035157578367094) (lf 135801968418967) (lf 135801968418967)) (node (lf 16846119123) (lf 945840591525789722) (lf 16846119123) (lf 16846119123)) (lf 3440993)) (node (node (lf 32437673631771) (lf 10805428232) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107357) (lf 801725399422943244) (lf 12685107357) (lf 12685107357)) (node (lf 1892551) (lf 9076689888258703278118) (lf 1892551) (lf 1892551)) (lf 7896026197850478526480)) (node (node (lf 3087335463) (lf 765700457405693974) (lf 3087335463) (lf 3087335463)) (node (lf 48933166964745) (lf 6567806580245934718990) (lf 48933166964745) (lf 48933166964745)) (lf 1135043461982863572) (lf 6862999529118679597084)) (node (node (lf 3288702993) (lf 1157559255793827878) (lf 3288702993) (lf 3288702993)) (node (lf 134705007206611) (lf 135247849963540) (lf 134705007206611) (lf 134705007206611)) (lf 68727329366077) (lf 8855220876281263800364))) (node (node (node (lf 9346855575561) (lf 9371909862027747311674) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639145) (lf 84669643309064) (lf 12416639145) (lf 12416639145)) (node (lf 16980353237) (lf 91266713174052) (lf 16980353237) (lf 16980353237)) (lf 3539321)) (node (node (lf 15944730714125) (lf 17247879180) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325111) (lf 1125991174495322124) (lf 12819325111) (lf 12819325111)) (node (lf 16846250155) (lf 945849387484594218) (lf 16846250155) (lf 16846250155)) (lf 6641539518842936737816)) (node (node (lf 11879653543) (lf 88521021095962) (lf 11879653543) (lf 11879653543)) (node (lf 15705260238) (lf 9076743918260092289038) (lf 15705260238) (lf 15705260238)) (lf 140204444672215) (lf 8043735265026314502172)) (node (node (lf 32439284441139) (lf 1157560355573907498) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311441649815) (lf 7748380190965030502422) (lf 119311441649815) (lf 119311441649815)) (lf 1153061708849987774) (lf 9371927868729675431980))) (node (node (node (lf 46182978224149) (lf 8855401038958056620110) (lf 46182978224149) (lf 46182978224149)) (node (lf 67623924949019) (lf 1098971775351734280) (lf 67623924949019) (lf 67623924949019)) (node (lf 17114587351) (lf 97863917256740) (lf 17114587351) (lf 17114587351)) (lf 6420151563962208682000)) (node (node (lf 52228882915343) (lf 891801246435426318) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564833) (lf 115456103563276) (lf 1564833) (lf 1564833)) (node (lf 69276749652014) (lf 945853785531105330) (lf 69276749652014) (lf 69276749652014)) (lf 9372026936926361485336)) (node (node (lf 59926403964941) (lf 1157562553523453978) (lf 59926403964941) (lf 59926403964941)) (node (lf 999913480378695822) (lf 91262015537172) (lf 999913480378695822) (lf 999913480378695822)) (lf 13872528070710259515448) (lf 6862972508620426952734)) (node (node (lf 33538661834789) (lf 945864784204152902) (lf 33538661834789) (lf 33538661834789)) (node (lf 9076798001593970114710) (lf 1107967979624972310) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3457297) (lf 9371783754641110941742))) (node (node (node (lf 963870386419859607) (lf 9372081028500401651824) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 138001260044443) (lf 765690004797243404) (lf 138001260044443) (lf 138001260044443)) (node (lf 2105565) (lf 134148204101668) (lf 2105565) (lf 2105565)) (lf 7526983229984559317008)) (node (node (lf 1318945) (lf 93469293232148) (lf 1318945) (lf 1318945)) (node (lf 1745101) (lf 6567734522651896659982) (lf 1745101) (lf 1745101)) (node (lf 16309182643) (lf 1098993765584830546) (lf 16309182643) (lf 16309182643)) (lf 9371657643955939688476)) (node (node (lf 61026049777679) (lf 137447141048353) (lf 61026049777679) (lf 61026049777679)) (node (lf 50033618231379) (lf 1107978974740693012) (lf 50033618231379) (lf 50033618231379)) (lf 69277555056730) (lf 7600977379558972555294)) (node (node (lf 34638307680295) (lf 1108000967859552338) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885001) (lf 7305676349792728727578) (lf 16711885001) (lf 16711885001)) (lf 3506487) (lf 9371765743541136310324))))) (node (node (node (node (node (lf 40134926082057) (lf 9372080995515052818484) (lf 40134926082057) (lf 40134926082057)) (node (lf 65424633159703) (lf 141303619682412) (lf 65424633159703) (lf 65424633159703)) (node (lf 67626341195859) (lf 7305712378589747757082) (lf 67626341195859) (lf 67626341195859)) (lf 3440961)) (node (node (lf 31337759285257) (lf 17247076360) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224218816401005428890) (lf 78072707661836) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2105553) (lf 137447141654564) (lf 2105553) (lf 2105553)) (lf 6862945479326081286160)) (node (node (lf 1319071) (lf 10805428244) (lf 1319071) (lf 1319071)) (node (lf 5772001351) (lf 747675606019506190) (lf 5772001351) (lf 5772001351)) (node (lf 68727597867061) (lf 9076897078030818508882) (lf 68727597867061) (lf 68727597867061)) (lf 9371702679952213475356)) (node (node (lf 96218744414351) (lf 1157518573862993958) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605361377491) (lf 1125997771565187092) (lf 133605361377491) (lf 133605361377491)) (lf 140204713140459) (lf 9150566932148176764958))) (node (node (node (lf 25290780835855) (lf 9372062982216054931510) (lf 25290780835855) (lf 25290780835855)) (node (lf 9076653869361651925158) (lf 115454223941640) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869909) (lf 1098962979259252762) (lf 6241869909) (lf 6241869909)) (lf 3375473)) (node (node (lf 49480036745243) (lf 141297310679052) (lf 49480036745243) (lf 49480036745243)) (node (lf 12684992669) (lf 91262015537164) (lf 12684992669) (lf 12684992669)) (node (lf 15503794345) (lf 1098969576329019430) (lf 15503794345) (lf 15503794345)) (lf 9372026932528314974224)) (node (node (lf 127005875364007) (lf 945844442500841494) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564270279) (lf 9076563774274997141518) (lf 14564270279) (lf 14564270279)) (lf 2023543) (lf 9371765730346996776988)) (node (node (lf 11879702701) (lf 801734202965245994) (lf 11879702701) (lf 11879702701)) (node (lf 1761367) (lf 747680004066017302) (lf 1761367) (lf 1761367)) (lf 1153060609204125884) (lf 7379535393577343860780))) (node (node (node (lf 82209907429036952849055752) (lf 9150666026733141884986) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622837) (lf 115454224138248) (lf 16711622837) (lf 16711622837)) (node (lf 6376087639) (lf 801734195516096548) (lf 6376087639) (lf 6376087639)) (lf 3539325)) (node (node (lf 85837127663781805736280084) (lf 88520215658510) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819292319) (lf 1098971775351734284) (lf 12819292319) (lf 12819292319)) (node (lf 68727060930637) (lf 1098971775352274986) (lf 68727060930637) (lf 68727060930637)) (lf 6420223625954293252120)) (node (node (lf 3087368235) (lf 1157518573057687578) (lf 3087368235) (lf 3087368235)) (node (lf 61028331806791) (lf 1098956382189502478) (lf 61028331806791) (lf 61028331806791)) (lf 140204310323415) (lf 9298140883638609985564)) (node (node (lf 102816619602099) (lf 1157540564901183538) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804116164807) (lf 9002776802378071228438) (lf 135804116164807) (lf 135804116164807)) (lf 1056881) (lf 7600878309163263246382))) (node (node (node (lf 47832447000599) (lf 9372081009808703979598) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916399648923) (lf 1125997771565187080) (lf 103916399648923) (lf 103916399648923)) (node (lf 778329) (lf 108858899480612) (lf 778329) (lf 778329)) (lf 6198808649475800924176)) (node (node (lf 87421577519247) (lf 141296774512654) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105533) (lf 137447141638156) (lf 2105533) (lf 2105533)) (node (lf 13577380161132188794928) (lf 1125997771565662258) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 6715326497336932417564)) (node (node (lf 103365905588394) (lf 97867339808804) (lf 103365905588394) (lf 103365905588394)) (node (lf 7583965201) (lf 7248052244) (lf 7583965201) (lf 7583965201)) (lf 136905775554777) (lf 8043600158137004769310)) (node (node (lf 134702591025331) (lf 1157559257941311558) (lf 134702591025331) (lf 134702591025331)) (node (lf 5973385241) (lf 891797393312612378) (lf 5973385241) (lf 5973385241)) (lf 3424537) (lf 9150512897748741242926)))) (node (node (node (node (lf 42333143965709) (lf 9297996782744185028662) (lf 42333143965709) (lf 42333143965709)) (node (lf 101717107957911) (lf 141304022384748) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139091) (lf 9002812833374113513498) (lf 138003542139091) (lf 138003542139091)) (lf 3547567)) (node (node (lf 119309428007063) (lf 88521021014024) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094124061) (lf 82465788182540) (lf 4094124061) (lf 4094124061)) (node (lf 1990887) (lf 765703203366191142) (lf 1990887) (lf 1990887)) (lf 7600833256674315042832)) (node (node (lf 3020234789) (lf 135250735710228) (lf 3020234789) (lf 3020234789)) (node (lf 1035945575865450695) (lf 945833992576598030) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 68727329169461) (lf 1108019656671527020) (lf 68727329169461) (lf 68727329169461)) (lf 8043555121041219354652)) (node (node (lf 855780697969082534) (lf 1157533967026012198) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 133055538446547) (lf 115456103563284) (lf 133055538446547) (lf 133055538446547)) (lf 9372081034555501002938) (lf 7379481348182792060968))) (node (node (node (lf 113811198713999) (lf 9298077849736501100602) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825655833) (lf 78072707661832) (lf 3825655833) (lf 3825655833)) (node (lf 6241820701) (lf 1107970178648227866) (lf 6241820701) (lf 6241820701)) (lf 3506545)) (node (node (lf 120409073901723) (lf 97867339808780) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341807) (lf 115454224138252) (lf 4228341807) (lf 4228341807)) (node (lf 16711753897) (lf 801734199408476202) (lf 16711753897) (lf 16711753897)) (lf 6198808653873847435288)) (node (node (lf 126456052433063) (lf 141297311399958) (lf 126456052433063) (lf 126456052433063)) (node (lf 15772278989) (lf 9002812826777043746830) (lf 15772278989) (lf 15772278989)) (lf 69826975031351) (lf 8043618171436002656284)) (node (node (lf 11879686313) (lf 945849391041364010) (lf 11879686313) (lf 11879686313)) (node (lf 47834326425623) (lf 945838390623109142) (lf 47834326425623) (lf 47834326425623)) (lf 69827243663423) (lf 8043699245025388494892))) (node (node (node (lf 936845490254913678) (lf 9372026963314640552008) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1531963) (lf 135247849357320) (lf 1531963) (lf 1531963)) (node (lf 8523604055) (lf 93465870680100) (lf 8523604055) (lf 8523604055)) (lf 3473791)) (node (node (lf 990895282853224602) (lf 88520215789582) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 17114325151) (lf 97863783038988) (lf 17114325151) (lf 17114325151)) (node (lf 7315497005) (lf 1107978974741250090) (lf 7315497005) (lf 7315497005)) (lf 9371720692151699734552)) (node (node (lf 102266259734699) (lf 945844442769276954) (lf 102266259734699) (lf 102266259734699)) (node (lf 12322920488879407095822) (lf 801723200399654932) (lf 12322920488879407095822) (lf 12322920488879407095822)) (lf 9372063017957968363734) (lf 6862945487022662680606)) (node (node (lf 1089973376620331187) (lf 141299190448178) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 122609976533143) (lf 9002902903167637831702) (lf 122609976533143) (lf 122609976533143)) (lf 2105585) (lf 7527109347266800336942))) (node (node (node (lf 47282624069655) (lf 9298140915524447191126) (lf 47282624069655) (lf 47282624069655)) (node (lf 105015911276699) (lf 7382859784) (lf 105015911276699) (lf 105015911276699)) (node (lf 106390194915959185433296928) (lf 1126008766681628708) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 7379400270195359711248)) (node (node (lf 122606218076303) (lf 1157560353694859278) (lf 122606218076303) (lf 122606218076303)) (node (lf 1450145) (lf 78067741655054) (lf 1450145) (lf 1450145)) (node (lf 16443662547) (lf 108859034009670) (lf 16443662547) (lf 16443662547)) (lf 7600770212876601507868)) (node (node (lf 26941189349415) (lf 10805428260) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027432137) (lf 137447141048340) (lf 14027432137) (lf 14027432137)) (lf 136905641107641) (lf 7896044219945569435678)) (node (node (lf 1098981675520925874) (lf 1157562556476244038) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14564384981) (lf 1098962979258662938) (lf 14564384981) (lf 14564384981)) (lf 3359007) (lf 9150548926545760272430)))) (node (node (node (node (lf 41783321034765) (lf 9371900852629469298742) (lf 41783321034765) (lf 41783321034765)) (node (lf 105015642841255) (lf 1157560360539963508) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967070931) (lf 9002902905366661087258) (lf 14967070931) (lf 14967070931)) (lf 3391835)) (node (node (lf 972878685320454294) (lf 108862456250376) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8389107741) (lf 1125982378402168844) (lf 8389107741) (lf 8389107741)) (node (lf 892965) (lf 9224173768856100552742) (lf 892965) (lf 892965)) (lf 7379481334988652527632)) (node (node (lf 1368103) (lf 88520752660502) (lf 1368103) (lf 1368103)) (node (lf 126458200178887) (lf 1107963581577854990) (lf 126458200178887) (lf 126458200178887)) (lf 139104933028021) (lf 6862972507520915324956)) (node (node (lf 855780147877691534) (lf 141298385125414) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544308438262711230484) (lf 135247849947156) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 2072701) (lf 6641611587432091074604))) (node (node (node (lf 113261375783055) (lf 9371900854828492554298) (lf 113261375783055) (lf 113261375783055)) (node (lf 3825541145) (lf 1107967979624251400) (lf 3825541145) (lf 3825541145)) (node (lf 16980353243) (lf 801731996492808228) (lf 16980353243) (lf 16980353243)) (lf 3424633)) (node (node (lf 119859250954395) (lf 10805411852) (lf 119859250954395) (lf 119859250954395)) (node (lf 8523341879) (lf 135247849357324) (lf 8523341879) (lf 8523341879)) (node (lf 136354878521512) (lf 891806191956049962) (lf 136354878521512) (lf 136354878521512)) (lf 8043483061248158040088)) (node (node (lf 31338833174537) (lf 1125988427595989014) (lf 31338833174537) (lf 31338833174537)) (node (lf 14631420108) (lf 9002902898769591320590) (lf 14631420108) (lf 14631420108)) (lf 69277219209270) (lf 9371783744745506291740)) (node (node (lf 16174686377) (lf 141298653577258) (lf 16174686377) (lf 16174686377)) (node (lf 135804250415315) (lf 1107967979624366102) (lf 135804250415315) (lf 135804250415315)) (lf 1153061709118619838) (lf 9371909854331165917228))) (node (node (node (lf 46732801155093) (lf 9372026965513663807564) (lf 46732801155093) (lf 46732801155093)) (node (lf 67624193450027) (lf 891806189405683720) (lf 67624193450027) (lf 67624193450027)) (node (lf 17114587355) (lf 891810587452260388) (lf 17114587355) (lf 17114587355)) (lf 5829855753602429288464)) (node (node (lf 34636696870935) (lf 1157518572252381198) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564861) (lf 108858899480588) (lf 1564861) (lf 1564861)) (node (lf 62129856700463) (lf 9224480015829785559082) (lf 62129856700463) (lf 62129856700463)) (lf 8043618169236979400728)) (node (node (lf 1417261) (lf 1098966830100152346) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 84664811470868) (lf 14966972615) (lf 14966972615)) (lf 9372063017957162926262) (lf 7895981169550786134046)) (node (node (lf 1482805) (lf 1157560356110778418) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 1098960780235997206) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3514795) (lf 8855274920576303972398))) (node (node (node (lf 118209782210711) (lf 9298239996915272777818) (lf 118209782210711) (lf 118209782210711)) (node (lf 102816351084699) (lf 135247849963528) (lf 102816351084699) (lf 102816351084699)) (node (lf 2105567) (lf 1108000964973576228) (lf 2105567) (lf 2105567)) (lf 6198817656675055681552)) (node (node (lf 8191210140627843104918) (lf 88521021014036) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14295867593) (lf 675618016679084046) (lf 14295867593) (lf 14295867593)) (node (lf 16577880243) (lf 1126008766681956422) (lf 16577880243) (lf 16577880243)) (lf 8855148809891132719132)) (node (node (lf 61027123585067) (lf 141303619682340) (lf 61027123585067) (lf 61027123585067)) (node (lf 14027399313) (lf 93465736462356) (lf 14027399313) (lf 14027399313)) (lf 69827377979451) (lf 9297996769550045495326)) (node (node (lf 1499191) (lf 141301337931858) (lf 1499191) (lf 1499191)) (node (lf 14564368585) (lf 747682207786909722) (lf 14564368585) (lf 14564368585)) (lf 3375401) (lf 9298276001523035996206)))) (node (node (node (node (lf 25840603766799) (lf 9150666024534118629430) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015642742935) (lf 1157562559697469558) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698569883) (lf 9002956948562189631514) (lf 14698569883) (lf 14698569883)) (lf 3473761)) (node (node (lf 50029859676187) (lf 135250735710216) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091067) (lf 891797393312530444) (lf 16980091067) (lf 16980091067)) (node (lf 1892519) (lf 9224263840848648126502) (lf 1892519) (lf 1892519)) (lf 9371765723749927010320)) (node (node (lf 3624206375) (lf 1157518572789252118) (lf 3624206375) (lf 3624206375)) (node (lf 14027399367) (lf 7305676343195658960910) (lf 14027399367) (lf 14027399367)) (lf 1135043461982863540) (lf 8043591149838238384156)) (node (node (lf 7583703085) (lf 1107976778603741222) (lf 7583703085) (lf 7583703085)) (node (lf 16443416787) (lf 1108019656671526932) (lf 16443416787) (lf 16443416787)) (lf 114852675792889672658288700) (lf 9371729710346070769708))) (node (node (node (lf 26939175854093) (lf 8855419042361449857082) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416639129) (lf 91262015537160) (lf 12416639129) (lf 12416639129)) (node (lf 14832803997) (lf 91266847391780) (lf 14832803997) (lf 14832803997)) (lf 3391869)) (node (node (lf 33537051025429) (lf 134151224066060) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819325103) (lf 801734195516096524) (lf 12819325103) (lf 12819325103)) (node (lf 1925291) (lf 945849387618811946) (lf 1925291) (lf 1925291)) (lf 6862900447727854010392)) (node (node (lf 12416524455) (lf 84671052677146) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 78072708431886) (lf 1679437) (lf 1679437)) (lf 140204444672183) (lf 9298122869240100470812)) (node (node (lf 31889461510195) (lf 1157562554597195818) (lf 31889461510195) (lf 31889461510195)) (node (lf 135804250415255) (lf 747680008763654166) (lf 135804250415255) (lf 135804250415255)) (lf 2105473) (lf 9372026947921477763116))) (node (node (node (lf 46182978256917) (lf 9371909873022863589454) (lf 46182978256917) (lf 46182978256917)) (node (lf 67623924883483) (lf 1107978974740693000) (lf 67623924883483) (lf 67623924883483)) (node (lf 14967038111) (lf 1098976173398310948) (lf 14967038111) (lf 14967038111)) (lf 6862873421732043227152)) (node (node (lf 52231030431771) (lf 1157533965415399438) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105535) (lf 1108000964973576204) (lf 2105535) (lf 2105535)) (node (lf 61580100878382) (lf 945853785665323058) (lf 61580100878382) (lf 61580100878382)) (lf 9372080980121890029592)) (node (node (lf 59926403915789) (lf 91270269943844) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465225) (lf 93461307228180) (lf 5436465225) (lf 5436465225)) (lf 113643749955258445950812216) (lf 8043564129339985739806)) (node (node (lf 29140480991253) (lf 108862456561734) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901719) (lf 9224470997635414523926) (lf 8120901719) (lf 8120901719)) (lf 3490065) (lf 9298077843139431333934))) (node (node (node (lf 117659959230615) (lf 9372081032898448162936) (lf 117659959230615) (lf 117659959230615)) (node (lf 7010609527555859234970) (lf 801718802353078284) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810593) (lf 135247849947172) (lf 1810593) (lf 1810593)) (lf 7895918111459421437968)) (node (node (lf 270367) (lf 97867339808788) (lf 270367) (lf 270367)) (node (lf 14228750536) (lf 7305604285601620901902) (lf 14228750536) (lf 14228750536)) (node (lf 9224480056519836713138) (lf 1108000964973789266) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 6346436651858344083484)) (node (node (lf 97318524510375) (lf 137449758998564) (lf 97318524510375) (lf 97318524510375)) (node (lf 5772050515) (lf 891810587452260372) (lf 5772050515) (lf 5772050515)) (lf 69277555056698) (lf 7896134291938117009438)) (node (node (lf 30239992635415) (lf 1157560358258262098) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564270233) (lf 7748398207562563272730) (lf 14564270233) (lf 14564270233)) (lf 3359035) (lf 8043618184630142189620))))))
set_option maxRecDepth 524288 in
private def p23035 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21ec31a803f100a010436e83ed047216fc17682e703ea14042b1404189060bcc1768098807f18142f885e50b9617242e7887d052e04042e6887b0b7e121c17982f1046a205c36e87fd08ce0f7c43a809500e601d43c683e9056a0b54072801d009a1a9c02085cf0b92120c17682d3007e03943c68073012d01062e485cf0b9a21ec3fe83df10ea119c2f288170dba08d430285f10b9621f414b81010b7e229c03980750f1a0fa415a82d501ca010444347fd8b92173c2e6887b046a172c43e85070ff9205e11a810107da014c04448138b9a1724251821b09ee15422f3c6390bcd204630382d48f4b17443d247c38b9e173424e8d408f63040c04680470f2b179c31c85da8c9705e44cd45fb8c9617ea04ac2f305da120c04a45e98c4617a230ec98f135a05d44f245dd8bce18e430e45d58baa17722f7c64b0bdd13461d3837e8997173c2e585c909a2132c43e46d980a21a9a265c4cb0f8513462e785c909a11a964eb8d3b1341134626384d10f7d02b62e485cb10b6173c42b82f105ce02b40b587b10992226a2f0c5d90bc102b617682f10b921b643ca81410b96216c2e78857090e11f417982e702d601443d886a50992360c45c800d007a1cec47380cf030e053c05680328db31724243848305e60bc417680510db21a923fec5bf0f4b18d42b147278b9617244e5898b0b32276c2c6827d037d1b6600080990db11b560dd82ed05be127c24d899d142e18ae113862984020fa22e9c5d50c5510b628081f487d3279c1f485c90b9e208c2e688270b9620a417682e70f4a1324503850703ea1ff21f4c5c90b9e208c2e68827085a20441f483630b9620a42df848305e60bb428086d50f4a067c26484e70c52174c31b8a1b0ac51b562e685cf085a12c424f84b90d3f0bb46b845258b9a172c17682e70a4a147427881ea885b17242168813090e0bcc17880510e4e1a7a216c5c90b9620a46c485cd104e16fc241847d05e60bb417382f7102e14141f2842d0ac618d42e88615072e026436a80551b091c9e2e485cf1046172c41484c71172003c6c087269b1317242e6882709060bcc1768a1b8472286a6c3c1a506ce139a6c2c0d10e4d18fe320863e9437026436a44a7894e124a2f5c5d90bd5068e0d184e69373286c4dc825b13a5360e4d988b902b225aa6c0c47d05e60b9c0684d7f84ee07326bec2e705be06fc1414d7b89f609ec0ea4d79936628140ba89969aef039c0594d7586460c4a6b9c1ff024135c60d781409ac711bc6b1861c9abf11bc6af8396921711bc2d986490c3122fe2768492916f22dc24a88be920b241424a890a9adf181416a4d6d82e604722abc49f025d154e2a9848f0aad35ae27b81d29ad313cc2a74d6784b607126b2c5d90c49358e2b08d618ba618da6afc61b0c43190430a45d78bae188423746498c9619226aec271042e13ec0ea4d5b92fe260c17a4d598216025c24182f49aaf13cc2494d55897a124a6a9c2a103d9354615081af05e90246085809091f723e447d82f49a9f26a44d382f4992b325424a8c929a9b26144c382f49a97127c2494d499916125464040978216025a079c107058203ca6a3c3af0609351625f84929a6b12fc19e4d25897a34922ffc64b0bfd349613c81549a3b0b54315862d0c11219e27a838e8c4f13dc24946118c4e192c308486182e6051a3fdc5cf0b96172443384d510c11fd60ba817d11ad1f862e785cb0b921fec3fa84c70fc1279e17882e702d520960b9814a8a1f0eb418341bf8b96172469281bf0b22162c24784ed09e613e427d8d1d104a143c4e98201142d143e28782011a79209612782df022e0bb41138825038a143a412cd45140d14361918314837f34940df850d092613b427d882492cb13ec249450d9a4a172c2e4848f0b1a1434431c86304f2279c4b284971365279e1278d1a90c725cc24b8a048a1b06fc286882593a6143e24a89ca8a1b123c69a41bf904a100c69285cb0b92143c247858d049e14343fb89fb037e080424d89fe90b302f405441bf891e172c2e6851f03ae06fa3fbc48f0b9a172c1c183810722147424d8a17075a12744f3450d849e100c6a3850d0936127450989e50f830eb41c146a98a0e070a286c1bb05ce0b7c13f824f022e173c2e685cb0b920bc40e1850d0a1221e443f84d509a61fdc431814d032a00bc19687c10d52216400884cb1171351e24d89ff1a6f08040e2450f904a34dc27684f30a1e34726a0c3230961143e6a0850f140e045c0dd82df05da089c6a2ca170b9e17342e5848308ee12c419183d313ce0eb440d84c11039143e6a0811703760b7c17682270806143a6a1c175028d143e2e685cb0382143c1c04d41840234fe50b8d3d892a282a69bcd250925349e0be812080bf02f402f48259a4a13e42e585c90b1a349c13c8d391a6d143e285850f104934ee0ff89349a7334d44bbc495092e25da69bc96b1a6a12645034d358b9a172c17682e703d6147a696c1e10385349e1278d2d136e281469381489a67126c5094d2d849e34b23fcc52f0ff1219629688649a5b346c4d98d2d1a6312544dc4d2d8b9a172c6964d2f892a2842696c39f0a3934ae68f8a109a5302f400d4d2782b625ca692c1171a4712342e785cd05e2348617681410965347e24a8a0490ef132c26888769a3b27ec24a89f29a3705d40a54d1982ea048268bc4a30aa1) (q (ReplayFast.packedGroup 6 0x89c1f487f7100f16a4402c12113491fde09089a08feb266c50981b9139d1fbe16f82ed044e1234241847705ce055414187a58f4a0f6c3f747e1815e00ea352ca13076624ba2f8c6a50be11e2e24d878a8f93173c2e487c90fc51e2e3c588f28fa705b409040cd893603323e0c1590291033624f80cc8d4b0eb41d989288c57086404045ab875e0c1a066c0cd093a12342e4848f0b9616342c584030b5609ec0df89a1131e187620e87c1132516ae16f82e709cb108c13f416f9046246c35282031315033617882df019a235c27284a5031e05ba272c49b093e26dc4df89bd0b5226b417882ed05ce0b7c0c78d4d0c561f4c30e81f70b5613944d883ad0a6d1396247838f065a13922d5c2f105be063c2d587e1136518761f482070c3a247a3e9c48308ee0e9c1ed861d0f9f07dc29b461d891e0b9c16f81d50f4a0a12066c49f019917c64ff83af1269033624e849b05e20b7c0c780cd05e6121c17685f10456187407380510065187624685c9090e120c23b88f311d6234c477835d11be05d42d4833d083e238c1e983ad0fe117c617882df031e03342e785c9090611dc3e785f10f4a0f6c3e9861d0dbe27ac49a87ef13fe0ebc3f887ed09a60c1a3f7c48f083e0e3a30ec7ef0c3a135c0ba836112351f4e23b848307b6172c4f2899b142624bc1d9820707d220742ba8819083e0e0c4fb45f1891a121c241847711d6234c477835d02ea1b7c2f8833c8f9f120c23b88f3100a287c36f83db0f4b039c403478b85be0bb411388eb11a623bc46d86298b5218a2354c0e701011a6635487f68c23039c05c436187660c1a0b7c2f3090e0bc41ac8360819b127c24d82f105be063c3fa82e7050a05bc308849d09ca03341a285cd0b9211f423b87cf0d321f743ec85a90f1614a421287d30f4a281234cc7fd0d311f3e4ad87c584be052a066c2e705be0a1424785c905e6120c23e84770fde18743e2899b128616a412f85ab065a21142048993071e07541ed8077019a025a3e2c7ef068a0b9c16f8285091e05d434c850f13ee1f143df838e8f8b0d142e785cd0b960cb42d58d79060e14a4425882d098e211a3d2c48f0b9a172c1c2851d1a5d18464d288050ef214b624781d489cb0bcc24382f106c3014401b416f85e20b7c0c782e7050a17342e482ed044e0f7c24e881702de0d1427287ef0c3a0d844cd85a9109a0fa429683068b5700fc30280ad098e35e2272c2df05da089c2e785cb0b921f743ed87d70f8a15d43ea832d0f9e131c3d2436185be0bb411385cf0b961fbc0ba89cf0402203c40684c1140905be16f82ed044e17241b087ef02de266c2d484d710650d862e785cd0b921f443ee87d90fae1f1429584d3142505be16f82ed044e173c2df87ef02ea05bc4e7820107d2203440485ab06c21394308834e902f205c4d247f585ce0b7c14285c905e223cc4758193119a127c24d825f11a623bc3fa85a90fb9208e3528201040e248a40bca1f1a6e276a315c9bd05e20b7c17682e71a9a18ac6a7480785e6120c176809900f1201650a817513491ff62d484e08dbf17342e486de8f93217c26a885c8dbf1b7c3fe852b0a521f223fec5c90b9a1b7c1f4852d0fe11fe6073803a8fdf284c0ba89a08f9721bc2bb88708f7f0e9c18347a5932e282c10089ca8af315ec2bc86048f3b1e74269879a8f17172c50a86990f151e360ae81488f171f542ba87da8ef307dc09046a38f5215dc3dd44d789b2135c01f469992aa097c50a467d8d321a8c012867c8e9b215442984c90f5d1d2e06a802c8e93040402a823701191cde001819d001a1ec2289c5130925068e2e381a28dfb115c2de46df8f961fe43f741b984020482027c3790372013a36ec2ab0b491b661b7843509151aae2e384e48d4f172c12385170ae1034608480d08d2713dc1c745a1852e168231ac3f108b60dac245461583c207945bf45dd84720fb423785dd011118162f285cb0b92173443f82f3090e120c23e82f105da0b9c068805103ea02643a686ab100e1b7c029890d1116142c001886d05f621422fac18702a917c620f83d28bbf188c2ef4043834a0d9c02145e58bca149617d85248bcb173417685cf05e212e4258849f0281176627585d18936124a1e4c3c900f5013602680ac812f025c3a4873701461bf204bc0970ef2027c42244cb893a124a1efc3df0996097412f89a8899726fc12c89da87cb17642fa43df928e257412d894a846b34742734097814202743c54095893a35d203ac25f029101ce039867500261a4a039c00f00221c5201fc5cf0b9211f417982e7007e03443a5404d899622e201fc5cf0b9200fc026886a807f17242e685cf10f60bc416f82e705da00fc0308d590dba08e41f685cb10fa16fc28287a500e901362e485cf05e20b7c17382ed007e01846ac86dd090e0bcc02886a705f6213c0018887001e02b42e785c905f20bf4427886b009a025201fc097007e17442e785c9046a01d4039886b05ee213a11ac5c90b9e0b9c178816b0f7e121c179800d0db1025e2e785c905e20b9c056816b0f7e132c00988b8812b17242e7848705e20bcc02886a709060bb404c888b00061b7203ac5c90b9e18542e5887d0862173443d850507ca0e5c026c5cf0b92120c17982ed00aa0132039c5c90b9e121c17882f300a21a9c24182ed110e000c026c0990db900fe2e485cf0b9a) (ReplayFast.packedGroup 6 0x180e30182d48c1f0b54307860c832f039c01a419183220b6c0cb469982da0552326c123096518de12781c4890f100c1c1416f897e00bc2e785cd090e11dc31b864d06ba05bc19c464d85e20b9c0c3864b82d6054231bc2f1005e173c2e68d208c530e9c1c1461d830e00ea2dfc7e10679151625e852d89f2124a287c34d060d14160c3812e87d3061c24981cb025d0f7e03c854500f50eae01e802a85e712544ce41fd88120e020dfc02f0b9a17243bc855082df0be4258407388120e0a017c49d093e05bc01785bf07bd00be0b78073005e0074246848708ee0bc416f835d032a05540df861d075235f20dfc48d005e007416f82f1032a055423b848706ba05bc24d81bf04fa14140fe849b005e0bcc098864d023a26820fec2df02de0bb424d822707d20c1a0dfc2df02de1234017801d05e206540fe815482df127c24e8073005e0074246848708ee0d74325816f0c3a0ea40df852d03ee0eaa0b7c02f08ee121c00e835d00e612341d4802f0c96143c23b8487003a0d742e582df05e206543f485c90fd60b9c0b782850fa218dc2bb879b0c52283a326c9a102fa284a325c02f003a123416f82f1032a054431bc69f05e50fa62e685c90c6e21941f446378a5214bc40a45bf80e6123c24685cb0b920b9c16f858d0b16108413f43df805e11dc243801d06ba01cc24683a905ce0b7c140802f0a1e11dc243801d06ba0bc40c685cf0b9a17241ef87d10fae1f643ee83ab09a614ac69943ab805e143c090861c85e7127417943a9883e0cf2179c48d005e00742e785cd090e11dc25c835d05f20ce20fec2e705be0a0c0b7c073091e12342e585c9083a162a0a6c41d050501ce24e849f00e503360a68a1280e7126c066802f003a17342e485bf090e120c23b82f105da0b7c1e9822706ba0654039850f0dbe27ac4d089d713fe284c1a687e30f8e1fac3f383a9075607e40fe864b0ac215cc31b85b30c721932039c02f003a0b7c178819508ee121c1ae80cd05da089c24183d3091a17342e585c902aa093c03985050d4a1c9c179816f069a05f436f87eb0fce1fa44eb869913fd01ce246802f003a0b7c178819502aa033413e80731afa1872352c01d05be0bc40ca8477090e0d7424183d30a0a1c9c1a687c882df27bc0b78a1e85e70bcc4d04073819a09f46be898f00e62682066c49b019918764c7834d133506fe17382df037e0a12066c02f003a123c24685cb0b92121c23b82f105be18744f589a1019a06341ae8a13069a192c431858c8c97172c01789bd02e61fa42e487eb143e15dc412461d890611dc1e9802f003a0bc416f80cd031a143c36f81f70c3a053469382f28c53173c2e587e509921fa230ec6df03ee11dc243802f003a0d742e785c90fc61fb43f884d30c51143e287817302fa26da287c64b130d0bce4c783ad13250336017801d05e20b7c0ca80cc82df0eb4500414d93ca0eb44fb40cd88ee11f4692848d02aa09dc212802f003a121c1ae8d34805f127c24e80cd005e126c2e4848f091a172c2c6827d037e263c2c584030c3a2682017c0cd02de1b5424d802e819f172c2e4878b0af220f42ba883a805f00bc13b87ca805f11dc23e802f084a12343fa833a80e7143c4c9402f891e1fdc1c5838f08061fbc3e5824f04ee053401789e513de27ac4f085a9009b1814020c4c1007d00be179847d05ce033c020880d10121a9417e802f0b522012017c48d0b920ce4017804d00e602b2352c2ed05be08ac23e82e705e6033c4cd8a1312aa24bc3528909117a081c05e87229013202450a480d891a1fd403d8031067120264d28a1f0b9e0bb416f822b12720ecc103830707d2134c40d48078b52160a402c95b1186216448847f78fee27944f789eb0b52181401f880513c11fde1d387f6900b1fd426380ac8fef12343fa881906711fd62e785cd05e20bb417c814109711fbe24689e702a11f2e24682f105ce05ac0a947a582da1de236ac49b0da91e2e2e585c90f9620e236ac8f311de23ac2d48605007e1304473416f893605ba1c2c49513f505be3c580cd0b9e120c23b82ed05be089c282838507a61b5439386a902de17c41f4881b0f4a16a426a88048f4b0b7c17682270a0a120c23b83d30e4e287c4d089d713fe04841f4848d0b9e17342e5816d09aa0554410881f049e1a662ba86988e4f0b7c17682270b9628544cd8a13139e27dc10083ad07d220742ba83828dab120c23b83d30a0a12342e4847d05ce0b7c141842502aa05b43fa86d50e4e1fbc10089a513261e944a147ef88ee11f421285c913b6252c4e387a58b520eb420488708e4f11dc23e842505ce0b7c14185cd0b96287c4eb89ff12b6102412e88430d32210236ac48d05ce0b7c141815502da20221c2c2df05da089c24184770f4a0e12314c12113350e163f7816d0a0a0b7c176822705e6120c3fa83850c521b540b7809900fd1b5640383e88c530b7c1768227143e275c4ad87f704ba05bc04080d31186244405e80a48a0b0b7c176822713ca27bc4f5898f0c52270a1c2c3a70fde05b43fa880d102e206417382df0506123c2e685cb0b921c9c4d2898b128616a412e8605109a34d41c2851d106e141436a4727891a08044ed85a90c0a0cf4246848f0b9a172c1c2851d0e4e274a40bc3a7102e20661a28306902f123419e848f0b9a172c1c2851d1a7d203616f880985da))) (q (ReplayFast.packedGroup 6 0x10412d89cf070b13c424a857883db0bb4509816f0f3e01341bd804111e6173c2e685cb070a15dc12d8879139e14ac27888210af2072423e81ec870b0bb45098a0502de013402088f30b9e173417382df070a15d42cc8a1109e20a04423852907050e160b780410b9e17342e582e705be212443c8281039614ac41042ed91e6142c2d48a0b099a0bc40b782df11e61e7c2d48a0b00820bb450b84f1070a096c28584c105ce0a042e780ac8a1723cc2d485f114150bb647985a91a7907b62e785cd0b9621e4401850b10d1013602088f3009a07b427784f50af20bb450285a9141515e64668a1685db01340b7804103da13d43cf88f309fa0e1412d859905d90e1631c89ce85db0b9c16f816f008207b427e8281009a13d43cf88f30b960bc40b187ad02b622d42d4897283db013402089f3070a15e2026c605007e013426089f2809b18140b7804111e617342e482ed05ce0b7c27784fd050201344d989cb140e096c42681ed0a0e20021c2c4eb070918e62d489d68af31ecc4fb452591be1e2226bc09f0e6901060178d45008106fe0df87da85e7096c0a541bf8fba15d43ea40418082033e4b5802f0b9e173424c8a070a4a12c2020c041019d02b60b187aa808300bc24988f3015a06fc2ba8040837f23cc0568579005e173c2e685cb0b920b9c16f860505e61e7c2a881bf09aa212414081c70a3e34c20dfc60505e61e7c31c82f105da0b9c16f81bf1a990bce2e785cb05e20b7c1798639031e135c3f9832f09861f7a31cc5f10c0a23cc05685790b9e172c17382df10260a0442484d310620cbc261882e8be323cc46b860485e723cc30285a9015a15e4201802f0b9e172c241847705ce0b7c0b6817509aa05e431c884905020bcc40988ef06b227ac097821907b621cc1c785f085e700bc2e685cb0b9226842a881c705e5135e31c87e8815b0bc416f8d39015a204c0c785cd005e17242a881f709261ef417381630e9a135c0ad8d1912c102b6479802f092602b446bc5a9092e25ea056c5c905e20b9c05647bd805e124c2e482f105ce235c3cf80ad807e1814056816309921ef246bc02f1a72124c4098d2290ef096c0e147bd86621ef23a6c32f06661d323ddc35906791ace22882bb1215019637380650d651ee62798d548eb3108405947538dc21d6405087528f5f12f413e81528e23131c388447d890611f41d240ad91ae02b23a6c5cf0b961d343d787bb098e1ee23a6c1570b9e172c43b874c91e7283c24b898291d707fc0e042f38a3e0bca3dac4bd0f6905be3e1816e91cf13c424948e387a2089a46fc843013a1d1a3a6c5cf0b961d3246dc21900f122d6505815b12f51fa630285cf0b9622d43f448d7807e131c30248d3883e0cea067c49712e5033623b848307a603340678a14919b16a450845318b5214c23cfc79f136d230e114812c917b05f408e48b98c7e186245ac4d30fe51ed613e81548f6727fc2d48a008f3f26fc2d489bc8f3b09dc0aa44d78b9e172426b464f8ba6193a26bc4d70f3a1e7a26bc4d70b9e17243d984d50f69229e2468327062a0fcc25841ad835a13a244dc191032606a4096488b859603e2443c4f908420e3243fc319096921f601d887b806a21d60d5805090e30ec43cd486f89b214da436c07910d70fd404c48658b3e18fc6b74863817a0214358485f8842203242ec2030389216e07b803a90af0a840d382f490ab22d445982f490a708040e0485182ba051a427c1e3038106ce0d984e8908b01e441ec3f507a520ee0fb811e90731674214860c906f0db418948338762081c3cd482d87220e02413c3b1104d20a61cf838c904f080c3cd48238b26163416486de903f16542c5829f0b4d09061208570903b096469b481b892a2ed240bc5930b4e0b5c2de4815873e0e2a406c4f9071d202609f812a900b127c09f821102591fee1b684e88fef125458a47f5827a04aa2c8c31f0625163e2c884910b1d1fc60ae8ab28fdf05e40a347ed874e143624e850c8fd7081c09047e78be60b52300c5f30c011f960b981208fc712d4258824b0fc30fcc2b847d9849e02c23ebc49718711f4612781f703a91f2e12781ce8f9304c4096479b810a01ba3c5c12f025603b43a4c23d04510aae22282ab01a11cde16380fa8e4f075c29046fd875a0ec45d64641872a0dfa00cc03d003118b6127814a8c4b13ec13d81d28c470d9439b45dd8206177230fc3e70e9116862e185a08ac7090c6a845618b8a158a2aec5c50ac104062e2855c818f040406345b38b8216ca2afc5c50abd011e082804689cf171c273408d82060232044c1030111022e081808a8b3f170c2cf45f38c4617ca309c62d0c25185e320861688df1894237461b8c3e11ba30cc61b08dd182e30c846e85ab182c16a46098c120b52070c0ff01c1038e07f80e2808b041402240e581fe039236fc5c90df91b762e586dc8087041402146d58b8e361a352c2431ae11a7e1218d528c73135c3fd4051821a0142025c10d0095012608680488197042406540c98212032207dc10701f503de08380f689d3173c274409982160262049c10b0125169e2e585a68b7b17242de45718b9a15c207ac10701e903e608380f88b7717242dd45b98b9216e22dbc5c90b6d16d62e485b48b4b172c2d245a38b96168a027c10d009d181e09c82d50c0e17e631c85f88c1b0b542378d650c19) (q (ReplayFast.packedGroup 6 0xb742b985bb0089182608681070cf606943b94607820e04243ba809f0e65135e083810909ad1756083810902161ad404f86be8af703f40df4575808602f40444525813a10c43c4420b820e042408586c5013a1ada0dfc5c504720fb46b1404588fe0b942b985a5021a041c0848489012e14942ba86a1008a06fc0ce81a50d4606cc41f41bf82121cbc23f82e50ae616944218431052e041c3b884510576042c36b810d0d42170407e81bf0c1e18f4105883f0af62104254882b06ca0fac306457b88fe0b942b985a51086042c36b83ed0a061582105c0fd0c1e18c408683dd0d4106fe083877108a2042c36b810d0d42170407e823704721e4c42084ab107e0d9c25786ab105618bc1f585d6808b11fc17285730b4a041c08480970a4a15d43978843052e1dc422882bb021a1a842e0848905de13a441f84d5034a0d9c0df820b02161b5c08686a1020e1dc407e82ef05ba063c0c9801d0af6202c0918793000208dc02285d50c11082e23f82e50ae61694292857509120bbc274883f021a1a840d284d50b52041c3b881090e5e210c14b84510576042c36b85c101fa0b744b08195022e181c3c981231016018c11786030bf6082a303c1a5000208dc3034961821a1a8424482ef09d220fc0d281090e5e0a5c08586d7020e1dc407e801d030e15ec2608121132915ee031822f0fce0392292c107021215ec2bb85248aeb041c084857509af135c3bb495d85ca0bbc0b54641875a19021fbc3f70199256e1668195094616f24aac1a702d5252e22983d4928f09144a1c3fb013124e60c3812a926b05e426f407780ee117c07b492f897e0ce20d8c1b100a124a61d083a30199248e19d83690679247e13b85f2923711942dc46018752107c248838e831306240c080ac8a17074c11d81d483e70da427c81f309f22034285838c84c712fc16b82750f860bb2071c2b104c618040714911893a0c8c25a490d831e00ca3e4c1f70f920452471c2eb020e0b74085807911c601ea485c10d020e00d2484c3b107051dfe1d3807a8d83041c08586c100ce1dfa479c3ad075e24ca477c1070216088c03c48db875e0e0a46bc4951255233e4fc849513e123361d282fe917312fc2ec486990d2277245ac10d020e21e61ac803490e7238420f88ca90d3107c4a6486583be070a42bc88d0266245a1e4c10702160f22426c5650a3d17b60ff898c818f031c07085ef0bd9212e2f3881090930a5c2cf4847890a11e425184a507b520c600f88ce905f0d1401a4821847e04b2409c243047604b2407c0e70c221e560588511887203420f7c4b3096a0ff412385110ae213dc0f74169810201e41fa83d309fa074414c81d482cb0594171816887bb06941b386aa811708e41f6808b0f2a01121ecc3dd08e60f62401c01f057203922afc2390abd17f627e85fd03aa03ce07982c101f20f1440145fd89fa0b1c2fe80f9100711641c7480189221234097812d03a2075415f81a9048607a405643f787ee0fbc18a47f3859211742a585bc8fd30d6419c47df8946355a3eec21f025d1f6e1d7837e8fab0dc40d64437886e1692220c49b0f710a7e220829e8f8712fc16682c302a9179625f82c50bc90bb62c7859509da169a14fc2ed0b4a0a7c0a947bd897e0ce469a8313062e07b622981ec8f67117c44547ad9172167a221c44301a11eae21f80d08f3f0fbc1ed479188c216ea3a6c4610b791c0612480788db3129409746c987221482326c41d10190a6e0aa829b02a107b61f881ec8c730d0c19080cc8c6b12fc25281550256054415e823d0be118160aa85f102a117f6163807708be03ea2f9c4bf02a517c60d7829b0159179615e81548b9f250405e88f88b9b041c08588da8b97041c08482770161172608681070b3116b613c84248b33061c01942df89420b7a2bcc2e505de058a2b1c281016114ae27e838a8a531294189450b87de139622d80cc89a713ec0e9448b8582116405780f6890713ec0e8447d83fe047a23bc05103560542236c4bb06750e16234846b08da15dc159886485eb0f2c27a838a85e312fc0aa8151053606c40b542ed85521692126c401049a0262173c40107ea154a16fc3d1062d0a26364879100aa1c02143c32b096d08c620e833a83e710d421d838c83e304fc109812c805f00bc42b41ed805e1b620b7c02f0c69033e0178562819b00bc24540ad805e0bd2026c28705ae0a2201fc1f305c207c2017c03f02de00bc2768977019d00be017803f0976172c2e482e705be162c272858c805f00fc25d802f12c900fe2f2803e8083100c1a2833c807f0104302803f009a1304503404d91e6010430285990159010602080cd09d6013450380ad893225aa026c16f0082033427b82e705be0a0447981ed009a15dc2e782f105ce133405641ed8982013602080cd09ee05bc02684eb092a26e2026c8f303da16bc2d682e705be05bc02080cd09ee0a04026837b005e173c2e685cb05e2212426a84d30fb620c40c78193022e00741ac80310eee19342e585cd1096149c2e4848308ee154c40783d50462018410580e50be617f20f6c041019a13ac69540cd91e601041768a05070a0bb450981ed0a5205bc026837b05ce0b7c140838308061f0c06641ed88fa07b41768a0502de01042e685cb05ce0b7c2858a1109e20a04260884a8a170bb468f447d91e60bb4502816f0f3e) (ReplayFast.packedGroup 6 0x424021809f0cda152c3988367034a041c02b80970b82014c22685d5008a03f426b858f08522834031860704720fb430685d70b3a18ec2b04063821a042433688a10006000439484af0e05015e0848043013e1224177805709d21cc202bc043013e0424045871700a60434336844d0baa11e4172847f05ba16f42dd80630a4e181c1f6808908521cd42d385870a02015c2af85470a9218cc39687210bde01a4401408b80a6010c226809f0baa11e408482e508fe0bbc16e85bd0b76149c031860707da022421487350b4e161c28080570abe151c4ad85490c661cb400e87210bde01a40724089808617540868109013e19b41b3844d0af5018e23c82dd0b7a0434084809f0cda0d9c0d285c7089a175408380fd05ca11fc0858507051a1c8403e872d00c608bc49583e10aca169c498883909ad015e08482e508fe10a421387350e56144c2d34053821a0424021809f0cda175408382d30576036c06b82b9056a025c38b87210a96141c398860706ce022c00085e70e05010e029848905de067408580530dae015c42083ed0472082c084872f021a1a84083877101fa0b9423f82ef034a0d9c06e88df0b4a169c276808900860a4c14a80bf01861ffc3d487b100021e4c3528163093e3552044c1070ee2042415d8209012d010e06c8367034a183416a80c1018a177c2f4804301aa022206cc1a501b103760d283ed04720a5c15680d981be037406c82d50bbe17a42ba42ad852e10c41b381a507da08e4306846f01b6035c2f08043017a177202bc20b00a6042c36b81090e5e043435081070ee2011424282eb01fa0b9423f82af00ae08dc11782330f26202c3ff84ab0a0e20fc04b836708a20ab42d38571095e237c293882b08620fac35942ad82161b5c084872f020e1dc407e85010a32145c41a88df085e0f9c3d6420b80a6122417785c7033b13a441f405780a60b44157805702161b5c084872f021a1a840838771008a03f4172847f05de0b546b785e9041618fc41582ad0f26000430f8835033a169c46f84a90862168441f84c902d61ea2156c05305a20abc02b82ac85a3041c3b8810905760ad404b850710150abe08480530e5e041c3b882e508fe0a4c14b87ff0a7e237a156c10b0dae0424397810d0d4203f416a820b095e20aa105c5e90bbe0fac158419d8a02145446f84310b3d015e08686a1034206943c984ab107d014e022810d020e03f4084820b00ae0274147868100a6119c235846907ce0f841f583ed0f021e0c3bd8787033a0a3404b82ad055e183c0d081a50ea212b43c242af820e08dc2578750855b121417581070ca6191c2d985270ae2140428a859a851b11e416e853d0b7906760838109055a0acc3b38507012d014e0838057013a0434340828f04160bac07e810905ca06743a88001034208dc15780970a961e142e38367051a0ab43b385070f0e0b443d8804700a6176c3b08d61085a1582168c10702120b94177800d02d61d4a146c2370342000416a855d0bbe0a32157c20b046e0434083809d0d020684000828f01fa122417785c10566157416a80bd0bbe011c1b385c4833b041c02b809d021a1a04105804501fa0424172847f033a0abc168822f047208cc3b387870ec212ac3c283670a0e025c1ee85270a821e0c22785b30ca2175c292853f8a2e169a1eec107021202742838097021a1a041b3828f090a03f435382410a4a1e242c78501143a167c32186450ba6175c2d883dc8a0f11e416e853f0b790abe02b809d020e042428382af055a0acc3af8767012e179e091860308f20bbc16e85e68c070b9423f85a50bf708242d345e78b7a16ec0c784f3097a164a283c057013a0434083868109120bbc28381a50b8b13a43c2450780ae02740ce810d020e1a04147820b01fa204416a85e70bbe0ac43bd8507095e1e1a2cdc59f0f11141e02b809d020e082c086868101fa067414788110bce0b542ef82b10ef612b43c286030bfe183c323863d05ca11fc28385a70a021582283c057051e0274022810702120b9417785250f1216842cf8507099214043b087530d3e06ec0b1826182860982158c00306ca0234146c0bd008d067608385c70b8a1e14255878680af082c086810701fa0424172847f0dea19cc158819d0e8e169c14685170a2a1c7c39e828b0466015c1f388810aba1c142558743034a20442f3808d000612bc39c455d80020684425808c851b04240ce874704161d1411c83ed02121d142e2847f05ca16942d384ed0a02041c37a82b1021a19cc07e848905de1584274863d0e860694307828d0e1e08242ca84bd02c5082623c82dd0b0e06ce2ec85bc833b041c08486f505620434339820b09120a44104874504720fb40d9819d0b2e163c1f682390b8611e407e82dd0c1e18f42ae85270b7906ce0848107008a11e416e8a0d036616e404b810702121bd422885c3021a19cc07e854b0e8606941b3860f0c1a18f42cd85608a97122417784e88367170c084810d0ce603f424485270aba18f4307819d833a069438781b30e8514e627b81d50a961a4a104c597041608242c780450212043433988a10006000439c84af0e09082623c82dd0b7a0a442e18597020e042437a82b1021a19cc105804501fa1224177810b0a4e14e429f853d0e4a01f4031822f126e164c27484bd0e8624740d282590c0617ec104404588f2)))) (q (q (ReplayFast.packedGroup 6 0x19b60db84e88ca713ac426458189d6159428e45238386148c2c0408b89d6022a328c4f118d5191e27b864589363512321c3ad00e515f62d4857c8c7f1024484463b8976339a31cc45d0b6918d610380528c67055c0a4462f88062162311c13110fd18861278d368c3f0b3c2de460b84b217e2304c4ed1aa9181e0bc87c48c07138c26f45fb8402349a2fcc1ff038917be12e8cca8bd7105419d45e983fe34622f3c25b10490bce0ba82f2851b0b7423f82e505060a322f0c4150411177e0f182408bbb0ef418845db82ea150a2ebc45d0b75161e06a80708a9f0c4c082831681570354055451f892212342b28d690b0e147a272c4e50a9d17562b28047096e06dc3fd455d880615722e2c4eb0b890f961f286528ba712ec6ab45c58aca1482082c8b506b204143f445c3838a16860b6824f0339167e1038d268b3b15942a7459b897a05522cbc4bb12c9162627d8d548af7204c0174575858616f2291c5970a45158612c825d18a914b625d852c8a47075c291455f83c631aa2aec33f0411152e1038b848a9307dc36c454784b2052a2a1c15b028d14fe0bc874a8a7b10c440981ea8a4b108c19d451784b2346a28ac359116a1ef2289c1ff1a4d141e19e81ed067113962aa82c90f2107b6196852903da06fa26bc20300a513261dd8314898f057c00c44af872a0e0207bc46301ed12b60f2805e8193032414e82a7854e054a255c1e103be2dea1f3c1e307cd12a61d9820300e111de1a6817d0e9511be0bc814a88d7108c19e446984b20522117c213025d02360368071045e0232233c27902a50b2e16580f6889711c423d83d4888f0a140ea4445867a0ce42298435084910ce14c816288630a8414c85f2885f0b14017442d85b60ba409e88c288530b342a84427825e1d2409543ed857a0afc36c43e784b2070a1f0c33d124613921eec2110e0204b21e8c2bf025d019e03480670d790e5e16580fa870b0b342dd4367843207421b2c21b03a10bde12f8d1a85db093c09c42d5864e0ef418a42d3834e0652168c43308760cea15cc1e111d50ad60f0885280830c1c0208382856709e409c42b1883a082c0f9833c855f09dc0e942ad87a20c5214bc2591a590a4e127869885230ebc039428d884a010a120c25d038504160f6833c816b041405a41ef891e07ba11cc31f0c7108de1f58622846b13bc40a41b1836211da119c6350db1011e24d8046846313f41c741f1893607c2105c4bb0461082625f833a818b0b0c0624077858e01da0dfc4a5062d06ce167891a834b129418a419d897e05520b1c4fd03a904e627e81d281cb111436e40df8432037c40981d081bf08640e880dd83aa036e14c81f481b3128c111812e81af13dc10e81d0818b162422b85ba8187045c083810905de0b7400e817d032a1b8a05ac1a506ce08d2050c8a1113e16a444e4097820e042c03d408b8946124a044c5930b1e13cc3a6406389de20a2029c5a90a6d011e2b284b08087041c08480b5008601164a884971279010e23c82dd00c6123402981b300a61404031848d0212010c02380a3021a041c05086650a961bdc0d285c702161ab402280fd05ca11fc04b82ed0566169437d84290522167c323849f0c1e268c11b822f023d014e03180530212010c02380a3021a041c05086650a961bdc1b381a50b8e042c3568045090a0bac172847f0b4e022437d809708520a44159808b07da126c2b886f880c7014c0848043008e028c0868107014219942a586f706ce06942e3810b0d5a0114172847f00c6169c37d84290522022404b858f0566283426386ed01160f9c1f586f105ee1baa045c10702160424356848501fa182c3068649045e08e42d986e70df2149c120408988fe0b942d3847905ba16f42dd84f30976164a031c0530212010c02380a3021a041c05086650a961bdc1b381a50b8e042c356804501fa140403186fb08520a442cf86450bae0f9c1f083ed0de21bcc37c8519051a1b9404b82330709018e23f82e50b4a018c23f82e50b4a13b402bc5870925014e02180470146042408380a108f20b74223844b0de6022404b4047821a041c24482ef00a619ec023836709d21dca023c48905de13a402185d5008e181c1f680fd020e042402986e90856022c02b80970896175c317863b0472043433d87730ac2125436a4057808617540238607020e042402986e9085611e407e82dd00ae16f429381be811316f42dd85470a8612ec249405780a6041c02184470ede11e4172847f05ba16f42dd8543097617642d38592808f022c083805300860424044804700ae111c225876f051a025a045c10700a6011408482e508fe17042e18885012e17ec3bb4047820e014c08480430baa0f9c1f083eb0eda1dbc3b4828d012e022c2548609020e1dcc044810d0cf60b9417782dd095e1d3c0008237008e176c2ef85f90c5e04e4355811709aa1d740c7816b0be5022e083810d0cf60424374800f05ee1daa044c107021a19ec1b383650ee612a43b440578086041c08480530dd210ac086867b0baa03f42eb861908de191431085e10bd6015c3b984ab09521d3c3b481a1046e0ac202bc043020e042402986e90856175402282e508fe015c28085a709ae1684264895d0ea5015e08381090dd20b9423f88490eee169c28a876d00aa0e5a029c2e508fe015c02985a500c712ec1764053821a) (q (ReplayFast.packedGroup 6 0x8c1834669935621a446e89ed04be19a233ec10702161dfc0f285cd0cfa1c642018383135d1c66083810b00f207dc24387e511c119f620183831321007e08681070eb1004624d8626801b04340838109002219f400f8799001a1c6200fc01f00461df23b9c107021601e40fb8771821a041c3e980328eab063c386c1070e13043401946b1874e025a334c825131907960f28563883e108c2b144a78f1a27220f2c0c3115e1d5423c847f084a269c3b880c312ce030c45784bb05ca0b7413f82ef02c2030c4a482eb021a0424172810b11fe07ac05e87090cd21ac40f289d109da225400180010e1a129c37f47558186269c3aa88ae8ee305744e447558186252420e89d904be2524201885911fd1c3608381090f4e1d5404e870c8ea70b9416e841d0ea6010a38dc94d06f621a43b44387820e042417282dd09f20e1c38d80428edf23744c68479021a041c24482ef05ba278c0ca835d02fa1d623b6c1df03811d4e3a9827e8ed3041c3b3c10901651c6e05982828d93089c03c468f820e042c3bf830481871a3c0618107021601e40fb86c88e230bf41c646c9838207141278043083a1b240ef891304ba23da364c2eb05ca0bbc16e8d5b04ba24f2347c0c30cd7041c084841f0165030e33580c3119d0a26175810905de042c08b813302820a22146c5d3051919ae083810b00f601e41d381f70706100c31bc63700851536220828c89a312ec2e840c389a20c04061876c8a8304cc08e40c389d606ec083810b00f201ec2a680c31a8a158a061c1070216030c03c807b0a9a23bc2a086091322042c083807903ee043417782dd13ea063c693803311c11506083810b00f60e9c3b340c3818606ec146849b0d6d030e26883010ed900864c689e308f20434084848905de0b7446e835d032a05f4061866b00421c6a268c107021601e43b487110d1e06ec175810705ca042c3b684eb00f615040f586c909a11db62428479020e042c1e9807a8ed7100c05947698e221a3c0dd81070216238c03d83a70ed11d9e08381090ecd1da625281bb020e04243ae8767890e02ca3aec6b705191346083810b09a201ea388c9050e22041c085807903ee0702389c40307011c460f181df12e91a3e083810b13ba1a3c377c1f700f11a3e34781bb020e042446786e1051a18dc0584563851a041c08482e505ba158a370c4a50d6d0a3623c828c8d1f06ec471468d86460ab233cc7110e2519c646a878d11c91996083810b0eb9004608681070ce2004433280130cf200943464665821a041c084866b004a1992008c10702120044010800f0dc119c6338800f0ddd19c608681090d1e004c338476382f21ff23b0c3af076627f23afc1ff040e27523aec21d00f11d6e0b989b48cbb001c002865c8ddf041c084871b003e1bba3acc7c70d2a00843ad4753820e042417282dd0eb2158a3a8c8d511a2236428b88ca8e9f0bac17282ef05ba05e40be8d4c8d83035408386c10ec51d3611183d28e9709e44504749915a22bc45288a904b202aa3a3c2eb020e0b9417782dd118e23ec48988f511ee05cc12f80d50eb91d16201824f00851d0e22d83d6824b123c09281d08867086c21986e88b4f115c11845a3846215bc1f7845b07b510f6251821b0e79103e2d185a7081e10f42b7473d825a06a409746df8b7a1b7c22e82308c330fd41fd838a8c2f06d402844d384be096c5f242c7858a0afc16c82d703ea07ac27881d481eb0b1c03f80f484d309a4269440b8c32185c20547398e7217d4117827704511ce6112822b04ee1e746b5802f02a50e9621f83a48e6b0a8c06846f585461eaa1cec39d0de91cce0ba811c885f08ec233842f1a491cc612c84690227044c0e1472f89e2074a396c4fd0f3607dc0e881d700b90fa625f83e90be90fde1fb835c84db12fc136818502a91cae0428bb88adf13f41c642d185a215ba0d6c36d03591ca625f81508df70bd41e5821d01ae251c03e420f841a0f7410786fa8e4b2ecc64283b318d11c8627b821b09461562153c2a701611c7e5f885a917d9083e107824500f11c5e1ec83d707e20c4a387c425086a24ba07bc03301ee00da382c4fd03a11c0e23285ba8e0313dc0ea46fb891e074237cc2190251053e13b814e8def09b413c85b88deb13bc1c6405d810a017221dc48f091a0cec1c6838f087615be1f783e0880315bc200807f00f60b1c11346f3892e323a378c325106e12c2376c40901551bae0b9817d1961170e2e181208bab12742a745c789361752216c49f085902d62e380b4856312ec158469389461a4a374c4f506c9119e25e846685ab127416a42ad89420ab2373c24f01711b9606980b08dc7093c36ec0d301711b5e1d780408dab141449c85f5045e0af43a446b389761f7a2e4c1731ae508be25181870b9208bc35945a183fe17e42d081208d8b1af463546bf84b22092352c1ff075e0e0c35285f88d7b127c35bc4bb117d09d625e849f04e90a4e149885c8d6724e40c386930c09153e1ac854e8d5b0d6418b460386b20c4a2f8c6030be11aae10087e48c471264659405b80b6034c041807c8be30c0c311811c84eb17240c385f51272054413a813f0be1149625d852488d712ec23546a7840e1f92352c0a300e11a8e25187b88d43126c6ab469f897e32ba34cc4bf18991a4e110818b025d1a0625f8cb686e30dc43364673896e) (ReplayFast.packedGroup 6 0x7ac05e81df01c503f60608007023a24c449380fd02360cfc246817b07220e04201833a82f7001c49082eb05ca245c47a81eb111a127c0ef8289123103f66a280fd0eb90306003811d1262041c084848f09e213ac277875d0166100c003892708f212141eb838301821434492411b800e22940bd811b02be24aa08dc007023623244528019111904d60ac81468237001c0868107026a166448e803302da046c4524135821a041c17782dd121a001c25f811d12620434083818d1192008c0198035126e05b41a2892d0ffa04d20c6c007111a001c0cc818d000e229401e84bf0395066600388a5007a12fc0cc8925039700640ab815102da00ac1a6892c8333001c47a8007114a00f425f810702120664493801902ae054400b816d017a00ac48a834501660c5c20186288333001c08e893109de35120c6c49d124905ee0038916826f0e9c11a41358bb224ca08ec00711ad046e428892a81fb041c08485630165031e00380c711e9038e0038109008604e438e841d1242097449b40c780be245204fc49d0b11008e011809d893a12f4003848508f21434350854507ad008e2208023013e04340838599000e121423c83db018e0274071875f1312080c4cf40e3821a041c2cc82eb05ba001c11580fc813b031c08681070b320bac16e8007045612f42b9809d1a4a030c0b6876102421e6c47c409d821a041c2cc82eb05ba001c115801d0286042408d824f02aa05b40908989133e26641d9853703821d9439185b105160274071411b85d60b74003822b023607144ea411b821a042c1d9885d0d3a1b4c4c48001023d031e08681070b3212f400389331232031c090816d1a4a05543108920818f001c08681070b320bac16e822b018e03f627d827903a9031e00389331232080449040c384f2058a060c00711e61d8449340bf800e24541d98958813f001c492810d020e16644c6809f138212f422089e905261faa04fc007124a04340838599131a34940b687eb088227a2011c10d020e1664448809f04f2349401180c0813f027c20e80be8183043408385990fa6224205fc007111a04340838599112222540ff8636813f2264003888d116a225c1d7810d020e021e41783068047001c44681f7040e07fc44f87011129001e0438107021601e40fb8023000e0434693812102da00cc4444087800e2272011c0870b9a2244003c0c3010e173401185cb021a0424085809f017e001400380c10ca902fe06182ef010e17341758141017e008c2e5809f0183173c455409f8046021c2e5809f018e04cc49e40bf821a0424085866700061aba04fc0bf0792031c0618023010e172c23c810d020e042423f810b000a001c32a8657013e027433085ad0cbd02fe0618023010e172c23c810d020e042423f810b023604740028137000e04d432a8657013e0274330865f04f2109437d86f70cc6114415d89690b82030c07e831d063602fc08380870df6244c48385a9121d02fe06080bf0c19047604385cd05d60bbc0a0811b0046021c2e5847905d60434083810905ca11fc17782dd023a199c33b809d013e1a1c3448279084a1bec37b868b12f2356c2d4896e823b030c083810b00061aec08e87731061046e09980c68187021c01185cb020e042c08d83c900f60e9c061817b11c2232c1c18073080623c413c804282f722d408d40c3820e042c043811b00f207dc03d83a70cca0f2401185cb0186253c4ac88f70706100c1bf853500860e441ca855b0396071c29089568187008c043810b020e046c03d83a70792030c48183830806102402182791225030e0118087020e042c08d807903ee01ec1d383c90b9a0bac17282ef05ba030c42a88ab07060484204816d1a4a2312061c0c3020e042c03d8023021a042401e80bd0cde0c2400b833f125d046e34788b11202021c2e6868f0046172c4a680bd131a0434083810b0236237401987a500f1046e04385cd0d1e007401040c7820e042c41d807881871a3c44b810702160f2403d83a7010e008c2e5888f11320e0c20184090e96010a04bc3910a55021e04b8485010e11e406183d3004612fc083810b07be1742061c023097e0bac08382dd02160f2c1c38d4b0d91021e0618023010e0d1444a88b511b212fc457803d005605b44ae8150810f008c49788e305f214a2011c0c3010e22bc08380230b9a021c021824f021601e40fb88ab115a20943b888a2810f008c02182e505ba1da413f85cd018e021c0b680230c5a010a063c2ef05ba021c0b68107021601e40fb82eb05ca353444989630266046a043c1070e12008c021824f0ce215e4011806105d6043408380fd02120b9417782dd0216129c0c681410cf6220c6a6889312c604cc01e86890cce196433b86850d0610ac14a809f089a06640bd80c701c2021c3f3467b894e008c021824f0f8220944af44a78046010c12780c30b9a129c4d34669929a240405e88b083cb1e3c34280030d8d00963a7875a8047043408382ef05ba07942e6890d0cfa0dec20e8403004621cc46a88f104be231c42c88a2804719f40f2867b0d6217341bd83c9083a19a427e841f05ba0b9420e828503aa07dc086810702160c141838121023e1f9401280231126001c32b467b8d62079433e85cd06f60f2420e841f05ba0b94142866911a226144a089a304be1f1408681070e3219ec01283068e33))) (q (ReplayFast.packedGroup 6 0xe0c42a4025800e19ac45a8025007a043408580070cc2108c1c180070cd6038c127810b021a26bc319865b02ba27c2004c0070cd6003c2e5801f00860024022800d810a0032022c06f001d010e1c189c4801307dc003866b008622d4012801f001e0e0c10181ff116627f44c8803d094204b40988045010a0022022c0070cd60032021c0070cd60e0c4ee402587062382010c1070ece001a00fc383113100361c18902800f008400682e505ba011450e89591182243c00382851376010c12f862e800f0034086804511822564034890f017a007c4f48025090a001c23c83db05d6041c16e85990456019411881630806093c0544069801a011400f89e9004211e423f842513fa03041458d34808b007c02289df092e25a2022c00f008a00840068485000e11e400f83db05ca11fc16e83b3010e0a140218403084a08d445b8069090a00340038479003e0f6c23f802105ba0b941428043084a08d420189131432216424c817a810f003c02283b3060e0d14010800d090a001c23c801f07b634d4201870f046a22dc0108069143212545064069804211fc17285a5120a11e416e800d004216e42428007003e0f6c08480bd10b21d042bb873e804712fc02040218042003400f894d017e12ec242800708f20f6c3268041129d00860068485000e11e400f83db001e0084011864d00d227f44f489bb075e206408688c1020e00e40b68851141101a60068485000e11e400f83db00421934007810d020e01a43b0808680d30034242800708f2007c1ed80210046193400789ab13ba0ec44ee88b10706100c0218055849e1e344ef4021801a12140038479003e0f6c04e80a10042003c06a84bb0ae6041c08583b303960c1c18285870d860d140fd82050406193419e84030156023405e805506fe01a2046c28f020e043433f810b0d86000c1f5800f05ca0bbc11b808d0eae178c0b385ff04c102860068024813b003c25d800d090a001c23c801f07b6237447683b30c9a01044704025918223b448780bd0395008600f894d0cd2072c46e401f801a001c242847905ca0b7400f802504fe010c010850d083a0f5a010c2e5003e0b74012827f0086100c010402585ba007c172809d050606744aa85f28043007c23c82dd001a16e445a810d000e0bac114800f05de064c36c8295004200943af86950f9a031c01e80a0803f11e40038485001a007c1eb850c81830b9416e828501c5007e17282dd0182007c07e828500860ccc04a40fd897e007a060c00d000e0bac17282dd083a15bc118839f03ea1c14115884705d61214006857109120bbc2748d40803f13f4265400d801a13dc268800d09ee0b9416e801f01c61914142406985d60b9417782dd10a9007e00684f705ca0b7400f84a304363514223401f801a191c16e800d05ca0bbc142818f02c607dc010870d003d008616e82e5050a003c175810905de042c45588fb1122173c08e80850d69007e09080fd0fca05d4474400d8042001c17582dd001a089417780c1003e046c3aa8065801e0b9416e84bf00460a0c0218153033a100c0ab816d00d201944a08d73129101a600788af1ae622aa032c00705d60b74112800f00ca02f42e78d7311fd019600781070212042c053801b067e24bc1a2830700d2019208dc00f1382278c4c6894d0a2e16844d5401f803e046a060c4f508f20b7425083c71a8a15643a985ba803f0bbc16e819508f20b94244830106ba007c0ce814d1a69007e244847906020d7417782dd032a001c172827f0ea60a54060801f039602f43a388fc8043001c17582dd001a0894007848508f21224177854d031e008418083d50e1a0a541ae801f0d820d344fa89990d4a2732010c54d001a008445a89c11356278c4c685171299046e00382eb05ba089400789c10bda1dba00fc2ef05ba063c00382eb044a003c46589411292046c0ff801e80431534006802109420a32010c0c10042253405e8900852b1d44474400d89460a3427a8d4509460a3427a849305ca0bbc16e827f00860cc419981671216064c060800d0ce2232c46a825911b10a4e04280588517003c144c3af1031082e0ac80188397072c00742079a3605d4127877903a9072e06a80a50e8a05820ccc49b0ab1063638d89dc82f7258c4bf825f1279058606a80a6823b26144a0825f1345046e4a2817512a503f646a8d271369038e0218479020e042423f80b10849031e00387491145030645788a9115a22ec451801384b211ba007c013000e046c19f8525122a038c08e89310182003c47a8391114a11b42018859018e093c0eb872e802703040bd811b067e11e4172847f05ba004c212804304120a12009c0070182038c0bd8927001e0e4408381090e2602ca007c17b000e229408d833f021a0b94177810b05fe23d40cc80fd001e004c05e89150b96058432d80550d2103f60038917114a0bac08482e505de063407e85cb093e24740b089190282056442b86fe83330c6408d833f000e12ec2cb8339068a0c2c1818924831b046c19f847908fe109407e848d067505ee003811d1262229408d833f090a11e41cf866b046a082c47a82ff122a02f407e848d061a17441ed40fd800e245c452811b02120b94244847f05de351448e816109d2056449585a50cf1038e00388a502360cfc17582e505ba248407e866b041623d448a8283122e) (q (ReplayFast.packedGroup 6 0x17fe41287d10fc917e62b781390dea02da2f6c4bf0aab0eb40204071875e01c221cc24f005d0e760658439073907ee0fd81d085530aa44aa4451847a114209fc491091a201409f856b0aaa117425b83f107a916ce16d85b28bc70d341b0448384d2120c10680448baf0d3418145cf86b601522e6c5ad0b970d141b045c7897e239a2e0c0d5010a01b2048c249012116e60ff8203188516ce0da80f68493092441045498a92359a2d8c7c30b750dc625b8371096116b625f8d350c3a122c2fa459d8ce612c20f2c1e50003197434b80010da1164e17482e102d60b440a944f9881a01521ddc3bb061d07ee11c81d483e707ec0f98abf04ba2b2a228c1a9024605021fec22301010bae1fe82ea803f11d400f427189f609c21b7c36f00a10aee22882ba87cb13ac1f2438789f20e1a15bc49f10110a2e15b828a86cb13dc1b2446588ca187a2c5c56509d6147415285c488bb155422e85508b130fcc02a458786e621d22c2c49715e514fe29f815902b62a122bdc497164515e624b8b1a8aef05640af8b228aeb125c59f456382be0564662437787e20ddc02a455f893232e22a6c175160d14e60f08cdb0c2a315a28dc1591a850816102815902b62a2a112c2250a3632741d78ca28a370ec41d98c9883c3146c0ef81e11715146e2af8b6289cf125c65744d1892e32a222ac2cd057e16321b1c45d0ae90ace2c984570b19067e0cf836309cd038e22a841306a20152062c21d00420f2c06280e283331ba410d84a309a1038e27e81988187030c07182b2861709dc3ce830b02a50886110821300890b2621088870c4a09ec6bd851b0b1e0b2429c86de8a7f29ec0ae8b108a6b13dc13b802e8a5f129409543d18402047a165c035059600da15ec2bd07a114861148b4e8a172d945c881e117010aee15d85b28a0f0a8c22144e589fa086426881d0836f0d0402a40478aca123402384b7036e0502268c23902c5010e1a88042858715542a882c30bad08e639e812f102608e2264c3c109730e6c02a44a786860d041ab808d0942132402a4489892e296a243c6df0b15121644383990a4911fe247852088f30d4c19c4463862a1d0c189439788c600c41cb446d9aee184414e80d0889f01fc1268554889b0d6404a4103893a239a07fc10301fe0ebc036444794921254526443b84b605221dfc079077e0262217c34d0a7d10ae01e8028879313ec1e443f787fa15c21f5c56509d6126c27283090b8d0f9624d859c87c301f406980a6879f0f3c1ab831087bf0ebc03743c984f200be0e9802f03a90ede27a838d071610341db80548733107c1a08343073201540e4823b88be118c30041c9817202cc14e8442805f08ec0ce85f30bca00ba0e3c1c70392208a005c31900150f1e4458080878706b425c438f816603ec05b426b82a60544139826b02fe01121c3c41d0719041e11881070add05be0b785fd0df50c5e0ea81cd092201940a9430d84321b62185c1d30a1600ba145c44f05150bbe124814084e309c42ca82c903a90bae24083f3034a0d72172c2d705c6064a16ec323012a143416a845b06a202fc02a834305fd0b46141804d057e05420f9ca9b03e62a92160c39b071a124419d42b1892e304a153c497184d0a66100876c84973504488824b0fc2143214ac12309690a3e2b6805480af161402b428d83962a645f1815d17d503ee16080fa851714bc2d94285850a09fc65b815f15810a166338aad02ba312213fc15b02b22b5a130c4f507860e3a12accaf09e2331a11cc299057e011211bc49f043213c40548492811312fc235842304fa0222119c48d0fc505561d6850e81e303c4073803102aa0a6c141422b869a05f4015422983fe08045a9422597762f041d68bbc81c30954228825904b603841f285b281f3125c67240f581ea03e2102cb6702ba2a220fdc1f315aa096455241f384be096c54e41ed984e056c60141cb8396057c0ac8c0083972a840ad8a9a831b12645714189848a02420b0c0bd02c1002603d808107f600220bdc0e700f505be37d83cb004202bc118416788b2117c118414d84ee075208ec26b054d046e10d81d4821b07dc6b3410b8976153a003c0070e710426003857a820f001c16840fd800e0f82077c0070875038e003842e819f001c1fb40cd800e07b2063c0070a0d030600382b0817f001c49440ad800e0622054c0071001028600381f2813b001c302408d800e08e2043c0070f7901a60038232805f001c0174067800e05ba032c007019d015600380cc808b001c056404386820ce2010c21d0e01007e077887c801f039c354800d80f6002611f8098800f001c08381090fb2001c335800f001a008400480431322172c2fc89c48013007c0044021800e19ac0078009008a172c25f8021011601544e2885d13f90156003866b001e1d840114021800e19ac0838109119e1dac0104045800e19ac0078009001a041c08480b30806236c021c9f10f1a26ba012c4a30c4d008646d800e801b00343358006801b22cc00688b1003f003c1d784870041003618080098012100c010400980121fb40038107021200344e085cb135622c402a80b0801b00243f6800f03760bac08382e50216240400681c103d6019a006c0090fda077c4b44009800e026c00483830319002600480070cd6003c021801f001a0092021c0070cd60bac17282ef05ba) (ReplayFast.packedGroup 6 0x33ea2cdc51b171d160e0608362856b0acc2cd86f502b2350c25d85550d42160c15a8133022a077c67445838b062e1237ac2b30de312ec2aa86df8d4212b22cdc2b30b3605646a184fb097615542e886d5892e342a2cdc4bb09f6166a369c3191a8d1a4624b8b768b3715542e884ac856b1a8415a4583852e2e6c2ec8b9c890f12ec35042b594be05646a18a7680fb0acc08b82b50c6601f425d86a1090e160c29580c115bd160e0608acc890f01f425d86a1090e150625d86a10a561b02243c55515a501f603e84bb0d420304243807d09761a842aa80a7892e2d0a03ec4bb0d4201f406080a70a56340c33d8a6c814f337c33d8a6080fb12ec35085550b061a942e1804103ee0e9c34881df017a070c02f8059049e0df4041859b014e05b4069854100fa28da364c4971a1d1a465ce867b1465160e25d85550d4233a433d8a6486c7125c65e42b589760d8c15a86910d42160a361c49716551a4658e86a1164e08040e081df15e10ad625d86a1056a0d8c34886b5103a1b0624b8ae48d6b125c56746918c320ad615982b50d6a10740318690856b0acc1b184bb0d421b0427684e7056a04cc24b83d119910ad652f82b514b9131e65784c714a91b06360867b0d91181624c8cc0895b125c6644363897613ec3618363095a17441388605150509c627d84bb083a018c13846058a362cea256ca7d16421074031838715e22c941c884ac86c71b0c30281730c32150427d84bb0ba225945138a2b1452107403183870b3e0e6c1b18a228c0b1b0c30282b28d6b1ad452c46058cba0d3433d83070c0a2962368c49717191b0e27d82b309761b0c099811f03ee1b442bd8733150e056408a81d70f960522368c4fb097617440998d6d0cf612ec364c555199d1b0e3618a2d0d8f28840ac8d43145d1b0e08786c18ba2155452f46bb892e2a1235acac3045632fa243cb3d0a562ca2138c26904e2121a2c1c583103a1abe3298b2c8b072cc428b8b4885671abc15985830d6319fc34a46af8d2e0aca34ec4a10ba51a5e25d80fd890211ec32a80fd0a191a560db80e28b070acc2c1810b0d2a12ec45f89650ca61a5c5a3829716591a5e25d88bf02e6126409a8ae88d2b0acc2c1810b0d6e1a4624c8a5d164a19ec6664583893a0aca082c4bb0f7610642c183590fd20414046831085670acc25d868f917e1a2e24c849719e10ace15986868d13125c56b42b38d12123c25d849b0566125c679852b19b118ce13c84671a4a069c0ca82d70c651a2624b8653196d043e430810f1ad91a1e24b8cee8d0b125c66c4683892e2cd233fc357083234d233ec49716710ace13c84671a4a0aa415943c5892e33b21b1c64d078a126c20e848f09760d8a33dc133117919e624b8cdc8cef30bc2508c148b7b16f460c84a517f116f625184a117e916360be87fc835b13ac0d6431784ca0c5a22ac9390daa14140c38211043e0272159c4550b1a0acc2de41ad8aca06b2339c2031acd19c60fb879a8cdf07dc054466b83061fd2334c0bf0a39199e24b8c0a8ccb125c5d246638646011a330c49716b10b0e27b82c303a9162e27a839f0b16160421b838c8cbf2ffc60e85db1835194e6a1810f0e650876010821d058503161e580c48b8b125c61545518766014a22ec499186510a624b8c28854f126415343cd892e306a1c2c11103810bb60eb82ec85b30e44201856e847b01e43d9807e84430ec402941ad8946154422e8385025d04f62b284eb094614340d686f103e20f3409e8221017e162a0d6c0950a5e06b448842218946088402284290db1015e27b821b03f5011e24d84eb0aca176402384b705b208f4121845d0aa2194c02b85ba818b031411841eb8b1607ac2e2465d892e33122c4c1df10ed152e229858888030fcc2b384008a431e5405c42298452152c290465b88c216d232cc15b02b22b3a32bc4970bdd18b624c8c0e81eb03d400445ef8c5a195c2f78c008caf096c12c8c2a8c5b32bc673825f181518660ac886089731864049431f863e0d4425c461585c606521e0c3c111a50ede27a83b7082e0e32150c2a103ea0ba40b545cf86520bfa2d2c3530b9d12e619c848d06250b0620682c088ff0c8417f400d801a02021b9c48f08fe12e428e41b5836a0dcc028448b809a122c69a44c989fa00ba25cc2a50b490e261cf84ef07110f06248838c876b0fbc25c4335813a054414d82db85b605aa184c33507820ed40db83510612132417f433587820ed40db8335091a16441e083b5036e13e419b4335808613e419a43cf879e2b6c0ac8c70879f057430a8aae86c7207c1b18816820b12ec02187bb06b21fa4082845308460f3c3164655893a0c8c2ce40fd80860fcc02a845301f918de0ba87ea8c6705944aa859a8c5b0b2c028887505b6216a312c49d117d06de1a181b681c724bc071820886d70bfc1b583388c4321ec3fc45838fd210d43dd43cf86b20f3c1a08311077a0152288c25f0b050a8e073861101620734151851081df107c077461f892e30022c1c4090b05187624b8ada8c2b057c0ad8ac289f3105c27c460d972e02f4614457782ba056463e453f8a7e29f42bb8b08864f0c9c02a422b807a08aa295c2010b8509960bf826500890fe61fc852a812f0e9c04b4605874e1932207c4fb03aa1fcc2c74269881e0a94134450784f6189429284230a0e02da300c1c905fd))))) (q (q (q (ReplayFast.packedGroup 6 0x11ac1a284bb060e0eb43508c5281c7045c02c801b01c62f8c5f28059003612ec145c52b04fb1a845f8427990a22faa0fcc01b00b207e413c810517ce14942118507068631a462b846d02ea35cc5d64279803609e425d8b0d162212543128b1484f307e413c846b068a108c0d042798036016457c8be705662f945f68d2704021a745f841a182e6052c37181a083f3006c02c81f9020a2f9c0448c4883f3006c0fc846b0a4a02241b48c4906ae02340db849d0b3a0fcc28641f9822e016400d80e317ce2f8c5f286b1064214ac2d08bf1055a2e82071c6330a0e2f8a00dc01b01c611ac29284230a0e0d0c0fc846d04f212ec13e86a10d6a125c5728ae102ea06e213ec3450976056418383ad075e350c3508bdc84f307e407180890de107e6071801b0112041414281f9020a350c3434263892e2f320fcc01b020a038c0448145892e32da071c0e300b212ec350849700820eb461440f5892e3092071c01b00b20414158401b8036038c04485070b061ad425d86a10d7605cc0dc86c081c7006c02c84bb022e29e4051828b153614ac3508aa2814705cc2a18aa08037006c051808908d60d1418383ad01c6056430c8d430ae9038e25d86de8147028c02c837d01c612ec29586a10851028e051846b08460d140448507028a149419f850703f10226211827d0f6a1ebc1548089059a163a051c01b00b212ec08b837d01c618cc35080a281c7016430f40a38bda304200dc059014603d4292834301c6006c13182790b061aec2e48a950cf6288a131c28515822184540401b8a4a0d0c071833f08d6108c131835704f20e3c05d831102b2006a188c57b0036005c0af803d14b509e6292831108d5098e14282630c321a0a131cb1f0032295a07ac27901ea098c5468a790b920ad454d426384c60df60ac86191a862c0a131c0f504c60ad634b86b084f303d415a8a7904f2043c54d42b581ea0ad430c849905ba2c1215ac0f504c609e616a86b084c703d424c827881eb12ec54f8aff01ea18645fe40f58a56126460c85d9182d028e25d80a308d614942118345067e0d0c07a837d01c6098c53f8abf15a219643f74263828a07e62638b1c81c7108c3da87af04c6038a07ac52508d6141c18886848147016425d80f503f20ad405141f980b207e2145ca9d0c662a6a0fcc11705160acc606867b147503d607a80590976045c54f8aff180e2e8c3198bfd02b21a9c3f7867712c903d602c80f503f1028e0518afc856b186415a8a9c81eb12ec07a833d06760c461ab82d5036d03d625d80430826106402a83bd06420c4419682ff07f603d20fcca9f15fe18640fc414582b205146a18b2c86fb13ec13d837d08c216520a2c1730342034c373814486fb35ec13d873701710a2e57d863315f909e625d8625180507e660383c917f906860b9802c81c70aa4044405986f60f8402f805904b2145c63d80838fe2052202cc37b07c2038c352805f097601645d4852b0ded01661bd83e100be12ec0d0852b00b2016e3508ab680b312ec350837b01c60f842e181f7097601041d3852b00be2db403f80bd00b6020c0de80588343038c02f84bb0aaa314c279827881c70dec1f080e300be207428b843081c7038c1f0805f0976068402f84bb0baa31242958c6c8343149c279841c82771fdc58840e387c2038c02f813b0a2e2c4c35f83e08277017c25d8555027605ae3508b16827712ec35084bb00be15542b98c530b8601040fc813b1909016e05e83a710b202941be805a82770d3445e817d060600ac00281a1027617dc324828b09c1038e1f0805f0bb6017c07181ff0c1616846938b0881c7017c28b816b0c1a14ac33f86eb15ea2c5c1568321011a038a375c52b00be05f437546f78d422eda375c6eb09e612846a246eb956e293c34ac03d012a0d14015460d961217ec34e8c5282d712ec58685fb02d5176e58985db0d7e313a2edc05f0a5610c621884f3190910c625d841d899605aa1f0c05f07c23164218841c8a83125462f443180be12ec21843e180be0f841e48c4b09f6081c63943e187c21072233c85118fd0f8627d805f09760f241f0441d804e017c25d841d0baa315a20ec02709f6017c25d85d518d20f241038c4882d71a846364027804e017c08b84bb02d618cc2188c5882d7017c20e8b0f155e312c0b9816a883b009c02f84bb083a10c6350855518c1107625d805f09f60f8613c82070976017c27d85d10aaa321213cc5d10aaa314a0b5c05f02d5009e02f81170976009c3198c570cfe03f434a402780be009c13c40a3893a2592013c05f09760f8424e862512ca311c5858aab16c2317462f8a430dd611bc257803d0146009a1f0cc57161a312415ac4fb0bfd0ace24e859684f32c3c5578c4b02e605ae4288c7080fb150c66e405f80be0ad42a0805f0d6a0f2415a405f80fa030402f82b5097605ac33c852b0d4203e624b8cfe80bf0ad403e82b302d612ec2aa809b0d4203e435285c3008207dc1d38497172e18345ec81df00be01641be808307c103e625d86a101f105ae27d827908ce34940b68181024205ac0fb8431039d0ad615a85db0dee107425d86a101822b3440e8ade8def030415a85db083a13ec1038adc883b2b0c20e806309322b1a2edc6f7056a0acc25d86a10aaa2bac2ed8ae48def0ad42c1c49715890ad615a858302b203046a186f5892e) (q (ReplayFast.packedGroup 6 0x29428380d102be30fc4b8896d189e2da46398c87075a0c1c182837f07060f8c1af8393080e010430d84910bfe0d3a0afc0a50a0e034404d81a902be2dbc63c897d13020eb4183830506fe0e0c1a5834707c60e4c205415f82be08945ae86371695089618082331876089451f8ba706db0214133c10701a601b2119c637175e0eb410384910081057e0f385a902be08cc61d8b0701ce041a004c00905fd08ce0ba81e70466039c08382131a8508ce4288b1082bf2abc53d83ad02be2ac424a8ab483cf0d343b141a98a0e30d46268c55189616a41d6849518a2143c584815f0c6a2ea20afc7cf01ce13c40e886a900f2079c4354107875a0c141bf838306320e44201860081a3310c6298c8502ea119c55b40a5860213f403380d10332127c6a5827108fa139424381070352057c6278b691566321c5258bb30e4a1704052415f82ca121c0cc815f0466099c5b78a51177232041b0808510a2057426c86ce84cf0c0430380a584be02941028074814b02f442c814b014a100c0b680d30292168c01d853e84672ae45448a25151e2ac42d4825f010a1b3c266857e835305945ab8bf30e3e28e45d0828d010a1b3a0afcc550b52099a083c0d10602019c0cc85b318a62fc455b81a918fd0346180806701a2149c138823301a2149c138847d0602019c083836d09fa057a1b6cbe1051a350a083cb5f155231545f185a904ce041c20188590afa093c0b181f70a6614dc28183a7046a3142133cbe315522d7c05e869902ca12546288063073a0cc438a84cf0e7503ee1a6858c81a30c0403384fd01a2126c062852d01f608ce6278c7b17da2acc0d48c8681f7126c313852d09fa08cc07d815f84ce12a461e815f00ea3112133c207154d08ce34c8b5f15522f8c5d480bd092a290462882930aca0e7c39340fb840e2f82068cc4318a6081c642406788c2107c1f7856f0462018c2fc839b0732099c06883370166116c1ae806701f60db406282328c172dbc5f98859157117de5b68bf110b22ada2edc34d126917262d485108b6b0eb4020866f00a516ce1388c8c8b4f100c031459196da32345f88ab70b22166e20488588b23323412f8bf08a2f13c410343ef883e15bc11883ef07360e6428b43b7873e0dac1db458f98f615d624a8c828a932c642d48b168a2f169419b422184060882263c1790269130e12d87c0847f125c6504227874e05ee0bd86a9047e179411344b983ee07ea259c0bd052506a612f878c82b7056c03a4183830606a429744a989fa081a0afc15d02be30d2168c4bf0e5217cc15f861505a1121e27e84b8890706940df835701190d4624a8c32864b0d44192852888fb18e42d385b488c3107c08343f787ee12ca21fc1df048110c612d846e88532dac24a8b66882731842898c8486130c2428642a58536192a0e3c20d042e104c02282a5038d108626184da879f0e441d3872c81fb12fc07e421d89ee087202bc4a500ad084e0a183ce827f084c09f41a9835216ca20ec13d0cc50dae1a0836a859f0b3c3814265830a099220cc41f0391104e6ae848285d711cc175440f8946015a160c34305810fee25f8106863f0d0418f424b893a092c32a87fb05d215c2185c14d06160b143ce43e182da15221e8c49717a90e1624b8c9286ab0d542c8437d81a601aa1a7c613069d0da60ac846886230a6467942c989322f1a15dcd77087e11b2158c3a700110ab6099847c8553298c099873319c10a2e073862084ff07fc47581118222047a08cc159038204d408c8114828f1a1c0ba827f028d09f62b281f484f7125c24c8ce284f312645974269892e126468441f9892e126466341b990be1084164827b04d2103a0d0c64f057505ce0fb8d2682d708041c283d081c70354254405f892e017a03ec49717a1017e24c8cfc80b7125c24c8b40804f126459b401b8182006c02d802700fa017c0718be90a4a108c639834302ea11b46b98bae81c7016c00d84bb00fa017c350881d18ed01f602d801b18b20f8403e40278036016c587802701c6121c63b40e38d56017a051cc7501431254638402780b6006c62c802700fb141c5f4405f80b6006c625805b003612ec0448be907c214ac3508c7680b7028c02f842308d61494050805b06b201f400d84bb078a1a841a1846d0392034c071859b03be125c4758bd081c72a442548ade8147017c235808908461494050801b06c5017e060805f00360f3203ec01b014611ac29284230a0e028466f8089195a05d403e40a38182017c00d8c090792197a02dc01b00b611ac2928423014219f400d805b084611ac29280a10c3a006c02d80890c32108c235852501420d8a02dc05f00b6028c1be8a788147017c02d837d0145016e02f801b00b6030425d8bff093214ac60f85d91841016e08b805f00360304604863317fd01662cf8bf08037006c0fc805b01c6016423585250846141c1a1846d068a05ac0b98ab30bd22a3a0b9c345060e0ebc5d98bb102ba350a0b5c5ab1755016602c801b03f212ec02083ad04f9038e02d81f9003612ec0718525084602241a1846d0dae2ea2071c01b00b212ec5f183c905162f9202dc01b00b212ec071816b14f62a640b98507155606e402d416b83f2006c25d827908d60d140d08307075a05aa0d0c27908d60d1421181a101c509e6071805900362be40b9827881c7006c0fc80e30112) (ReplayFast.packedGroup 6 0x9ba1b6c3ad097a01021b2c4bd01122fa42aa8bf084d70d6c0d540298052013425f826b18f231dc5578b650b52097442c8403041215fc638833f099a34a2135c555191a2db40f58ab6844f102412e8806805300a45d78be918ee31e402681bb04d630ec2fd8201161e089c029426b955e31c45238c7718f216a425f8805093e0d3c13584550696055c5878345084200621afc52b174d0d3e6a5849f05f613fa1a5c92f1a6a106c0db4029809a12fc0dd8041074e0eb463f8bb717e21254644834b0052310a1a5ca4f0b8607dc3548b17069a05f41d58ab68053293c02684bf093e115417d8ab7162e003401e834d01a600a20f4c1e9101d0b163038ba0857715bc3cf8230831308640c48162856f107c07381c905760f02151c4e5043203bc2fe820f8c56083c03c83b901310a46218854d029509be35e8c8884a3149421181c88473310c28b8c888357039c42286a8831f039c01d81970356063c13782c5054507f61d9863483c7126c2f841db99120d845da4189849e11ba0bbc49f09c905c625184f504460f2c227413f82f20eaa080c0d3074e18aa052c49f0471020e2768d4a809b02940c4804d18ba313c63d85750d7a020a026c189009a04fc0f181010d7a0aac64041018312013409f81e3069e127c17d86bd02ca0d2c148815d0a0207f44be898116de2944428816d02ee05c43c682510aae0adc0fb80990382076c307863d06be3234080856504ce1cac366435f875a21bc183434b8d7a2ae42188a7b06960d7c086c10d03590d7e5578301156e0eb426b8a8f100a003a1a7c6bd01ba0d2c0ae846903fa2fca1a5cab91532151c0b6810d0aad0a4655781fd18f1078e09f804d0312078c1488c7118fa0aac64084bb0d4231fc3208b668557096c6b3814b03ee05b42ab429183c604fc026829109761a8425d849518ea155464441e3827e01341558c7d16ce078c1f381c317d6096c2428c80855704fc0268189093e14b4148c495156a322c0fec15d087504fe626804d03121254628849f0d7a0a4417d813e83d709742cd413f9896062435e8c55014a0c040fe82ab17520ebc26b8c530bb204fc0f54347869a16aa155cc4b0312290435e8c5515520c0440282ab04ce2c24629800f0c862f8a17dc48106560ac62b6859c801f039c04c800d001e0d6c1e942ab869a10ac18380d3074e0eb41fe8c5283fb312c0c486bd18aa0e441d083a303fa2f8c15587db17510aae5208aa9060220144a182ab16121694007c0e7001e007c3a6807885570d34215830701a60ac2148cc5515522d7c06e8be304ba169c42c404d814a01340c44267844606b2026ca4316c2316c62381651556057424a8c5f0d7a318c0268c5910a205b42ab81f70352318406c8bab010a0f7a026c57315562d8462380dd058201342698be5019602f43854189814a06241338c3f18ba31ec00d8083990e096c0414267831202941338c370522311425d86a1188615540608c3a8523096c553878d1879099e0c4801b068e062405282f318b605d44288aaa843b317c24a8c5a83cf125461e4189989a02946238c35003631545af849518a2062462581e717c6158420488591551079e0528c47186a313c00d8b5f18aa313424a8c510312312c0f38c53008e0c642eb8b091a8e2ea419485d901ce0bec145858106660aac05941e7840206a61d680528313006c1cf84ef155203745f1856110b2100c1c640dd883e018a06bcaf91632152428840a9815231fa068c81b176102a624a8c88814b034420780d701a2029406e849f0b2e06242c880a917da190c64340a9875a127c0d48b6f14a21904645823711ce02a43388bb883530eb424f85a90a222d5c3208bef00a619bc473418997d231e4109807481bb035c06880a517c6314c625849f0b2e06a206bc0d1014a0c0428380d709ee086c1b28025027e06b406e40d781a20c040e880a501ae31cc6428a4b17661c941b68b6881af034428381d1014a035c63c8c8d177229445b78085075a099a06bc301014a03440e883d901ae06240f38b6d0b520eb4083846502ca08143db41e7814a034418080d7031207440f383ad07b2127c0b282911562087424a84f115690a461d685a90b6a041c32084650aee1eda10ec4b900a5079e5278bb7075e021446d85ab00da100c1a280d303920cda0e8c49f100a086411b815f025e1cf4172819303ea09bc0e64189893e2d9463b8a4703ce2c3c0af8baf0766014c042836103ee01b41a281fb025e04b40698035092221d40da847882bf201410c80e710da1aa206bc30101a2141c0528c4f16be314c6258c55148216a41d68c4d092a3144278823707b22ea4029808503ee07440ea818904de16dc36d40d1814a034410e849b0b2e035c010815f17da31cc643829117650876052821d003612ec112cc3b0aaa310a10ec0a501a208741128c45190e0d1e0ba8ab9046721446404225814a03441128bed18e6190c6424225814a034410e822517c230ec2e48c42844b05d43e28be917e22d5c103864109e22fba10ecc3517c6314c625801b03530eb40398c5481a3029428380d10042035c0af8c7318f62ecc6a384950632011c641415f8042036c61d8ba7187a351c24a8319008e310206dc4f7040d035e010849b0c4e2d7c34c8c4b17520ebc24a8c510aca0b0c3388a408043126c10e80d7004215ac2b280da81a3))) (q (ReplayFast.packedGroup 6 0x8ca0c0cc5718de3124078c4311619025e07880b1012e113462b8c4905e630e20b9c25b07c2052a078c0b1012e053c20a841b01e20d6418f84a5064e0c4a0a7c0f106b21294189801f011a0cda078cc571892036612d80c598ce1e345564097889a31ba037c08500de025c02e40b180b2000c01c84fd009a12fc1fd84c90616100c1278ab316d221645f6406789fa09dc15780e70c2202c4208873480cb061c185814d055e053c246821700ca24e202cc0030072013406180f1000600e40268301018a05cc06c8b5d15de2d2c23b864700ce016206cc03901e2031402686470072000c02683010992049403380d903b6093c0d74173800600e427e804d01e712fc6a540c580060134062812508510316078804d000600e407980c506020fec264812500ce0364201824f0c1617dc3fe8173027612540be8c4081e713f410c8163029a03cc10740f18302000c01c804d07de191c0788bf083030134001803907de13241278180835f12540b941818072000c02683fb0806201c30540f1809a000c01c83fb080603c463f417395622fac31783fa8073000c0608039009a000c092858e814712fc0514141830e0504152412582a2049201cc0390182000a0a8c4bf076d049625f80c9024905062fa8273030e054417481af000e04a201cc0030072013427a8644821331140ff8bb881c713d42e840398072000c02680e302120496180810082130364054836101a1038e1808003009a12fc05180c901b202a46a484bf0ffa05b40ce872905360b6c14140a3883e0ea4469892306ba08ec20c40398006013405184bf01c6318462d8109024a2eac1b087eb068a05b40ce82f1091600e2092c0c90a81042615b83a90b962eaa071c0e30602042463f849502023222084c301040204046a4805307660342080c39f09de018c11a82c11a8a105c1ed83f306e5038e25f80c90a5602a2064c39f00c608d4160836b082e0ee402a40a3809a028c0118c368147013400184bf004631146218c3d01462f8412e8aa716ba125442c85a71881028e15b83a90b962e9a044c4bf021100a6402849f097e1f7404e812a804712fc11240038006013425f8c730aaa321463d85d90ae9005625f81408007008c001804d0792008c0268003003630dc351808917ca006c00a8c36804b05cc0a6400380523164026800301462c3c0128c3b0b3e191c63b4025809a12fc0128b0f069a0d8463b40a3800601340148c7918b2001461d864703fa31da002c49f07d1000e026802918f231640718c3b0c8e31dc00180fb161d000e0148c7918b20134071864718ee16a45d78a47097e01ec051865b06a62abc5b281b102822fa406480bd0cea1ff40b687290606001400187070d7206bc17740e3975e291c62c80e3155e04945878307020210aa092c219030e141437c848d024a090c19a40298736013425f80290bb2126c313821c828309dc1b24029809a00a42f68c61191a31fc20480f18136125464484f1087217da071c345069a028c2d68af48053038c02684bf01e2013425f802918c22fc413b879d123e0d940cb8954805301340a08beb17e62f9438f849517de13c401780a3049e00a20a0c3ad009a12fc1808141035207dc0c0819703c6079e3ce8955123d078e2878b0a830309ac03d414198c63204185849509e2322a071c04d01c612fc6308bb717e20426136821906161e7448f8d7f091e0422078cbab17622e8418584f11035038e2f6804c814712fc1a2834d00f6085458580d9014313c418540298afe130426d40238142038c0118029009a12fc58780a30a2630ea051c08b0145038e05080230052013425f85d9068e04ea06cc34d027502860118029009a110406c804d097e02842ec8c7481b30a2406c407f836e0cac03f40d9809a12fc11781bb125e34d41a081b11a8e0c6406c85930e1e116401c81810faa050424d84b481b324bc1a5807f893615a41b840238052008c27986450099008e026802900462ebc523807f161e0d3406c8c3b02fa09ba06cc0d902da09ba03fc4bf037608bc61d807b068a0d4c07881b1006605b40f1407b81c60852011c02900fe008c03d4197897e0b5c1718195053501ee026807b117203a60cb81e7092a292458880e91561065e58a8c41156a2934074c17d075502be07480af033a0b4c2f9407b897e0d3458884950bb22c52011c02300f60132040c4eb0ace19a203dc4bf176212542ec8bb48047013425f81bb032e08541a980f1036200cc01183a70102003403d8451049a0ffc1e14215897e34d4222870f08e611640064197897e039c08e80e3068a0d4c0d88033015a08543df86a881c712fc4978197068206c203fc04d097e022c071834d00fe0e4c1738bb9176a177c5a542e7897e08bc251822301b208f4124809908e616c41734393974228e406c816d01d70eac54c407f81c6013425f808b01a20134111850f074e0ff403f80eb049a16c42a940e3809a12fc117808b027500a6014804d073a006c044839300c231dc61d8be90b9a038c587439d80520e742dc839b18f2154463b439d809a01841cd8c7706c217341a68b0e873701341c9c4bf0dad089624f845480530134112802886cb039c308811d0f2909be1d58aae844b12f400d822506ca00561378a47155e2d9405e8275161e0d3401e83ab002a0db60b681570e5109be1b68c7f092a) (q (ReplayFast.packedGroup 6 0xa3412f82050b822942075cbb9058a2bd2072c0cf01c903a62528219061a226c1f682c7039903961078096819f025c00480cf00ef103c252854f0d5a0d64248852903f60fc410c807707ae060c43c845306de0cda067c40f094a153c3568359092214a40fd83f10432007c1eb40978162025c00d8c39001202be25d84fb1a95025e0588017187231946378009012e02bc5f38409019e065c586817d16c6191c5568c6d117a349c42c85a9026207dc12781cd09ba00bc27181ee815f025c0588017001202bc62480c7897e247c3ce81a7032a17941638d7e815f02c404b8b0d0012005c61c8c6f018e05f40578860812f002400b80b1187231bc6328b63012e2f9c20480cf155a216412784af0ca200ba067cc6f05ee312204bc0b1002e30e40048097002a09dc29a819d175a31b40b687ea812f02c400b8c39001231bc6248097018f036c63640978162312461c85a9012e18dc5d64097816230e46248175031e0d142704065830e0194248879c811f21645564017816231bc0048017016200240028b0d18ca29140478403012e114c22b84590c561c845d6890918d9025e0588a45001200146328b63012e2ab200bcc6f1892005c586817908de093c3f780af18da13dc08d40af8b5213742628c66802f31246328b6318de2ab400b8be704be166a00bc40f18da2914637815f175a1bf4042890906fe01b42018391072a14c40698c6b0ab602cc27880e50a39002600b80c10011005e05780c9002e002400d80c7186d03260648017056a0022064c0af002e002406380c9003630d4583801317c1032600d846b186a2c1c51f8345027e2a9a063c323093a14a418f81db0ba6031632a82eb08c502be00b810500110206252810a802f00240588c5718ca005c05780b1148a2c345b180c517ce004c6248081095e1b12062c0c50846023a062cc49016f0a143f740178162002400b8275015f006c61c40178162315c6328c49002e30e40ba85470bd22f9c0a58bad049e048430881f7080618a435440178162312462b8009002e02c45f38c571892023612c80c480f7128c073822307fa0f741df4017816231945228b63155a005c5d6882718da128c633885102da04bc35081f70f3607041d381d70a3e078200bc0e704a100260588009002e023403d40a3892a319a046c4bf01620c24633849518d60544064810080f70c2461c8c6f18ae0bcc624404f8612028a00bc009061202c4522804f161a005c6378c5700f62f9c12e824103c20e7c27785230103100c047407b80120c240588a45009e2c3400b8309083e023a027c023002f02c4004830918ae31bc62480f1002e02c41848c6f0612013a00bc30918de107c0a7400980f60024040801718b22d846318b0b17ca10242578c5f1556058416e8baa802f0204004808d16ca31e45238b0f17d209740098c4b155e02f401e88590aba005a046c00900f6020404680af016e09740638aef0dda076c5a540c78bbe031c12e840903d62a9c55a852b083a17da063c4bf00d2031c0b683450ffa033c5188aef07562a22067c5df04ba10240f585f701162ad205bc00900f602040468a3915f2033c1688be102ae05f407480b7125d03a619f80191531033e25f8069018e05b405bc34501d502be58c8181019d02360408009011a02bc05b8b5f00262bba05bc1eb1552181c53d40af97c62be4269846e811b2fcc58c801318a90206226807b8162315c5b18c6f18ca00245f381eb1559013e5f38c49050a01d2004c07b009e04740048a431616033461b817d15560eac1a280fd0695002608e807b009e0024523820f187602342d08bae8013047403d804f019a020451f852b0b42293c51a82df0012129c1044081821202340cb831f016e06941a28357015e105421b8055010203a20d2c4a106960c841dd40b7816e310c58b8413176d02de110835e815f0d5c1048443071d02360cb84bf034a0d141ab8009041206dc0e484a7053e023417e83bd01a60c5424780af027602dc2158ab6815f100428e4009834a0d5c18f8415015e0cb402a8321077a002205bc2090392110c06980b70856093c69b8aa6834b0d2c19085dc82132c64067cc4503b6042469340cd894a0c7c034808706ae06941cb81b1082a033402a80cf08fd06c60e48208834b12940438357063e06c4104841500aa0c841de81a48363120c1de81b68303129458c8a5100d2021c55c814182da0d141d5411d80f6013c056c4bf0ba901ee02784bf016231bc62b8a4518ca2d8c03d8b0d011e100c20d8aad012e30e429584af18da1764635409781622c340478403097e0e04257839118d6022c1b58c6d06ba15f4497833f18ce133400c408f841234d419f8345155a00641b683aa80f702c462b80971872060420a8141097e01ec07383530b4a04740d8803302da02b4090808f0ddd0606104834308da05062d08bac812f12fc0c385f50b7e0d4c0d8859901ce0502027c0970162060410a81910402311c5218c37161605d46b6813112221274191804f096e09340f24201843a290461a8b09155205f41d58d271ae60d141008ba905be314a10ec1af04b60a420edc31f03b6025210acc5718de312461c85e7161906060588181041f0c7c191850d012a19541ab81e305d60f5c02a81b7027a105417f83a5071d078e18f81db85ba1a3416a824a835f315458c8ab902f2) (ReplayFast.packedGroup 6 0x7e006800f003e02c424b840f195e2b146008ccb03d62dda00fc0b1001a103c007801f0162125c24c80310812236c0258ae304ce2a4a018c497054e0434605401f892e30ac3988ce6801b003400bc017001e0a1424b8cb7182601d467a400d801e00341ec849f003e059401a401f893e024405881650066125c0b28053075a00c400f80731995007e2e4801e80632e940e58b59007628f200fcbdb14ea2e64573808502b21b2a006c8050086127c007801f0432155c0fd818b09220114006835b006205a200fc0b1003e1bd424b8ce1184a34345c981eb15c1007e058801f00ab125c60d8cdd0e6232f200fc0b1003e125c029cc2915ca3324689804b82b201d200fc0b1092e012c00f8c01195e089c665404b95422b3c1138ae6803f02c40ac85ef0291003e00f8017078a003c207801f093e057c048801707b205941428263092e33cc5348b89076200ea00bc01718d1007e007840f02be0f6400f4043893e19aa01fc3f70969007e0af849f0162103c0b2801f006a00ce24f8032807702143654033892e09a45c98d0b15c22f5453782fb075a158c019401f82ca057c24f840f003e00d6058849700be2f4465e8b8d19fe29ac17d83b3042600ce04280930d95007e0b2815f0162103c24b801f16ee2d445cc8205172e0ebc2d4810703661eda00fc15f093e007c201803311ce236c03740338836100c24f840f09220cc40fd81f700b200ca00fc15f093e007c473833d051201ba00fc15f093e103c24881fb03ee007c1ad8353065e00ce24b8499006600d40378d0f075e014a01ac0bf05fe0c646a385b517b100ce6898bdb10e229d200fc49f066e0be402587d50529003e0198035001e01ec349849f006602c400f806d00aa16943c8844b07ca09a2007c033001e00d63438c68801f00cc058800f093e007c033803b02da00fc01a8cb110a22b4201fc6d5092e2f5466286731a1900ce00f8033050a0594246805d00ee0d6c1a9833300ce010c349806d006216ec1ea812b07ca19b429c803f0f461e8426a879680ef01dc349805480ef01fc03b8cec80ff125c000407799ea33645e6822119e500ce019801f803e01c624f806d069d007e00f835b0b4a06dc2f5401f803e06dc19c403389221234007800100661a4c036805506b60ccc3c883d500860f942ac80d303ee017c038806f8932125c5eb4055891a01b400f85bb00fe0cdc20a805480db12042b4832b0b3901564a5805507ca0ca44664033801e00040338033092e340465e8bd119ba19cc67f4067891a0ccc02180ed0062109a019c00f091a000400f8499092e00cc17d81b7066e100c20a805500b30ca441682fe806b2b3c09a8cae8067343c5eb8ce304423442007c05d01ce010c20a841b00f606ac108821f00b2003c01a835305c6014401981270246352c143828f09fd01760738043091a0ccc1ee805980f60a2c240800e80771e2c01d400d867a0ce421a842508b20032025c037036a04aa021c0b9039202cc19d829d091a0af4140403585021482012c03b006a161c19b400d88ea0d6c43e400988e211ec1e9800c800300240008025018600041848059008630e40258c48808700041848059004a00240dc8be716c629140218bad00ba100c037405d901a0f3c2b74043800205dc004402580b200041848b63001201740368001061201640338b0d008630e402e800909fa0092033c05d00020c2402c8b630012019c036c06d17cd01be55680bd10b20bb4149406d89fa0c2402c802f07f6093c201808e80cf00041848059148a2d8c00484fd029a0abc03381f703ae01bc5d6405d80b200041848c49008630e4025c00109520022021c05900020c245b1800906120164637819918da16a427e8a4502ee2eb402181f70e0a07540eb824f00ba0b64403404386121e6c0378533074e142411a8c6a8003002404b8001013e002404b8001009612fc0218323093a191c47380fd04961114187406b8b3a0fcc23140018012025c15980008097000400480970096019605680c6809700040048065019a025a000c001189631e40258be900d6181c587406b8002012c5f48c4b18f2025c004807705ee30ea025c0011896012c5878179012e2abc34a8a46809700240008c4b18f22d9404b804b187605d4103848f09ee0d5463b87fd0fd60d141458bae8097291c252815f081e035c1aa8baf18ee0d1404287fd02da14bc36c861703ee0df40194001812e033c07281910096000461a404b80da033c072804b00d602ec0ba80091ada2184693846f0f8a08b40cd825304ae24ec49f860f0c62036c27b85fe81b72fc438f87fd09ba0d2426281a281770bdc57c406d8012025c06780e5009601ac58c85ff09ee03a40ed80ea80d731145f08607160d012e067806b186a03940c880970003290418f8b0902fa0c8c32a824d0096000445e406b819e0394035806d0c6e002406d8c7f092a08e2036c0cf01ca06bc035800901ca025c06d817503b62bd45db8bb110c216a426284dc80d7002404b8b5d160e28fc237824f03b62e9c042806d09ee35ac0ea81d703ee0a4c03580bb0dc901b662180f10762100c36e806c81e3242462140e9988a18dc64640e5889a025a06bc4a5037e007c38b40cf81ca033c04b8009081e03a406b8c5518a62f8c31f8ba881af002404b80cf01d2103c07280eb0b220ec406b87ef08de)))) (q (q (ReplayFast.packedGroup 6 0x99c1a685ab179100e633c849719c20554672402d803201ca014c27b0033006400780dd0052006401684970d7a2d1412d87c1150900b60148019092e2c8c029800f092e003459c84bf011612fc24b8b43069e0eb440c834a8053006401480dd001d00a60068029003200b424b803d04b61af4680402d80e2125c01e825b1a1a1adc25d85550946342a014c029092e32f400c802900ce125c0068cc50a1e0eb41d78cc904ce2f12014c02d0032003424b84bf011629ac67f8cfb15b60d341d5836102da00a45e8402d801a006424b802d097e022c25f84970aaa010468583af15ca0d345ec8039005100b625f808b097e15545394019801e006424c804f090a01a40fc401980b6017c00c800d001e004c016849900d3125c688825b10ca2e52016c0710a4a0cfc105849915d1006624c8497198e127c00c8b9480271264034400f80d6003c009862d15fa1af460681430cae11ba009c00f005a004c03586bd1666097c3e08a7e805b00b4006801300d6003c04186bd012100b6009806b001e003435e8497011a021c0168ceb0c8633a2046c08b0c76181c670408799be131c566402d869a05e42eb86070fde176c0aa854309c200b40d0819e80d7003c0358b1d010e00340078027097e2ca404585551661021e007827880d70034007806b010e023465680831961023604684970d3d023604585551969021e007862300d7004c007800d004e12fc045849719ba17b4672402781820492009c27b001f004c0138013001e1cc42bd4013802601ac043803d04b61af42e2408780d6004c0078499185a07b43f7406b8026003c30f40138e62004c007800d00d61974041c1370a1d01ae24c849f16f614b421f8cd480270034007801300d6020c5ff82ab0d7a308a041c00d0c3e01c404181df16b5020e03881c304b61af46184071869a05e423781550b561384070802c80d70a9c009c06b00261cc403881df16f101c612086bd19a101ae39881f88027004c035807116ea10fc35e8cc280e30d340aa85ab0d7a01c40ef8b7d04ce2d32038c1c1048207dc0d68cd680d7004c255824100d60554302406b893233543598cd280d3125c5384053897a020a015c5d91851009624b8b94801f00942c280250cc2127c007825d038a07dc012812f02da003412081dd03b2125c5c9834d09be138401585af0169009e24b8b00801f003c00b8025893e00660ef81c1038607dc127812d0be604c40ab8114801f003c2c2849f03be12f40e1824f004d003e00c800f093e12f4029400f804a127c0ef81c103ee003a012c49f0049014e24c8545117e2e42012c019004a077c2a286090a15009624c85450ba618240e08bd30406341a00cc00d093e009412784bd004e126400c402780a6055c0a94025838634b40ef849f003312f43ef8609173605545cf400f825e08f4124809908e60fd41e3400d801a003c02a400d801e003400780190002321c5898a4b156600941558c4e801f009c3428027001e1a0a02ec681011d012612d803d82260522007c00f0556009c3448027007a125c34084970d16023c676403d804e125c3408cb7092e003c013868b0bb229a401e802719e6127c00c8cef0b5208845e68029030a05fc5c4853d0b6e01240ef869a801f009c00c800e804f0064013809500ba0fac13d4025894a0092013c02700d601a426186ba80d30064034406b804e00640358173012a017424c83eb1a2901ae218806980ba04f4049405d864a1294184832303b610b423184e9114e01c2013c4a506120c7c191850d012a076c2ce835707e60f5c09e853b1a8a07e2012c0690282021a00cc025003201ac62b402580321a14370827b003301ac00c802716190066012806b00ba2ab40a18a45011a2f9c292828500310176035805c80330cfc00c4025804a027c0008c4e813f0ad402a409b80022da2012c09b004a01ae18f84a5061212ec26583230a1a02540f184f300d5026e15a809a804f1af4013409b893e12f4347403982da0eaa012c6bd0abd008e04084a3000614b401c8025012e008c6574097892e02c2048cceb00962b4201cc09f0072026c0a18003010205c401284a3012e059432c8091081a0524065825f03e62f2c5c3886314cd027e0018081004a00e404b841f0ccd025e27a826110ce0e3438883b506a60cda012c0030102128c29680b10046025c04084a3000600940fc4097812e02c404084a30006130c24b8499004a2b8a04bc0b10102128c00180250127126424b8d10811f13bc6a540818102000c18484990072028a040c0810006008c184808f04f6000c06084971a22343c663825b10ba2f5c15b8731184d023e01c8c6a8103127c001802589de124c1cf82fb0582169403d8337004a0e2422f81b680f70cc42e784f8801b000462e4003801a02040068275000601ec006407f89321b2203dc4bb081e13ec24f8043038e07ea03bc0b100a901ce24c84970d7a338a033c6bd03f1017635e868a80b305146244055800231a2029c1df0f921db2022c497198d000e0228003001a1af402f4045801a12ec3ef849f008a003435b84bb0932125c687855519e101160268c690192315a01dc00118e500d60008c868067125c6654031892e2b8200fc49715cd000e0018c64801b00340028023001b11340064017892e2e62007c49719e9003600b801f01620034007840f00a9) (q (ReplayFast.packedGroup 6 0x1040bd40a79956125c62240a3892e2aea04fc00f004902760138c9a813312fc24b805f0bb214ac67f40958bb22b92049c0551172344a03fc49700fe009200ccba700460062048c00f0111023624b802a80f700045f64025804a12642144025804a2daa019c01b0065018e0078078806300c46234027811a003e03180270ae6003c03d848d05f5009e049800f01ba0b04048802709de0e7c031838b0662105c199800d05fe0ddc1654091804e0e7c17a82370081009e04984ef073e009c031838b077201ee1cf807b001d009e048809316e60c2464f8bc314a603740138cab17f62af464884b302ba1e340eb8469049e04e464b4093873e0e1a048c01b09de0e7c007848d05f601ec1c6408f8932021a046c495011101f61bd86f300f9022e3eb8c9a8113329c24b8c40810f02c461c40858fc20fe42b840838af200ea040cd0f184e190c678407f8bb22e5a002c00d045e0014020407d800630d201ac1bb00e5005e01a801700fa0a640398033006a005c03e829900aa127424b85c719cd01f601a8055083a125c6894017802e00d203ac07500fa128c00185450612008c345858b000500e618f84bf099600e432a407d80ea12fc2ec80798932125c653407580ea01041c24075808201e4020807509a20c2411f8497056a076c5df8221195501e624b8ca480eb010426880790932125c03a8c9a80f3125c2f68c9a80eb32840138ca680e701cc03c8075021e1aba03cc44d006101ce03a80310932125c03c8133089a01f428d861900e62d1a03ec10f150901e6226810f0d8d01ce278807280eb00c4026c44d007500c6018804d092e0aa2026c0310286013462b403180ee00c4329849704d229bc27880748063194c0184075826601ce3e087d1023d002e09980850016011a038c0bf06e501b61848bcc80d7039c03c406988e60d6c1a54067897e079a030c49b00d9017624082b080b70c2423140138026111a02bc05b027501560498d4880a701fc054404f800630ea011c02300190106040800c8007000c006403b80760004589403b805a00ec00680410097000461f40418162015400d804b0082013c0008c5d097e14ac64284eb0942124a027c4f1000200d45b484bf06162fb42048ab3097e0c2c5f6843910b10106025804f000200d40208c5c809f000462784f10bfd012e000858e808300042f38c4e807314ec286400f89de0e7c031849306d60b041b9854b04690036007800d005b0c2403b4019975e0c245d6400f801a02c400c8054801b00b4006800f09fa016c24f8d4b05f6018c1cf807a805b00340078177001e0034016819900cd00b6020800d001e00e40b7821b02c6093c016846f07a100e6016800d001e0104138803902ee0f4201cc1890cca05e4237825f026a2a5a016c0410072003c0068499092e00b40278bc4805b00b40138bd680830034007804100a6086c0b1824f08de086c25180c105861594134404180c2003400783090082014c01c800d001e015c1d383b30c9a0174217804a80bb08d422e405784e2143c07a804b892e34340258ae080a7014c0068199001d014e029800f001a015c23084bf0959015e006800f00ba0e9c118840300a6015c6028ac902c22df202bc039001a003c264824f0156015c614405d8072014c02e850f199d0176006800f07f61324201824f092e02ac6144057804e0d42029c49700720184006800f061201042f18ae1198a30941fd840302c22e4a01cc039001e0c24131804f8546003201cc00f018200e4030800d001e014c02b8069009e0172034c00d01de107c2b780670dd210cc10d82c3048e14640fa4067883e15bc18485a307320cda02ec3090332306202bc309033232ea029c3fb0992100c12780ab07f6107c27e81170b7a351201cc00d001e03042938061061200e4020c41f0576168c19b8167083100e601c83090082013c60a8179026a2a7a027c309092e013c0ac87ef00ea33da027c30915b2181c67a40418612126424b805d197100e627e80f2805b12fc0448219005a123c01783670072010412181288083022410c826d00720274094402d81120864097812d047a09241368316805312fc050400f805219f4016802900820034007804f03a201f2027c04f09ee086c0ea824f0dea11bc1b1404f8dea0d341b080f8801f00b40148041001e00341e6804f01aa014c52c8cbf069a10ac5614053885e33ec0ad8d04809f125c02f823717a100e610c8038808300a400684bf093e239c02f403984ca091411e4029807200a4016804f014e003424b8041068e342a027c04f00720034029849700b608dc57b4053801a127c2cb802d060201841ec849716462cfc5a285a90b922c041d681650a7e1edc1678106809f00b40068497093e165c1d685550922013c02982370a1e2f52029c0df00dd013e24b8499075a143c182838306fe0c1c07f8a6f1406343418d831d080a11246af81fb03ee21c201cc00d081e00e40164041892e01fc11b8bd88073003424f84bf11ce17b403f402d805a00643414029801a086c27b843d03e2155c1728193059a0afc0148d16805b00640168499092e33bc006849f016e1a044738cb8805b127c00c800d097e239c345402984fa073a00cc325094a003404a832300ae076c062400f815e003600680b100321b0c014800f01ba00a400c800d005a00e433c849719c2) (ReplayFast.packedGroup 5 0x3c3454007800e005425f8005003600ac012801d005e004400b401d803a00ea017c10304d10096012807a8057001408b8064804b040c1534011897e0054003800100560044204802480570c24081805e802312fc0818010804b00540038025000a045c42c824f0be606740178955091e14540cb4007802a001c25f80050036009403b868b092e13c4050800f19ea2b5c0178c1319da093c2cd4015800e12fc0128005002a007424c84970baa33c466c85d90621007625f85d500ed0056002803b092e12640128007097e005414c876d03fe007467885d919e5007624b803903b62f6200ac03b092e09ec66c8ce1165617640ed817d19ca1fac5e440078056001c00a4011892e0632003c02b003a004401280b1000e017c1fd84c90806093c42c82a6800f12fc0028117123e09dc03382a105ae0b840cb8d7f06ca001a015c01d0022001405884bf0036009400784f1014200bc249824f0056125c67d8d011836176442c8cff080603ec19d8d3512462ce41a1835b0b4a15b4038402b801e1874058401d803a0044015800f000a0264058402b803a003c00886790161007600880b104f612fc002805f01c614ac02940158162025c0c640118162125c008802b031a02c2008c02b0082025c00e800501620c0425f801b093209a402a80570022014c040801503fa01ba00ec005003602c41808117003a065c033849900aa191c0404041808200ac13d80b0808300ac00280b1003600942958499092e014c134805500c207ac0098c2704560d2c02b835b0b4a06dc2f0402b804a0dec00280b1097e006c027807500fe16842958497012607ac01585d9000a02c41808d0b17b229cc115876d168607dc0348041107a01aa03fc005016212fc1bd83010036125c6738ce10bb233941d686430b52143c6058b2b0a6e07f403481f703562f2203ac4bf092e0254002852b159d013e05884bf09e20284017824f009e01d424b8ae115421764204880715c901d600280b10036007a027c4bf000a02c400d804f092e1554049404f804a13c4017824f0b3612fc05080b10bda0232012c0050136006c0278497097e01d4012807f173214ac5c180a10c862d6203ac4bf000a026c24b802517262e242ec84cb0baa076c2788af30452349a027c09f0da2026a025c37509d100a604484950095009e0488309011d001601380050052003c044804b893230f2013c005004e00a6014804f005208fc002c4bf000900a6014837b000500a60258075092e324c02584990112125c1e484f10052029c017824f17ee2aec2cd8b7080eb012c0dd80748157126424b8089001e3282054c55509a1020e3f780828083))) (q (q (ReplayFast.packedGroup 4 0xe1424c80890e62125c55d8bf70f82093c12d80a7097613b421182510d4211942ca4013801a000c045801b002601cc0a380d918dd004e003805880231f043e881a8801f000c006c00d0026058c38280a5001e004401380b1002600d400381f88027003c0088023002a00440098c94802b00440098007061201cc2738030801b0044009800701620054006807309cd005600880b1000e003c006803503f1003600880b1001e01e40088023001e0664106800d0086085c0bb849f010a0054228801700a20fbc07b4017865212c43fd8379006d005601f804b096d004e00c80b100c602c40098007001e07e2009c0150162003c024801b00260adc00b829706d22bb200bc01b154a146c6184015802a02c400b800f000e043c0fc40178162006403140138376004c01180108027005c00983090139005e00b81ff003a004c1848d67004a213c15c8b62804b006c184800f19f100760098309000e312424c800f1971004e00e800f00250076007801700520ab405840198376008a00bc0070032005c00782c88033009400c801d001e034200ec01b0932003c2c48bde803306ec00e802306f60062012c1bb003a008c1bd80250033018c00c40259696006c0248b54803b0c24036800f092a2f3a00bc007061202c46244015801e015a008c02d0612) (ReplayFast.packedGroup 3 0x19ec5914009801200440fc40098cba160c004800d000600cc00240098016003400a8003000a004c0dd86910912125c1158cc91646190c4198c01178a039c004849908da011412a8403100e093c0f481d2801707e424b800d0006001400d802116ee2f140058a5a802b00341b1400b801a000c005800480230c8c20e849d05ba017402d4005892e00146478015092e2aec24c8089002e125c65280a709e2001464780ab0032004c0088ca90042011c3698bbe8033028c055801902b2125c24e8323194a180c0414019800a01f200bc00d0036000c25d8625010e08fc006801b000612ec312808709da17440548012802b)) (q (ReplayFast.packedGroup 2 0x1401e81bd0221002e0008007000a0464001400980360012003c00500e60002002c00f000a000e058804d00250006003800900060002004cc4f0007000c24b800a800700340048003000a006c34884e702d609fc432849703f233245e2824f0bde011c2ec861106520ccc145400b801a000c0028cc514b6) (ReplayFast.packedGroup 0 0x38001000601240018009003e002c00080070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23035 : (runProg 6 (evenMask 217) (s23035,get4 s23035 0) p23035).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h66 h74 h98 h101 h116 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u82 := (R u98 (R u66 (R u65 Z71 65) 66) 98)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u163 := (R Z3644 u196 196)
  have u169 := (R Z3703 u200 200)
  have u183 := (R Z3820 u196 196)
  have u187 := (R Z3852 u196 196)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s23035 := ⟨⟨⟨⟨⟨⟨Z158,Z5607,Z158,Z158⟩,⟨Z1375,Z6652,Z1375,Z1375⟩,⟨(R u112 Z2287 112),(R Z7429 u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3595⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z5887 u74 74),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1514,(R Z6892 u70 70),Z1514,Z1514⟩,⟨(R u112 Z2481 112),(R (R Z7560 u82 82) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z4779⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6198 u74 74),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,(R Z7077 u118 118),Z1765,Z1765⟩,⟨Z2946,(R Z7826 u118 118),Z2946,Z2946⟩,Z5075⟩,⟨⟨Z1177,(R Z6399 u82 82),Z1177,Z1177⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z7241 u74 74),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,(R (R (R Z3130 u53 53) u57 57) u189 189),Z5293⟩⟩,⟨⟨⟨Z309,Z5703,Z309,Z309⟩,⟨Z1404,(R (R Z6713 u68 68) u70 70),Z1404,Z1404⟩,⟨Z2340,Z7472,Z2340,Z2340⟩,Z3762⟩,⟨⟨Z628,(R Z6026 u68 68),Z628,Z628⟩,⟨(R u96 Z1556 96),(R (R Z6941 u70 70) u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u113 Z2615 113),(R Z7613 u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4854⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z6250,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u98 Z1846 98),Z7111,(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R Z2996 u114 114),Z5127⟩,⟨⟨(R u32 Z1218 32),Z6444,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u98 Z2176 98),(R Z7293 u82 82),(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3182,Z5439⟩⟩,⟨⟨⟨Z359,Z5744,Z359,Z359⟩,⟨(R u96 Z1446 96),(R (R Z6794 u68 68) u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2388 112),(R Z7498 u82 82),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3875⟩,⟨⟨Z678,(R Z6094 u70 70),Z678,Z678⟩,⟨(R u96 Z1601 96),(R Z6973 u70 70),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u50 Z2745 50),Z7670,(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z4929⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z6298,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨(R u101 (R u98 Z1951 98) 101),(R Z7164 u118 118),(R u101 (R u98 Z1951 98) 101),(R u101 (R u98 Z1951 98) 101)⟩,Z3035,Z5182⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z6498,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2226,Z7330,Z2226,Z2226⟩,(R u48 (R u32 Z3274 32) 48),Z5506⟩⟩,⟨⟨⟨Z512,Z5833,Z512,Z512⟩,⟨Z1488,(R Z6832 u68 68),Z1488,Z1488⟩,⟨(R u112 Z2435 112),(R Z7520 u82 82),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z4746⟩,⟨⟨Z747,Z6142,Z747,Z747⟩,⟨(R u96 Z1648 96),(R (R (R Z7027 u70 70) u118 118) u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R Z7723 u118 118) u119 119),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z5058⟩,⟨⟨(R (R Z1142 u70 70) u82 82),(R Z6352 u82 82),(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,⟨(R u48 Z2038 48),(R (R Z7204 u74 74) u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3077 u52 52),Z5242⟩,⟨⟨Z1316,(R Z6584 u118 118),Z1316,Z1316⟩,⟨(R u48 Z2249 48),(R Z7398 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3399,Z5558⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z5655,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1383,(R Z6682 u118 118),Z1383,Z1383⟩,⟨Z2314,Z7437,Z2314,Z2314⟩,Z3617⟩,⟨⟨Z588,(R Z5958 u68 68),Z588,Z588⟩,⟨Z1518,(R (R (R Z6903 u70 70) u74 74) u82 82),Z1518,Z1518⟩,⟨(R u112 Z2485 112),(R Z7564 u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4794⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6220 u74 74) u119 119),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1796,(R Z7083 u82 82),Z1796,Z1796⟩,⟨(R u50 Z2961 50),(R (R Z7843 u118 118) u119 119),(R u50 Z2961 50),(R u50 Z2961 50)⟩,Z5089⟩,⟨⟨Z1188,Z6406,Z1188,Z1188⟩,⟨(R Z2130 u97 97),(R (R Z7260 u74 74) u118 118),(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3147,Z5305⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z5707,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1409,(R (R (R Z6727 u68 68) u70 70) u119 119),Z1409,Z1409⟩,⟨(R u48 Z2351 48),(R Z7481 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3828⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R Z6042 u70 70),(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1560 96),(R (R Z6947 u70 70) u82 82),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u116 Z2671 116),(R Z7625 u118 118),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z4901⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z6268,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z7121,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,Z3005,Z5138⟩,⟨⟨(R u96 Z1232 96),Z6452,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2191,(R Z7308 u82 82),Z2191,Z2191⟩,Z3222,Z5459⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u70 70),Z5748,(R (R Z400 u68 68) u70 70),(R (R Z400 u68 68) u70 70)⟩,⟨(R u96 Z1456 96),(R (R (R Z6801 u68 68) u82 82) u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2403 48),(R Z7503 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3880⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z6106,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨(R u96 Z1605 96),(R Z6980 u70 70),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2749,(R Z7680 u118 118),Z2749,Z2749⟩,Z4939⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z6306,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1987,(R Z7168 u119 119),Z1987,Z1987⟩,Z3043,Z5186⟩,⟨⟨Z1284,(R Z6514 u118 118),Z1284,Z1284⟩,⟨Z2230,(R Z7348 u118 118),Z2230,Z2230⟩,(R u112 (R u96 Z3300 96) 112),Z5526⟩⟩,⟨⟨⟨Z531,Z5848,Z531,Z531⟩,⟨Z1499,(R (R Z6851 u68 68) u118 118),Z1499,Z1499⟩,⟨(R u48 Z2461 48),(R (R Z7535 u82 82) u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z4753⟩,⟨⟨Z762,(R Z6154 u119 119),Z762,Z762⟩,⟨(R u96 Z1652 96),(R (R Z7031 u70 70) u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z7728 u119 119),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z5062⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u118 118),(R Z6366 u82 82),(R (R (R Z1146 u70 70) u82 82) u118 118),(R (R (R Z1146 u70 70) u82 82) u118 118)⟩,⟨(R u112 Z2058 112),(R (R (R Z7211 u74 74) u82 82) u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u116 Z3086 116),Z5258⟩,⟨⟨Z1340,Z6594,Z1340,Z1340⟩,⟨(R u48 Z2259 48),(R Z7404 u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3437,Z5564⟩⟩⟩,⟨⟨⟨⟨Z263,Z5671,Z263,Z263⟩,⟨Z1394,(R Z6692 u119 119),Z1394,Z1394⟩,⟨Z2328,Z7442,Z2328,Z2328⟩,Z3680⟩,⟨⟨(R (R Z612 u68 68) u74 74),(R Z5978 u68 68),(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u32 Z1523 32),(R Z6925 u70 70),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u113 Z2515 113),Z7577,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z4806⟩,⟨⟨(R u50 Z898 50),(R Z6228 u74 74),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z7090 u82 82) u118 118),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2976,(R Z7847 u118 118),Z2976,Z2976⟩,Z5098⟩,⟨⟨(R Z1197 u119 119),Z6422,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z2136,(R Z7275 u74 74),Z2136,Z2136⟩,Z3155,Z5345⟩⟩,⟨⟨⟨Z346,Z5730,Z346,Z346⟩,⟨(R u32 Z1420 32),(R (R (R Z6750 u68 68) u74 74) u82 82),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2364 48),(R Z7485 u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3832⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z6066 u70 70),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1575 32),(R (R (R Z6954 u70 70) u82 82) u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z7639 u119 119),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z4906⟩,⟨⟨Z989,Z6282,Z989,Z989⟩,⟨(R u101 Z1905 101),Z7126,(R u101 Z1905 101),(R u101 Z1905 101)⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5144⟩,⟨⟨(R u96 Z1241 96),Z6468,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2205,(R (R Z7315 u82 82) u118 118),Z2205,Z2205⟩,Z3228,Z5480⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z5788,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨Z1471,(R (R Z6805 u68 68) u82 82),Z1471,Z1471⟩,⟨(R u48 Z2411 48),(R Z7509 u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3885⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z6118,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u32 Z1628 32),(R (R Z6988 u70 70) u119 119),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2754,(R Z7684 u119 119),Z2754,Z2754⟩,Z4969⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R Z6330 u118 118),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u101 Z2004 101),(R (R Z7183 u74 74) u118 118),(R u101 Z2004 101),(R u101 Z2004 101)⟩,Z3047,Z5203⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z6522,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2235,(R Z7378 u118 118),Z2235,Z2235⟩,Z3331,Z5534⟩⟩,⟨⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5856,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1505,(R (R Z6875 u68 68) u118 118),Z1505,Z1505⟩,⟨(R u112 Z2472 112),(R (R Z7547 u82 82) u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z4760⟩,⟨⟨Z767,Z6166,Z767,Z767⟩,⟨(R u96 Z1656 96),(R Z7041 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2928 113),(R Z7788 u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z5066⟩,⟨⟨Z1152,(R (R Z6387 u82 82) u119 119),Z1152,Z1152⟩,⟨(R u112 Z2070 112),(R (R Z7222 u74 74) u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3101,Z5263⟩,⟨⟨(R (R Z1357 u74 74) u82 82),(R Z6634 u118 118),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R u112 Z2273 112),(R Z7409 u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3462,Z5576⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5693,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1400,Z6706,Z1400,Z1400⟩,⟨(R u101 Z2335 101),Z7459,(R u101 Z2335 101),(R u101 Z2335 101)⟩,Z3758⟩,⟨⟨(R (R Z617 u68 68) u74 74),(R Z6002 u68 68),(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u96 Z1546 96),(R (R Z6932 u70 70) u82 82),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7598,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z4817⟩,⟨⟨Z941,Z6242,Z941,Z941⟩,⟨Z1818,(R Z7094 u82 82),Z1818,Z1818⟩,Z2988,Z5106⟩,⟨⟨(R u32 Z1203 32),(R Z6434 u119 119),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u98 Z2164 98),(R (R Z7286 u74 74) u118 118),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3163,Z5422⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5738,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1432 32),(R (R Z6779 u68 68) u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2378 112),(R Z7492 u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3861⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z6084 u70 70) u118 118),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1580 32),(R (R Z6958 u70 70) u82 82),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7657,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z4920⟩,⟨⟨(R Z1014 u52 52),Z6292,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 (R (R Z1920 u69 69) u97 97) 101),(R Z7153 u118 118),(R u101 (R (R Z1920 u69 69) u97 97) 101),(R u101 (R (R Z1920 u69 69) u97 97) 101)⟩,Z3026,Z5152⟩,⟨⟨(R u96 Z1247 96),Z6484,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2219,(R Z7319 u82 82),Z2219,Z2219⟩,Z3260,Z5499⟩⟩,⟨⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5814,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1483,(R Z6822 u68 68),Z1483,Z1483⟩,⟨(R u112 Z2431 112),(R Z7515 u82 82),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z4735⟩,⟨⟨Z737,Z6126,Z737,Z737⟩,⟨(R u96 Z1644 96),(R (R Z7005 u70 70) u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2807,(R Z7700 u118 118),Z2807,Z2807⟩,Z5028⟩,⟨⟨Z1101,Z6342,Z1101,Z1101⟩,⟨(R u101 Z2016 101),(R (R Z7197 u74 74) u118 118),(R u101 Z2016 101),(R u101 Z2016 101)⟩,Z3051,Z5217⟩,⟨⟨Z1309,Z6530,Z1309,Z1309⟩,⟨Z2239,(R Z7390 u118 118),Z2239,Z2239⟩,Z3339,Z5539⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),Z5869,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1510,(R Z6886 u70 70),Z1510,Z1510⟩,⟨(R u112 Z2476 112),(R Z7551 u82 82),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z4769⟩,⟨⟨Z774,(R Z6182 u74 74),Z774,Z774⟩,⟨(R u98 (R u66 Z1751 66) 98),(R Z7068 u82 82),(R u98 (R u66 Z1751 66) 98),(R u98 (R u66 Z1751 66) 98)⟩,⟨(R u113 Z2936 113),Z7795,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z5070⟩,⟨⟨Z1164,(R Z6394 u82 82),Z1164,Z1164⟩,⟨(R u112 Z2076 112),(R (R Z7234 u74 74) u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3115,Z5267⟩,⟨⟨Z1362,Z6642,Z1362,Z1362⟩,⟨(R u112 Z2280 112),Z7421,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3510,Z5585⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5648,Z159,Z159⟩,⟨Z1376,(R (R Z6675 u118 118) u119 119),Z1376,Z1376⟩,⟨Z2295,Z7431,Z2295,Z2295⟩,Z3614⟩,⟨⟨Z565,Z5907,Z565,Z565⟩,⟨Z1515,(R Z6894 u70 70),Z1515,Z1515⟩,⟨(R u112 Z2482 112),(R (R Z7561 u82 82) u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z4784⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6206 u74 74),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z7078 u119 119),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u50 Z2957 50),(R Z7828 u119 119),(R u50 Z2957 50),(R u50 Z2957 50)⟩,Z5077⟩,⟨⟨Z1180,(R Z6400 u82 82),Z1180,Z1180⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z7243 u74 74) u118 118),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,(R (R (R Z3131 u53 53) u57 57) u189 189),Z5298⟩⟩,⟨⟨⟨Z310,Z5704,Z310,Z310⟩,⟨Z1406,(R (R Z6715 u68 68) u70 70),Z1406,Z1406⟩,⟨(R u101 Z2341 101),Z7473,(R u101 Z2341 101),(R u101 Z2341 101)⟩,Z3763⟩,⟨⟨Z634,(R Z6030 u70 70),Z634,Z634⟩,⟨(R u96 Z1557 96),(R Z6944 u70 70),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u113 Z2616 113),Z7616,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4868⟩,⟨⟨Z967,Z6252,Z967,Z967⟩,⟨(R u116 (R u98 Z1847 98) 116),(R Z7113 u118 118),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,(R Z2997 u114 114),Z5132⟩,⟨⟨(R u32 Z1219 32),Z6446,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u98 Z2179 98),Z7298,(R u98 Z2179 98),(R u98 Z2179 98)⟩,(R Z3206 u118 118),Z5442⟩⟩,⟨⟨⟨Z377,Z5745,Z377,Z377⟩,⟨(R u96 Z1450 96),(R (R Z6795 u68 68) u82 82),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2389 112),(R Z7499 u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3877⟩,⟨⟨Z679,(R Z6096 u70 70),Z679,Z679⟩,⟨(R u96 Z1602 96),(R Z6975 u70 70),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u50 Z2746 50),Z7672,(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z4931⟩,⟨⟨Z1042,Z6300,Z1042,Z1042⟩,⟨(R u101 (R u98 Z1955 98) 101),(R Z7165 u118 118),(R u101 (R u98 Z1955 98) 101),(R u101 (R u98 Z1955 98) 101)⟩,Z3037,Z5183⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z6500,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2227,Z7331,Z2227,Z2227⟩,(R u48 (R u32 Z3280 32) 48),Z5508⟩⟩,⟨⟨⟨Z518,Z5835,Z518,Z518⟩,⟨Z1490,(R (R Z6834 u68 68) u118 118),Z1490,Z1490⟩,⟨(R u112 Z2436 112),(R Z7521 u82 82),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z4750⟩,⟨⟨Z748,Z6144,Z748,Z748⟩,⟨(R u96 Z1649 96),(R (R Z7028 u70 70) u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2840,(R Z7724 u118 118),Z2840,Z2840⟩,Z5059⟩,⟨⟨(R (R Z1143 u82 82) u118 118),(R Z6354 u82 82),(R (R Z1143 u82 82) u118 118),(R (R Z1143 u82 82) u118 118)⟩,⟨(R u48 Z2047 48),(R (R Z7206 u74 74) u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3078 u52 52),Z5250⟩,⟨⟨Z1317,(R Z6586 u119 119),Z1317,Z1317⟩,⟨(R u48 Z2253 48),(R Z7399 u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3432,Z5560⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z5658,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1385,(R Z6684 u118 118),Z1385,Z1385⟩,⟨(R Z2319 u37 37),(R Z7439 u118 118),(R Z2319 u37 37),(R Z2319 u37 37)⟩,Z3618⟩,⟨⟨Z590,(R (R Z5964 u68 68) u74 74),Z590,Z590⟩,⟨(R u32 Z1520 32),(R (R (R Z6912 u70 70) u74 74) u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2487 112),(R Z7565 u82 82),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4798⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6222 u74 74),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1797,(R Z7084 u82 82),Z1797,Z1797⟩,⟨Z2962,(R (R Z7844 u118 118) u119 119),Z2962,Z2962⟩,Z5091⟩,⟨⟨Z1191,Z6408,Z1191,Z1191⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7262 u74 74),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3152,Z5306⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5712,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1411,(R (R Z6729 u68 68) u70 70),Z1411,Z1411⟩,⟨(R u48 Z2352 48),(R Z7482 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3829⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R Z6050 u70 70),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1561 96),(R (R Z6948 u70 70) u82 82),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u116 Z2672 116),(R Z7626 u118 118),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z4903⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z6274 u118 118),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u116 (R u98 Z1858 98) 116),(R Z7123 u118 118),(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,Z3006,Z5141⟩,⟨⟨(R u96 Z1235 96),Z6458,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2200,(R Z7309 u82 82),Z2200,Z2200⟩,Z3223,Z5460⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),Z5750,(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,⟨(R u96 Z1457 96),(R (R (R Z6802 u68 68) u82 82) u119 119),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2404 48),(R Z7505 u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3881⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z6110,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R u96 Z1606 96),(R Z6981 u70 70),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2750,(R Z7681 u118 118),Z2750,Z2750⟩,Z4960⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z6308,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1994,(R (R Z7174 u74 74) u82 82),Z1994,Z1994⟩,Z3044,Z5189⟩,⟨⟨Z1293,(R Z6516 u118 118),Z1293,Z1293⟩,⟨Z2231,Z7352,Z2231,Z2231⟩,(R u112 (R u96 Z3306 96) 112),Z5529⟩⟩,⟨⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5849,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1500,(R (R Z6864 u68 68) u118 118),Z1500,Z1500⟩,⟨(R u48 Z2466 48),(R Z7536 u82 82),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z4754⟩,⟨⟨Z763,(R Z6156 u119 119),Z763,Z763⟩,⟨(R u96 Z1653 96),(R (R Z7032 u70 70) u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2921 113),(R Z7729 u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z5063⟩,⟨⟨(R (R (R Z1147 u70 70) u82 82) u118 118),(R (R Z6384 u82 82) u118 118),(R (R (R Z1147 u70 70) u82 82) u118 118),(R (R (R Z1147 u70 70) u82 82) u118 118)⟩,⟨(R u112 Z2061 112),(R (R Z7212 u74 74) u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u116 Z3087 116),Z5259⟩,⟨⟨(R (R Z1354 u74 74) u82 82),Z6596,(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨(R u48 Z2260 48),(R (R Z7406 u82 82) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3439,Z5565⟩⟩⟩,⟨⟨⟨⟨Z267,Z5679,Z267,Z267⟩,⟨Z1395,(R Z6696 u119 119),Z1395,Z1395⟩,⟨(R u101 Z2329 101),(R Z7456 u118 118),(R u101 Z2329 101),(R u101 Z2329 101)⟩,Z3684⟩,⟨⟨(R (R Z613 u68 68) u74 74),(R Z5982 u68 68),(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨(R u32 Z1531 32),(R (R Z6927 u70 70) u118 118),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R Z7583 u118 118),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z4812⟩,⟨⟨(R u50 Z901 50),(R Z6230 u74 74),(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R Z7091 u82 82) u119 119),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2978,(R Z7848 u118 118),Z2978,Z2978⟩,Z5100⟩,⟨⟨(R Z1198 u119 119),Z6424,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z2143,(R (R (R Z7283 u74 74) u118 118) u119 119),Z2143,Z2143⟩,Z3156,Z5368⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5731,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1425 32),(R (R Z6762 u68 68) u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2375 112),Z7486,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3858⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z6074 u70 70),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1576 32),(R (R (R Z6955 u70 70) u82 82) u119 119),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u116 (R Z2676 u114 114) 116),Z7640,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z4909⟩,⟨⟨Z992,Z6286,Z992,Z992⟩,⟨(R u101 Z1911 101),Z7127,(R u101 Z1911 101),(R u101 Z1911 101)⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z5145⟩,⟨⟨(R u96 Z1242 96),(R Z6476 u118 118),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2209,(R (R Z7316 u82 82) u119 119),Z2209,Z2209⟩,Z3234,Z5484⟩⟩,⟨⟨⟨Z471,Z5807,Z471,Z471⟩,⟨Z1475,(R Z6817 u68 68),Z1475,Z1475⟩,⟨(R u112 Z2428 112),(R Z7510 u82 82),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3886⟩,⟨⟨Z724,Z6120,Z724,Z724⟩,⟨(R u32 Z1629 32),(R Z6990 u70 70),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2795,Z7685,Z2795,Z2795⟩,Z4996⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R Z6334 u119 119),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u101 Z2007 101),(R Z7186 u74 74),(R u101 Z2007 101),(R u101 Z2007 101)⟩,Z3048,Z5211⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z6524,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2236,Z7380,Z2236,Z2236⟩,Z3333,Z5536⟩⟩,⟨⟨⟨Z545,Z5858,Z545,Z545⟩,⟨Z1506,(R (R Z6876 u68 68) u118 118),Z1506,Z1506⟩,⟨(R u112 Z2473 112),(R (R Z7548 u82 82) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z4763⟩,⟨⟨Z771,Z6168,Z771,Z771⟩,⟨(R u96 Z1657 96),(R (R Z7048 u74 74) u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2930 113),(R Z7789 u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z5067⟩,⟨⟨Z1160,(R (R Z6388 u82 82) u119 119),Z1160,Z1160⟩,⟨(R u112 Z2071 112),(R Z7226 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3105,Z5264⟩,⟨⟨(R (R Z1358 u74 74) u82 82),(R Z6636 u118 118),(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨(R u112 Z2274 112),(R Z7410 u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3465,Z5582⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5694,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1401,Z6708,Z1401,Z1401⟩,⟨(R u101 Z2336 101),(R Z7469 u118 118),(R u101 Z2336 101),(R u101 Z2336 101)⟩,Z3759⟩,⟨⟨Z618,(R (R Z6012 u68 68) u118 118),Z618,Z618⟩,⟨(R u96 Z1547 96),(R Z6934 u70 70),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z7600 u118 118),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z4837⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z6244,(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨Z1825,(R Z7102 u118 118),Z1825,Z1825⟩,Z2991,Z5107⟩,⟨⟨(R u32 Z1212 32),(R Z6436 u119 119),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u98 Z2167 98),(R (R Z7287 u74 74) u119 119),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3175,Z5423⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5741,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1440 96),(R Z6782 u68 68),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2385 112),(R Z7494 u82 82),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3863⟩,⟨⟨Z671,(R (R Z6086 u70 70) u119 119),Z671,Z671⟩,⟨(R u32 Z1582 32),(R (R Z6966 u70 70) u118 118),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 (R u101 Z2724 101) 113),Z7658,(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,Z4921⟩,⟨⟨(R Z1015 u52 52),(R Z6293 u82 82),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u101 (R (R Z1922 u69 69) u97 97) 101),(R Z7154 u119 119),(R u101 (R (R Z1922 u69 69) u97 97) 101),(R u101 (R (R Z1922 u69 69) u97 97) 101)⟩,Z3028,Z5164⟩,⟨⟨Z1254,Z6486,Z1254,Z1254⟩,⟨Z2223,Z7323,Z2223,Z2223⟩,(R Z3261 u119 119),Z5501⟩⟩,⟨⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5816,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1484,(R (R Z6824 u68 68) u118 118),Z1484,Z1484⟩,⟨(R u112 Z2432 112),(R (R Z7517 u82 82) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z4736⟩,⟨⟨Z738,Z6128,Z738,Z738⟩,⟨(R u96 Z1645 96),(R (R Z7017 u70 70) u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7702,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z5046⟩,⟨⟨Z1102,Z6344,Z1102,Z1102⟩,⟨(R u101 Z2018 101),(R (R Z7198 u74 74) u119 119),(R u101 Z2018 101),(R u101 Z2018 101)⟩,Z3052,Z5223⟩,⟨⟨Z1310,Z6532,Z1310,Z1310⟩,⟨Z2240,(R Z7391 u118 118),Z2240,Z2240⟩,Z3394,Z5540⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),Z5870,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1511,(R (R Z6887 u70 70) u82 82),Z1511,Z1511⟩,⟨(R u112 Z2477 112),(R (R (R Z7557 u82 82) u118 118) u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z4773⟩,⟨⟨Z775,(R Z6184 u74 74),Z775,Z775⟩,⟨(R u98 (R u66 Z1753 66) 98),Z7070,(R u98 (R u66 Z1753 66) 98),(R u98 (R u66 Z1753 66) 98)⟩,⟨(R u113 Z2937 113),(R (R Z7823 u118 118) u119 119),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z5071⟩,⟨⟨Z1165,(R Z6396 u82 82),Z1165,Z1165⟩,⟨Z2083,(R Z7235 u74 74),Z2083,Z2083⟩,Z3121,Z5272⟩,⟨⟨Z1370,Z6644,Z1370,Z1370⟩,⟨(R u112 Z2281 112),Z7422,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3572,Z5586⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5649,Z160,Z160⟩,⟨Z1379,(R (R Z6676 u118 118) u119 119),Z1379,Z1379⟩,⟨Z2301,Z7432,Z2301,Z2301⟩,Z3615⟩,⟨⟨Z567,Z5951,Z567,Z567⟩,⟨Z1516,(R (R Z6896 u70 70) u118 118),Z1516,Z1516⟩,⟨(R u112 Z2483 112),(R (R Z7562 u82 82) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4785⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6214 u74 74) u118 118),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z7079,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨Z2958,(R Z7829 u119 119),Z2958,Z2958⟩,Z5083⟩,⟨⟨Z1185,Z6402,Z1185,Z1185⟩,⟨Z2110,(R Z7246 u74 74),Z2110,Z2110⟩,Z3132,Z5303⟩⟩,⟨⟨⟨Z320,Z5705,Z320,Z320⟩,⟨Z1407,(R (R (R Z6717 u68 68) u70 70) u82 82),Z1407,Z1407⟩,⟨Z2344,(R (R Z7479 u118 118) u119 119),Z2344,Z2344⟩,Z3764⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),(R Z6038 u70 70),(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1558 96),(R Z6945 u70 70),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u113 Z2617 113),(R (R Z7623 u118 118) u119 119),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4875⟩,⟨⟨Z971,Z6258,Z971,Z971⟩,⟨(R u116 Z1850 116),Z7115,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R Z2998 u114 114),Z5133⟩,⟨⟨(R u32 Z1221 32),Z6448,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2185 u74 74),(R Z7302 u118 118),(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R Z3208 u118 118),Z5453⟩⟩,⟨⟨⟨Z378,Z5746,Z378,Z378⟩,⟨(R u96 Z1451 96),(R (R Z6797 u68 68) u82 82),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2390 112),(R Z7500 u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3878⟩,⟨⟨Z680,(R Z6098 u70 70),Z680,Z680⟩,⟨(R u96 Z1603 96),(R (R Z6977 u70 70) u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u50 Z2747 50),(R (R Z7678 u118 118) u119 119),(R u50 Z2747 50),(R u50 Z2747 50)⟩,Z4932⟩,⟨⟨(R (R (R Z1063 u5 5) u17 17) u149 149),Z6302,(R (R (R Z1063 u5 5) u17 17) u149 149),(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨Z1977,(R Z7166 u118 118),Z1977,Z1977⟩,Z3041,Z5184⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z6506,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2228,(R Z7338 u118 118),Z2228,Z2228⟩,(R u48 (R u32 Z3283 32) 48),Z5521⟩⟩,⟨⟨⟨Z519,Z5836,Z519,Z519⟩,⟨Z1497,(R Z6837 u68 68),Z1497,Z1497⟩,⟨(R u112 Z2437 112),(R Z7532 u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z4751⟩,⟨⟨Z749,(R Z6150 u118 118),Z749,Z749⟩,⟨(R u96 Z1650 96),(R (R Z7029 u70 70) u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2865 u52 52),(R Z7725 u118 118),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z5060⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u118 118),(R Z6356 u82 82),(R (R (R Z1144 u70 70) u82 82) u118 118),(R (R (R Z1144 u70 70) u82 82) u118 118)⟩,⟨(R u48 Z2048 48),(R (R Z7208 u74 74) u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u116 Z3080 116),Z5252⟩,⟨⟨Z1327,(R Z6588 u119 119),Z1327,Z1327⟩,⟨(R u48 Z2254 48),(R Z7400 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3433,Z5562⟩⟩⟩,⟨⟨⟨⟨Z261,Z5659,Z261,Z261⟩,⟨Z1388,(R Z6686 u118 118),Z1388,Z1388⟩,⟨(R u101 Z2326 101),(R Z7440 u119 119),(R u101 Z2326 101),(R u101 Z2326 101)⟩,Z3619⟩,⟨⟨Z591,(R Z5966 u68 68),Z591,Z591⟩,⟨(R u32 Z1521 32),(R Z6917 u70 70),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u113 Z2511 113),(R Z7566 u82 82),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z4799⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6224 u74 74),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1799,(R Z7086 u82 82),Z1799,Z1799⟩,⟨(R u50 Z2964 50),(R (R Z7845 u118 118) u119 119),(R u50 Z2964 50),(R u50 Z2964 50)⟩,Z5092⟩,⟨⟨Z1195,Z6414,Z1195,Z1195⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z7273 u74 74) u118 118),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3153,Z5309⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5722,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1418 32),(R Z6736 u68 68),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2360 48),(R Z7483 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3830⟩,⟨⟨Z647,(R Z6054 u70 70),Z647,Z647⟩,⟨(R u32 Z1573 32),(R (R Z6950 u70 70) u82 82),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u116 Z2673 116),Z7636,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z4904⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z6278 u119 119),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u101 Z1899 101),(R Z7124 u119 119),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z3009,Z5142⟩,⟨⟨(R u96 Z1236 96),Z6460,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2203,(R Z7311 u82 82),Z2203,Z2203⟩,Z3225,Z5462⟩⟩,⟨⟨⟨(R Z403 u70 70),Z5751,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u96 Z1458 96),(R (R Z6803 u68 68) u82 82),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2405 48),(R (R Z7507 u82 82) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3883⟩,⟨⟨(R Z720 u74 74),Z6112,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1607 96),(R Z6985 u70 70),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u50 Z2752 50),(R Z7682 u119 119),(R u50 Z2752 50),(R u50 Z2752 50)⟩,Z4963⟩,⟨⟨Z1070,Z6314,Z1070,Z1070⟩,⟨Z1996,(R Z7176 u74 74),Z1996,Z1996⟩,Z3045,Z5192⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R Z6518 u119 119),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2232,(R Z7365 u118 118),Z2232,Z2232⟩,(R u112 (R u96 Z3309 96) 112),Z5531⟩⟩,⟨⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5852,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1503,(R Z6867 u68 68),Z1503,Z1503⟩,⟨(R u48 Z2467 48),(R Z7537 u82 82),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z4757⟩,⟨⟨Z764,Z6162,Z764,Z764⟩,⟨(R u96 Z1654 96),(R Z7035 u70 70),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2924 113),(R Z7777 u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z5064⟩,⟨⟨Z1148,(R (R Z6385 u82 82) u119 119),Z1148,Z1148⟩,⟨(R u112 Z2064 112),(R (R Z7213 u74 74) u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u116 Z3092 116),Z5261⟩,⟨⟨(R Z1355 u82 82),Z6598,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u48 Z2261 48),(R (R Z7407 u82 82) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3451,Z5573⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5684,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1396,(R Z6700 u119 119),Z1396,Z1396⟩,⟨(R u101 Z2330 101),(R Z7457 u119 119),(R u101 Z2330 101),(R u101 Z2330 101)⟩,Z3708⟩,⟨⟨(R Z614 u74 74),(R Z5986 u68 68),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1533 32),(R (R Z6928 u70 70) u119 119),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u50 (R u49 Z2527 49) 50),Z7585,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z4814⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z6234,(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z7092 u82 82),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2984,(R Z7850 u119 119),Z2984,Z2984⟩,Z5101⟩,⟨⟨(R Z1199 u119 119),(R Z6430 u118 118),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2146,(R (R Z7284 u74 74) u118 118),Z2146,Z2146⟩,Z3157,Z5389⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5733,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1426 32),(R (R Z6765 u68 68) u82 82),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2376 112),(R Z7489 u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3859⟩,⟨⟨(R Z668 u69 69),(R Z6076 u70 70),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1578 32),(R (R Z6956 u70 70) u82 82),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u116 (R Z2677 u114 114) 116),Z7641,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z4910⟩,⟨⟨Z995,Z6288,Z995,Z995⟩,⟨(R u101 (R Z1918 u97 97) 101),(R Z7140 u118 118),(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5146⟩,⟨⟨(R u96 Z1244 96),(R Z6478 u119 119),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2217,(R Z7317 u82 82),Z2217,Z2217⟩,(R Z3258 u119 119),Z5487⟩⟩,⟨⟨⟨Z472,Z5809,Z472,Z472⟩,⟨Z1477,(R Z6818 u68 68),Z1477,Z1477⟩,⟨(R u112 Z2429 112),(R Z7511 u82 82),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z4733⟩,⟨⟨Z735,Z6122,Z735,Z735⟩,⟨(R u32 Z1642 32),(R Z6991 u70 70),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2796,Z7686,Z2796,Z2796⟩,Z5001⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R Z6336 u119 119),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z2010,(R Z7187 u74 74),Z2010,Z2010⟩,Z3049,Z5212⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z6526,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2237,(R (R Z7388 u118 118) u119 119),Z2237,Z2237⟩,Z3335,Z5537⟩⟩,⟨⟨⟨Z548,Z5859,Z548,Z548⟩,⟨Z1507,(R (R Z6877 u68 68) u118 118),Z1507,Z1507⟩,⟨(R u112 Z2474 112),(R Z7549 u82 82),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z4767⟩,⟨⟨Z772,(R Z6170 u74 74),Z772,Z772⟩,⟨(R u96 Z1658 96),(R Z7054 u82 82),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2933 113),(R Z7790 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z5068⟩,⟨⟨Z1161,(R Z6390 u82 82),Z1161,Z1161⟩,⟨(R u112 Z2073 112),(R Z7231 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3108,Z5265⟩,⟨⟨(R (R Z1359 u74 74) u82 82),(R Z6638 u119 119),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u112 Z2275 112),Z7414,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3467,Z5583⟩⟩⟩,⟨⟨⟨⟨Z300,Z5696,Z300,Z300⟩,⟨Z1402,Z6710,Z1402,Z1402⟩,⟨(R u101 Z2338 101),(R Z7470 u119 119),(R u101 Z2338 101),(R u101 Z2338 101)⟩,Z3760⟩,⟨⟨Z621,(R (R Z6014 u68 68) u119 119),Z621,Z621⟩,⟨(R u96 Z1548 96),(R Z6935 u70 70),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7603,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z4843⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z6246,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1827,Z7107,Z1827,Z1827⟩,(R Z2993 u114 114),Z5116⟩,⟨⟨(R u32 Z1215 32),Z6440,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2168,(R (R Z7288 u74 74) u119 119),Z2168,Z2168⟩,Z3176,Z5427⟩⟩,⟨⟨⟨Z354,Z5742,Z354,Z354⟩,⟨(R u96 Z1444 96),(R (R Z6788 u68 68) u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2386 112),(R (R Z7496 u82 82) u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3864⟩,⟨⟨Z676,(R (R Z6088 u70 70) u119 119),Z676,Z676⟩,⟨(R u96 Z1599 96),(R Z6970 u70 70),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2725 113),(R Z7668 u118 118),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4924⟩,⟨⟨(R u116 Z1022 116),(R Z6294 u82 82),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 (R (R Z1923 u69 69) u97 97) 101),Z7156,(R u101 (R (R Z1923 u69 69) u97 97) 101),(R u101 (R (R Z1923 u69 69) u97 97) 101)⟩,Z3031,Z5173⟩,⟨⟨Z1255,Z6488,Z1255,Z1255⟩,⟨Z2224,Z7325,Z2224,Z2224⟩,(R Z3262 u119 119),Z5502⟩⟩,⟨⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5824,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1485,(R Z6826 u68 68),Z1485,Z1485⟩,⟨(R u112 Z2433 112),(R (R Z7518 u82 82) u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z4737⟩,⟨⟨Z739,Z6134,Z739,Z739⟩,⟨(R u96 Z1646 96),(R (R Z7018 u70 70) u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7713 u118 118),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z5053⟩,⟨⟨Z1105,Z6348,Z1105,Z1105⟩,⟨(R Z2028 u119 119),(R (R Z7202 u74 74) u82 82),(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R Z3074 u52 52),Z5224⟩,⟨⟨Z1312,Z6574,Z1312,Z1312⟩,⟨Z2241,(R Z7393 u119 119),Z2241,Z2241⟩,Z3395,Z5541⟩⟩,⟨⟨⟨(R Z561 u73 73),Z5871,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1512,(R Z6889 u70 70),Z1512,Z1512⟩,⟨(R u112 Z2479 112),(R (R Z7558 u82 82) u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z4775⟩,⟨⟨Z777,(R Z6186 u74 74),Z777,Z777⟩,⟨(R u98 (R u66 Z1756 66) 98),Z7071,(R u98 (R u66 Z1756 66) 98),(R u98 (R u66 Z1756 66) 98)⟩,⟨(R u113 Z2939 113),(R Z7824 u118 118),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z5072⟩,⟨⟨Z1167,(R Z6397 u82 82),Z1167,Z1167⟩,⟨Z2084,(R Z7236 u74 74),Z2084,Z2084⟩,(R (R (R Z3126 u53 53) u57 57) u189 189),Z5277⟩,⟨⟨Z1371,Z6646,Z1371,Z1371⟩,⟨(R u112 Z2285 112),Z7425,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3578,Z5597⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z5652,Z161,Z161⟩,⟨Z1380,(R Z6680 u118 118),Z1380,Z1380⟩,⟨Z2307,Z7435,Z2307,Z2307⟩,Z3616⟩,⟨⟨Z579,(R (R Z5956 u68 68) u70 70),Z579,Z579⟩,⟨Z1517,(R (R Z6897 u70 70) u119 119),Z1517,Z1517⟩,⟨(R u112 Z2484 112),(R (R Z7563 u82 82) u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z4788⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6218 u74 74) u119 119),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z7082 u82 82),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨Z2959,Z7830,Z2959,Z2959⟩,Z5087⟩,⟨⟨Z1186,Z6404,Z1186,Z1186⟩,⟨Z2121,(R Z7247 u74 74),Z2121,Z2121⟩,Z3133,Z5304⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5706,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1408,(R (R Z6724 u68 68) u70 70),Z1408,Z1408⟩,⟨(R u48 Z2349 48),(R Z7480 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3826⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),(R Z6040 u70 70),(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1559 96),(R (R Z6946 u70 70) u82 82),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u116 Z2664 116),(R Z7624 u118 118),(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z4900⟩,⟨⟨Z980,Z6266,Z980,Z980⟩,⟨(R u116 Z1852 116),Z7116,(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z2999,Z5137⟩,⟨⟨(R u96 Z1229 96),Z6450,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2189,(R Z7307 u82 82),Z2189,Z2189⟩,(R Z3210 u118 118),Z5454⟩⟩,⟨⟨⟨Z379,Z5747,Z379,Z379⟩,⟨(R u96 Z1452 96),(R (R Z6799 u68 68) u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2402 48),(R Z7501 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3879⟩,⟨⟨Z694,(R Z6102 u74 74),Z694,Z694⟩,⟨(R u96 Z1604 96),(R Z6979 u70 70),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2748,(R Z7679 u118 118),Z2748,Z2748⟩,Z4938⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z6304,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1983,(R Z7167 u119 119),Z1983,Z1983⟩,Z3042,Z5185⟩,⟨⟨Z1281,Z6508,Z1281,Z1281⟩,⟨Z2229,Z7340,Z2229,Z2229⟩,(R u48 (R u32 Z3284 32) 48),Z5524⟩⟩,⟨⟨⟨Z522,Z5837,Z522,Z522⟩,⟨Z1498,(R Z6838 u68 68),Z1498,Z1498⟩,⟨(R u48 Z2457 48),(R (R Z7534 u82 82) u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z4752⟩,⟨⟨Z761,(R Z6152 u118 118),Z761,Z761⟩,⟨(R u96 Z1651 96),(R (R Z7030 u70 70) u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2866 u52 52),(R Z7726 u118 118),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z5061⟩,⟨⟨(R (R Z1145 u70 70) u118 118),(R Z6358 u82 82),(R (R Z1145 u70 70) u118 118),(R (R Z1145 u70 70) u118 118)⟩,⟨(R u48 Z2050 48),(R (R (R Z7210 u74 74) u82 82) u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3081,Z5253⟩,⟨⟨Z1337,Z6592,Z1337,Z1337⟩,⟨(R u48 Z2255 48),(R Z7402 u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3434,Z5563⟩⟩⟩,⟨⟨⟨⟨Z262,Z5661,Z262,Z262⟩,⟨Z1389,(R Z6688 u118 118),Z1389,Z1389⟩,⟨Z2327,Z7441,Z2327,Z2327⟩,Z3620⟩,⟨⟨Z601,(R Z5970 u68 68),Z601,Z601⟩,⟨(R u32 Z1522 32),(R (R Z6918 u70 70) u82 82),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u113 Z2512 113),(R Z7573 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z4805⟩,⟨⟨(R u50 Z896 50),(R Z6226 u74 74),(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R Z1812 u97 97),(R Z7088 u82 82),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2965,(R Z7846 u118 118),Z2965,Z2965⟩,Z5097⟩,⟨⟨(R Z1196 u119 119),Z6416,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z7274 u74 74) u119 119),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3154,Z5330⟩⟩,⟨⟨⟨Z336,Z5723,Z336,Z336⟩,⟨(R u32 Z1419 32),(R (R Z6744 u68 68) u119 119),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2361 48),(R Z7484 u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3831⟩,⟨⟨Z660,(R Z6058 u70 70),Z660,Z660⟩,⟨(R u32 Z1574 32),(R (R Z6952 u70 70) u82 82),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u116 Z2674 116),(R Z7638 u118 118),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z4905⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R Z6280 u119 119),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u101 Z1900 101),Z7125,(R u101 Z1900 101),(R u101 Z1900 101)⟩,Z3018,Z5143⟩,⟨⟨(R u96 Z1238 96),Z6466,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2204,(R Z7313 u82 82),Z2204,Z2204⟩,Z3226,Z5476⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5785,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1466,(R (R Z6804 u68 68) u82 82),Z1466,Z1466⟩,⟨(R u48 Z2407 48),(R (R Z7508 u82 82) u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3884⟩,⟨⟨(R Z721 u70 70),(R Z6114 u82 82),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1608 96),(R (R Z6987 u70 70) u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u50 Z2753 50),(R Z7683 u119 119),(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z4965⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z6322,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R Z2001 u37 37),(R Z7177 u74 74),(R Z2001 u37 37),(R Z2001 u37 37)⟩,Z3046,Z5197⟩,⟨⟨(R Z1302 u81 81),(R Z6520 u119 119),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2233,Z7367,Z2233,Z2233⟩,(R u112 (R u96 Z3310 96) 112),Z5533⟩⟩,⟨⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5855,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1504,(R (R (R Z6874 u68 68) u118 118) u119 119),Z1504,Z1504⟩,⟨(R u48 Z2471 48),(R Z7538 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z4758⟩,⟨⟨Z765,Z6164,Z765,Z765⟩,⟨(R u96 Z1655 96),(R (R Z7039 u74 74) u82 82),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2927 113),(R (R Z7787 u118 118) u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z5065⟩,⟨⟨Z1149,(R (R Z6386 u82 82) u119 119),Z1149,Z1149⟩,⟨(R u112 Z2067 112),(R (R Z7214 u74 74) u82 82),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3094,Z5262⟩,⟨⟨(R Z1356 u74 74),Z6600,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u112 Z2269 112),(R Z7408 u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3460,Z5574⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5692,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1397,Z6704,Z1397,Z1397⟩,⟨(R u101 Z2332 101),Z7458,(R u101 Z2332 101),(R u101 Z2332 101)⟩,Z3735⟩,⟨⟨(R Z616 u68 68),(R Z5994 u68 68),(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u32 Z1535 32),(R Z6931 u70 70),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z7587,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z4816⟩,⟨⟨Z936,(R Z6238 u82 82),Z936,Z936⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z7093 u82 82),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,Z2985,Z5104⟩,⟨⟨(R Z1200 u119 119),(R Z6432 u118 118),(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R Z2162 u34 34),(R (R Z7285 u74 74) u118 118),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3158,Z5418⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5737,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1430 32),(R Z6777 u68 68),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2377 112),(R Z7490 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3860⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z6082 u70 70) u118 118),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1579 32),(R (R Z6957 u70 70) u82 82),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z7655 u118 118),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z4916⟩,⟨⟨Z997,Z6290,Z997,Z997⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z7142,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5147⟩,⟨⟨(R u96 Z1245 96),(R Z6480 u119 119),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2218,(R Z7318 u82 82),Z2218,Z2218⟩,(R Z3259 u119 119),Z5498⟩⟩,⟨⟨⟨Z475,Z5813,Z475,Z475⟩,⟨Z1481,(R Z6820 u68 68),Z1481,Z1481⟩,⟨(R u112 Z2430 112),(R Z7513 u82 82),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z4734⟩,⟨⟨Z736,Z6124,Z736,Z736⟩,⟨(R u96 Z1643 96),(R (R Z7004 u70 70) u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2797,Z7687,Z2797,Z2797⟩,Z5007⟩,⟨⟨Z1095,Z6338,Z1095,Z1095⟩,⟨(R u101 Z2014 101),(R (R Z7188 u74 74) u82 82),(R u101 Z2014 101),(R u101 Z2014 101)⟩,Z3050,Z5216⟩,⟨⟨Z1307,Z6528,Z1307,Z1307⟩,⟨Z2238,(R Z7389 u118 118),Z2238,Z2238⟩,Z3337,Z5538⟩⟩,⟨⟨⟨Z557,Z5864,Z557,Z557⟩,⟨Z1509,(R (R Z6879 u68 68) u119 119),Z1509,Z1509⟩,⟨(R u112 Z2475 112),(R Z7550 u82 82),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z4768⟩,⟨⟨Z773,(R Z6174 u74 74),Z773,Z773⟩,⟨(R u98 Z1749 98),(R Z7063 u118 118),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2934 113),(R Z7793 u119 119),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z5069⟩,⟨⟨Z1163,(R Z6392 u82 82),Z1163,Z1163⟩,⟨(R u112 Z2074 112),(R (R Z7233 u74 74) u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3109,Z5266⟩,⟨⟨Z1360,(R Z6640 u119 119),Z1360,Z1360⟩,⟨(R u112 Z2279 112),(R Z7418 u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3508,Z5584⟩⟩⟩,⟨⟨⟨⟨Z308,Z5702,Z308,Z308⟩,⟨Z1403,Z6712,Z1403,Z1403⟩,⟨(R u101 Z2339 101),Z7471,(R u101 Z2339 101),(R u101 Z2339 101)⟩,Z3761⟩,⟨⟨Z622,(R Z6022 u68 68),Z622,Z622⟩,⟨(R u96 Z1549 96),(R Z6937 u70 70),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z7604,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z4848⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z6248,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u98 Z1845 98),Z7109,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R Z2994 u114 114),Z5122⟩,⟨⟨(R u32 Z1216 32),Z6442,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u98 Z2170 98),(R Z7290 u74 74),(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3181,Z5430⟩⟩,⟨⟨⟨Z356,Z5743,Z356,Z356⟩,⟨(R u96 Z1445 96),(R (R Z6793 u68 68) u82 82),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2387 112),(R (R Z7497 u82 82) u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3874⟩,⟨⟨Z677,(R Z6090 u70 70),Z677,Z677⟩,⟨(R u96 Z1600 96),(R Z6971 u70 70),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 (R u101 Z2726 101) 113),(R Z7669 u119 119),(R u113 (R u101 Z2726 101) 113),(R u113 (R u101 Z2726 101) 113)⟩,Z4926⟩,⟨⟨(R u116 Z1024 116),(R Z6295 u82 82),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1924,(R (R Z7163 u118 118) u119 119),Z1924,Z1924⟩,Z3032,Z5181⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z6492,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2225,(R Z7327 u118 118),Z2225,Z2225⟩,Z3264,Z5505⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5827,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1486,(R Z6827 u68 68),Z1486,Z1486⟩,⟨(R u112 Z2434 112),(R Z7519 u82 82),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z4740⟩,⟨⟨Z740,Z6136,Z740,Z740⟩,⟨(R u96 Z1647 96),(R Z7020 u70 70),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7714 u119 119),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z5056⟩,⟨⟨Z1114,(R Z6350 u82 82),Z1114,Z1114⟩,⟨(R u48 Z2035 48),(R (R Z7203 u74 74) u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3075,Z5230⟩,⟨⟨Z1315,(R Z6582 u118 118),Z1315,Z1315⟩,⟨(R u48 Z2248 48),Z7396,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3397,Z5557⟩⟩,⟨⟨⟨(R (R Z562 u67 67) u73 73),Z5872,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1513,(R Z6890 u70 70),Z1513,Z1513⟩,⟨(R u112 Z2480 112),(R (R Z7559 u82 82) u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z4778⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6190 u74 74),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z7073,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨Z2942,(R Z7825 u118 118),Z2942,Z2942⟩,Z5073⟩,⟨⟨Z1175,(R Z6398 u82 82),Z1175,Z1175⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7239 u74 74),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,(R (R (R Z3127 u53 53) u57 57) u189 189),Z5286⟩,⟨⟨Z1374,Z6648,Z1374,Z1374⟩,⟨(R u112 Z2286 112),Z7427,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3589,Z5603⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23035 ok23035)
