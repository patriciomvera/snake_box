import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s37561 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1056893) (lf 9224110709665224228886) (lf 90117)) (node (lf 12282306727) (lf 7895918115857467949080) (lf 9224480053213180903534) (lf 12282306727)) (node (lf 1630279) (lf 9371765739143089799212) (lf 1630279) (lf 1630279)) (node (lf 6376087631) (lf 11946434610) (lf 6376087631) (lf 6376087631))) (node (node (lf 95118293082253) (lf 3211559) (lf 7231925402294775332890) (lf 95118293082253)) (node (lf 16174686377) (lf 9371864807339775852568) (lf 16174686377) (lf 16174686377)) (node (lf 990906280989769868) (lf 8855364996966898057270) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16040911015) (lf 1157559258746617938) (lf 16040911015) (lf 16040911015))) (node (node (lf 1237015) (lf 3359063) (lf 9224480012531250675748) (lf 1237015)) (node (lf 9076653869361651925142) (lf 9150422815860589019164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135158341) (lf 725162012505718792) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662515) (lf 882780301003620360) (lf 16443662515) (lf 16443662515))) (node (node (lf 10478164998020239958042) (lf 7895891089861657165840) (lf 15972810860) (lf 10478164998020239958042)) (node (lf 16980091053) (lf 8043681222930297585694) (lf 16980091053) (lf 16980091053)) (node (lf 16711885015) (lf 1157562552718147598) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812229816) (lf 7231799294908138962958) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1630351) (lf 3318163) (lf 130851950936086) (lf 1630351)) (node (lf 12416524455) (lf 8043537104443686584344) (lf 12416524455) (lf 12416524455)) (node (lf 40136939708425) (lf 7600878309163263246382) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114587343) (lf 1056876) (lf 17114587343) (lf 17114587343))) (node (node (lf 43433863667727) (lf 3227955) (lf 7453232293481722200100) (lf 43433863667727)) (node (lf 33538661834789) (lf 6346391615862070296604) (lf 33538661834789) (lf 33538661834789)) (node (lf 122609439695047) (lf 8855337977568157040698) (lf 122609439695047) (lf 122609439695047)) (node (lf 16846282987) (lf 1157562559697469558) (lf 16846282987) (lf 16846282987))) (node (node (lf 118208171548823) (lf 3244399) (lf 7748524314949199642662) (lf 118208171548823)) (node (lf 12416639129) (lf 9372080982320913285148) (lf 12416639129) (lf 12416639129)) (node (lf 14832804037) (lf 1157560353292206088) (lf 14832804037) (lf 14832804037)) (node (lf 139104664576213) (lf 9224470989938833129480) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 52231030431771) (lf 8043492064049366286352) (lf 7453376416366379712562) (lf 52231030431771)) (node (lf 12819292335) (lf 9371927861033094037534) (lf 12819292335) (lf 12819292335)) (node (lf 67626072629275) (lf 1107974029086474262) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578660539) (lf 108861181181966) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 9740061028098951421956) (lf 3244303) (lf 7748524306153106620438) (lf 9740061028098951421956)) (node (lf 103365905588364) (lf 7895990173451506008088) (lf 103365905588364) (lf 103365905588364)) (node (lf 1663051) (lf 7600977388355065577518) (lf 1663051) (lf 1663051)) (node (lf 106390194915959185433296928) (lf 945853789087875122) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 26939175854089) (lf 3522881) (lf 7748434241857140441124) (lf 26939175854089)) (node (lf 16443220149) (lf 6641584557038233780252) (lf 16443220149) (lf 16443220149)) (node (lf 7583965263) (lf 9150539933640156676168) (lf 7583965263) (lf 7583965263)) (node (lf 1648386740367253550) (lf 7231799291609604079624) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 14563877001) (lf 3375481) (lf 115460666966066) (lf 14563877001)) (node (lf 103916399648923) (lf 7895981169550786134046) (lf 103916399648923) (lf 103916399648923)) (node (lf 103367511432038389123694614) (lf 882794047046451212) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1684412239320891446) (lf 9002749775282748817420) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 8191210140627843104918) (lf 9150404794865009737744) (lf 891820485607211076) (lf 8191210140627843104918)) (node (lf 96718788214909369626001440) (lf 7379517376979811090472) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003676356763) (lf 11006148641) (lf 138003676356763) (lf 138003676356763)) (node (lf 114852675792889672658288700) (lf 882783599538503694) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1812045835) (lf 3473689) (lf 738675008532152346) (lf 1812045835)) (node (lf 1071961176664227982) (lf 9150404799263056248856) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1679437) (lf 7822320306140008218676) (lf 1679437) (lf 1679437)) (node (lf 1925351) (lf 1157559257941311558) (lf 1925351) (lf 1925351))) (node (node (lf 1812127763) (lf 3244363) (lf 9224263839749136498724) (lf 1812127763)) (node (lf 101717107957927) (lf 7895990175650529263644) (lf 101717107957927) (lf 101717107957927)) (node (lf 16174948497) (lf 9372062995410194464846) (lf 16174948497) (lf 16174948497)) (node (lf 9372026984762366017742) (lf 9224119709167897591816) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 85232590957989897410068490) (lf 3416479) (lf 13288439878) (lf 85232590957989897410068490)) (node (lf 4094124061) (lf 9150404802561591132190) (lf 4094124061) (lf 4094124061)) (node (lf 9076798002144061571222) (lf 9529729038) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9150697582724241866934) (lf 135249326424076) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 2751766533) (lf 7526974227183351070744) (lf 9002956972751445442630) (lf 2751766533)) (node (lf 9445588753034933305504) (lf 8043681228427855724584) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241820701) (lf 11141390374) (lf 6241820701) (lf 6241820701)) (node (lf 140204578889967) (lf 7231817313704694988822) (lf 140204578889967) (lf 140204578889967))))) (node (node (node (node (lf 872488965) (lf 2105597) (lf 7748380190965030502422) (lf 872488965)) (node (lf 15503646887) (lf 9297870665461944008728) (lf 15503646887) (lf 15503646887)) (node (lf 179225630408775) (lf 7822320301741961707564) (lf 179225630408775) (lf 179225630408775)) (node (lf 8523604055) (lf 17248583748) (lf 8523604055) (lf 8523604055))) (node (node (lf 94568470151309) (lf 3326247) (lf 9076680874462378754074) (lf 94568470151309)) (node (lf 11289668611578937106450) (lf 9150512885654113337368) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 61028197556295) (lf 8855401025763917086774) (lf 61028197556295) (lf 61028197556295)) (node (lf 16711999689) (lf 141303216980076) (lf 16711999689) (lf 16711999689))) (node (node (lf 47832447000599) (lf 3359067) (lf 111061815083046) (lf 47832447000599)) (node (lf 1515577) (lf 8043681221830785957916) (lf 1515577) (lf 1515577)) (node (lf 12544308438262711230532) (lf 747686057956655112) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16846315731) (lf 7748524298456525225992) (lf 16846315731) (lf 16846315731))) (node (node (lf 12684861595) (lf 6862891436130552741904) (lf 134156391448686) (lf 12684861595)) (node (lf 4228341807) (lf 7896125284738862252062) (lf 4228341807) (lf 4228341807)) (node (lf 14564368537) (lf 10066599958) (lf 14564368537) (lf 14564368537)) (node (lf 68727731871803) (lf 7231817309306648477710) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 891803995751956616) (lf 3449251) (lf 7231925400095752077334) (lf 891803995751956616)) (node (lf 101716168319113) (lf 9371702677753190219800) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502125765) (lf 7379535394676855488558) (lf 119310502125765) (lf 119310502125765)) (node (lf 778333) (lf 17248927854) (lf 778333) (lf 778333))) (node (node (lf 9961593105864873607183) (lf 3391797) (lf 107763145932836) (lf 9961593105864873607183)) (node (lf 11363716799950966136868) (lf 6862900449926877265948) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 122609439694991) (lf 8043708259921224646714) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389533805) (lf 7748263089678137262088) (lf 8389533805) (lf 8389533805))) (node (node (lf 12282224791) (lf 3375473) (lf 9076689888258703278118) (lf 12282224791)) (node (lf 16711622837) (lf 6715371534432717832222) (lf 16711622837) (lf 16711622837)) (node (lf 48934106587207) (lf 1157507577001721868) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641074869) (lf 6051225687487578062860) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 86441664234464075638292494) (lf 8043537100045640073232) (lf 9002902918560800620594) (lf 86441664234464075638292494)) (node (lf 17114325167) (lf 7600833269868454576168) (lf 17114325167) (lf 17114325167)) (node (lf 104576584825608357357895706) (lf 1157515274522755098) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9372081034555501134010) (lf 130851414065166) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 10268844169) (lf 3440913) (lf 9002956946363166375958) (lf 10268844169)) (node (lf 34637770711055) (lf 9371729699350954491928) (lf 34637770711055) (lf 34637770711055)) (node (lf 1486230763086635018) (lf 9371873826633658515502) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 2105567) (lf 1157560356110778418) (lf 2105567) (lf 2105567))) (node (node (lf 82209907429036952849072140) (lf 3162439) (lf 9076599815166644076580) (lf 82209907429036952849072140)) (node (lf 31339772796951) (lf 7600815248872875294748) (lf 31339772796951) (lf 31339772796951)) (node (lf 7583965257) (lf 9372081006510169096264) (lf 7583965257) (lf 7583965257)) (node (lf 132507192090831) (lf 7453178234893030866952) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 17044376608779) (lf 3473785) (lf 135251876560946) (lf 17044376608779)) (node (lf 138001528610995) (lf 7379481342685233922078) (lf 138001528610995) (lf 138001528610995)) (node (lf 135804250415303) (lf 1157540562351046668) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204444672215) (lf 6567788564747913576460) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 270367) (lf 7600977371862391160848) (lf 909834884116725828) (lf 270367)) (node (lf 1564833) (lf 8043600163634562908200) (lf 1564833) (lf 1564833)) (node (lf 138003407790235) (lf 1157522971775352868) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606975708) (lf 909805197302775822) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 5033385995) (lf 3244315) (lf 7305658335394219212826) (lf 5033385995)) (node (lf 3288702993) (lf 7600896311467144855576) (lf 3288702993) (lf 3288702993)) (node (lf 59928551661581) (lf 9371873829932193398836) (lf 59928551661581) (lf 59928551661581)) (node (lf 958573) (lf 945866983227408458) (lf 958573) (lf 958573))) (node (node (lf 5570256915) (lf 3375437) (lf 9076707901557701165092) (lf 5570256915)) (node (lf 135802102669463) (lf 6863008536317934354460) (lf 135802102669463) (lf 135802102669463)) (node (lf 12470404365078758055954) (lf 9372081014206750490710) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 9372026984762097385646) (lf 111059801817096) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 120409073901723) (lf 3539325) (lf 137452242026566) (lf 120409073901723)) (node (lf 8389107765) (lf 7600896314765679738910) (lf 8389107765) (lf 8389107765)) (node (lf 1777753) (lf 1157522970298957838) (lf 1777753) (lf 1777753)) (node (lf 66528440393817) (lf 801717706734059532) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 98967590600869) (lf 9297861658262689251352) (lf 945866979670638666) (lf 98967590600869)) (node (lf 5704851525) (lf 7822347321140702724136) (lf 5704851525) (lf 5704851525)) (node (lf 14832853205) (lf 909818394999078950) (lf 14832853205) (lf 14832853205)) (node (lf 140204578824383) (lf 9002704744784033169430) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 4630618117) (lf 3187075) (lf 9076545764274534137878) (lf 4630618117)) (node (lf 22542605918217) (lf 6641584554839210524696) (lf 22542605918217) (lf 22542605918217)) (node (lf 127007486189767) (lf 9371864818334892130348) (lf 127007486189767) (lf 127007486189767)) (node (lf 8523603999) (lf 13556596769) (lf 8523603999) (lf 8523603999))) (node (node (lf 918828892453732493) (lf 3506473) (lf 9002920919765170602010) (lf 918828892453732493)) (node (lf 102816619602099) (lf 8043744270026546003992) (lf 102816619602099) (lf 102816619602099)) (node (lf 61029271330831) (lf 9372026953419035902006) (lf 61029271330831) (lf 61029271330831)) (node (lf 16712081577) (lf 137449758998636) (lf 16712081577) (lf 16712081577))) (node (node (lf 10256632915856673923090) (lf 3408225) (lf 135251071254566) (lf 10256632915856673923090)) (node (lf 3825639465) (lf 9371864809538799108124) (lf 3825639465) (lf 3825639465)) (node (lf 121510330785989) (lf 801729253485199368) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007157) (lf 7748542312855034740744) (lf 2007157) (lf 2007157))) (node (node (lf 14832345229) (lf 8043483056850111528976) (lf 137455329034356) (lf 14832345229)) (node (lf 8523341879) (lf 9150512888952648220702) (lf 8523341879) (lf 8523341879)) (node (lf 1794139) (lf 891801246972297238) (lf 1794139) (lf 1794139)) (node (lf 13946306041455445753914) (lf 7305649321597894688782) (lf 13946306041455445753914) (lf 13946306041455445753914)))) (node (node (node (lf 40133315338245) (lf 3383707) (lf 9076599807470062682134) (lf 40133315338245)) (node (lf 1417261) (lf 7600833261072361553944) (lf 1417261) (lf 1417261)) (node (lf 14564270279) (lf 9297996778346138517550) (lf 14564270279) (lf 14564270279)) (node (lf 778273) (lf 17248977012) (lf 778273) (lf 778273))) (node (node (lf 13892722831) (lf 3359035) (lf 11006738468) (lf 13892722831)) (node (lf 12685058227) (lf 7822131141761518780444) (lf 12685058227) (lf 12685058227)) (node (lf 8781650092566125297862) (lf 8855419042361449857082) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722466349) (lf 6051171642093026263048) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 963870386419859607) (lf 3482023) (lf 9002920926362240368678) (lf 963870386419859607)) (node (lf 1531963) (lf 7822176178857304195102) (lf 1531963) (lf 1531963)) (node (lf 52232641470487) (lf 738678858970333196) (lf 52232641470487) (lf 52232641470487)) (node (lf 1117027414004367540) (lf 7231817308207136849932) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 105014032031895) (lf 7895981161854204739600) (lf 945853785531105330) (lf 105014032031895)) (node (lf 516153) (lf 6715425583125804515368) (lf 516153) (lf 516153)) (node (lf 138003542139083) (lf 1157522971104264218) (lf 138003542139083) (lf 138003542139083)) (node (lf 9372076526007534436538) (lf 7231925395697705566222) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 13490135177) (lf 3162391) (lf 9003083047152732979222) (lf 13490135177)) (node (lf 131403519221927) (lf 7896017195049270280216) (lf 131403519221927) (lf 131403519221927)) (node (lf 129206509478091) (lf 9371909855430677545006) (lf 129206509478091) (lf 129206509478091)) (node (lf 2105565) (lf 1157560357318737988) (lf 2105565) (lf 2105565))) (node (node (lf 97316511015053) (lf 3293511) (lf 8781532974780047196196) (lf 97316511015053)) (node (lf 34638307680279) (lf 9371702679952213475356) (lf 34638307680279) (lf 34638307680279)) (node (lf 14027448521) (lf 9372026965513663807564) (lf 14027448521) (lf 14027448521)) (node (lf 140203907735727) (lf 7231862342004387381256) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 50029859659795) (lf 3195259) (lf 115461874925636) (lf 50029859659795)) (node (lf 1126004373065261234) (lf 6862999530218191224862) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 135804116164807) (lf 1157559254048997388) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805995245751) (lf 97865930522636) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1319071) (lf 9372026932528314974224) (lf 9076870048736472842308) (lf 1319071)) (node (lf 1548449) (lf 7600896320263237877800) (lf 1548449) (lf 1548449)) (node (lf 9224371956933029609626) (lf 891802896977936420) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609204125884) (lf 1071934784022609934) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 24740957921293) (lf 3440925) (lf 107762474844186) (lf 24740957921293)) (node (lf 7583703057) (lf 7822320290746845429784) (lf 7583703057) (lf 7583703057)) (node (lf 114912724082829) (lf 9371783759039157452854) (lf 114912724082829) (lf 114912724082829)) (node (lf 958501) (lf 1107996569813041226) (lf 958501) (lf 958501))) (node (node (lf 14295670937) (lf 3359055) (lf 9076743930354720194596) (lf 14295670937)) (node (lf 100617327796375) (lf 9371765730346996776988) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410953392339) (lf 9372081032898448162936) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132323012656) (lf 134149546344456) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 119859250954395) (lf 3473791) (lf 134153975529546) (lf 119859250954395)) (node (lf 12685107381) (lf 8855274911780210950174) (lf 12685107381) (lf 12685107381)) (node (lf 5973401625) (lf 88520216379406) (lf 5973401625) (lf 5973401625)) (node (lf 13872528070710259286072) (lf 9224254819355742208012) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1368103) (lf 6420178589958019465240) (lf 1107996566927278154) (lf 1368103)) (node (lf 5167947781) (lf 8043744278822639026216) (lf 5167947781) (lf 5167947781)) (node (lf 14832804045) (lf 1157555957258895398) (lf 14832804045) (lf 14832804045)) (node (lf 140204310257855) (lf 7231862349700968775702) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 1368201) (lf 3252619) (lf 108861718052886) (lf 1368201)) (node (lf 101716168335525) (lf 7527028270378879615000) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503843527) (lf 9372080991117006307372) (lf 15503843527) (lf 15503843527)) (node (lf 14967070879) (lf 14094180434) (lf 14967070879) (lf 14967070879))) (node (node (lf 43433863553039) (lf 3457325) (lf 1125984577426128922) (lf 43433863553039)) (node (lf 133053122248883) (lf 9372026936926361485336) (lf 133053122248883) (lf 133053122248883)) (node (lf 131405666967755) (lf 7600959380553625829434) (lf 131405666967755) (lf 131405666967755)) (node (lf 136355549855912) (lf 1126030759531855982) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 10256777044239291973655) (lf 3514795) (lf 7453367402570055188518) (lf 10256777044239291973655)) (node (lf 8120639529) (lf 9150566931048665137180) (lf 8120639529) (lf 8120639529)) (node (lf 14295916741) (lf 1157540562082611208) (lf 14295916741) (lf 14295916741)) (node (lf 66528305913909) (lf 945830695786921992) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 34636696870935) (lf 7379409277394614468624) (lf 8781532982476628590642) (lf 34636696870935)) (node (lf 12819325111) (lf 9371909846634584522782) (lf 12819325111) (lf 12819325111)) (node (lf 67626341195803) (lf 141297311383574) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204713140459) (lf 747675610717143054) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 22541666230281) (lf 3326217) (lf 8781532967083465801750) (lf 22541666230281)) (node (lf 97318390243469) (lf 7379481339386699038744) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564270277) (lf 7822320302841473335342) (lf 14564270277) (lf 14564270277)) (node (lf 761889) (lf 16778215457) (lf 761889) (lf 761889))) (node (node (lf 1187857) (lf 3408193) (lf 137449960325156) (lf 1187857)) (node (lf 12416622757) (lf 9150296715071022415900) (lf 12416622757) (lf 12416622757)) (node (lf 8781650092566125265038) (lf 9298239979323086733370) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574799) (lf 639585921125171208) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10330573028833030774792) (lf 3252619) (lf 1098969576329019430) (lf 10330573028833030774792)) (node (lf 67623924949019) (lf 9297915704756752678942) (lf 67623924949019) (lf 67623924949019)) (node (lf 65427317907479) (lf 9395511308) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827109511255) (lf 7231862344203410636812) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 122608365592731) (lf 7600842263873569800208) (lf 1107983372787744818) (lf 122608365592731)) (node (lf 499761) (lf 7896017203845363302440) (lf 499761) (lf 499761)) (node (lf 138003676356819) (lf 945844442769276954) (lf 138003676356819) (lf 138003676356819)) (node (lf 68727732019261) (lf 8781451897892126474254) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 110512261177481) (lf 3293463) (lf 7231862351899992031258) (lf 110512261177481)) (node (lf 1071961176731410598) (lf 7600878297068635340824) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 119860593524939) (lf 9372080992216517935150) (lf 119860593524939) (lf 119860593524939)) (node (lf 1777825) (lf 1157536168196784198) (lf 1777825) (lf 1777825))) (node (node (lf 7674566190327676371080) (lf 3490121) (lf 7453376408669798318116) (lf 7674566190327676371080)) (node (lf 34638307581975) (lf 6715398554930970476572) (lf 34638307581975) (lf 34638307581975)) (node (lf 16174948557) (lf 9371909873022863589454) (lf 16174948557) (lf 16174948557)) (node (lf 140203773452495) (lf 91268592222216) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 50031738707979) (lf 3309947) (lf 135253084520516) (lf 50031738707979)) (node (lf 1126004372998078618) (lf 7379517371482252951582) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 135804653068439) (lf 1157507577135939598) (lf 135804653068439) (lf 135804653068439)) (node (lf 135805189939383) (lf 115458116829196) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1351717) (lf 6346382606463792283672) (lf 9076707920249398837318) (lf 1351717)) (node (lf 2105529) (lf 7527172394363048755240) (lf 2105529) (lf 2105529)) (node (lf 8389369947) (lf 1157560355171254308) (lf 8389369947) (lf 8389369947)) (node (lf 115457138711704186634747966) (lf 6051225692985136201750) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 80999653353768227677749252) (lf 3408159) (lf 130852219371546) (lf 80999653353768227677749252)) (node (lf 11879686313) (lf 9150485864056349065240) (lf 11879686313) (lf 11879686313)) (node (lf 114912724033677) (lf 9150485880549023481910) (lf 114912724033677) (lf 114912724033677)) (node (lf 1892551) (lf 141301337915474) (lf 1892551) (lf 1892551))) (node (node (lf 116560313417880) (lf 3293523) (lf 1125990074984267812) (lf 116560313417880)) (node (lf 135802505322647) (lf 7822257242551085383708) (lf 135802505322647) (lf 135802505322647)) (node (lf 133055538430163) (lf 725156514947497992) (lf 133055538430163) (lf 133055538430163)) (node (lf 1153054011731607728) (lf 7748434226463977652232) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 51129237069837) (lf 5829855753602429288464) (lf 130855977467986) (lf 51129237069837)) (node (lf 12685058221) (lf 7527172388865490616350) (lf 12685058221) (lf 12685058221)) (node (lf 5973286937) (lf 1157559254183215118) (lf 5973286937) (lf 5973286937)) (node (lf 136905775554745) (lf 9002956940865608237068) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 161631833489447) (lf 7379409281792660979736) (lf 1099009158747635820) (lf 161631833489447)) (node (lf 116561924391109) (lf 9372080988917983051816) (lf 116561924391109) (lf 116561924391109)) (node (lf 14832738461) (lf 1125991177113255974) (lf 14832738461) (lf 14832738461)) (node (lf 9445881521099197104318) (lf 738672809508896790) (lf 9445881521099197104318) (lf 9445881521099197104318)))))) (node (node (node (node (node (lf 155653) (lf 1056889) (lf 91269531746326) (lf 155653)) (node (lf 15503532199) (lf 8043492068447412797464) (lf 15503532199) (lf 15503532199)) (node (lf 47834058006599) (lf 7379535393577343860780) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604059) (lf 17248436274) (lf 8523604059) (lf 8523604059))) (node (node (lf 112710479126669) (lf 3227943) (lf 7453286331179692605466) (lf 112710479126669)) (node (lf 16174686353) (lf 7822347312344609701912) (lf 16174686353) (lf 16174686353)) (node (lf 990906280989720716) (lf 9150512902146787754038) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16577781959) (lf 1108000967859552338) (lf 16577781959) (lf 16577781959))) (node (node (lf 17044108140563) (lf 3424599) (lf 97867675353126) (lf 17044108140563)) (node (lf 9076626847213796245654) (lf 9297996768450533867548) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544200349672429731908) (lf 1157507576733286408) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16846348531) (lf 8781532959386884407304) (lf 16846348531) (lf 16846348531))) (node (node (lf 85837127663781805736280076) (lf 5829873768000938803216) (lf 16375513196) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 9150485867354883948574) (lf 16980091037) (lf 16980091037)) (node (lf 14564384921) (lf 1157509776696098838) (lf 14564384921) (lf 14564384921)) (node (lf 2056315) (lf 675618016679084046) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1368215) (lf 3326211) (lf 134150485868566) (lf 1368215)) (node (lf 11342766217) (lf 8855193843688383250456) (lf 11342766217) (lf 11342766217)) (node (lf 12101460473106039095304) (lf 7896026214343152943150) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 14966972575) (lf 2105452) (lf 14966972575) (lf 14966972575))) (node (node (lf 9961448981879765196810) (lf 3277107) (lf 747687705345048612) (lf 9961448981879765196810)) (node (lf 64324987412517) (lf 6420178592157042720796) (lf 64324987412517) (lf 64324987412517)) (node (lf 131405532717255) (lf 9150485882748046737466) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943819) (lf 5534653800828964536328) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282175639) (lf 3285391) (lf 891803992932794406) (lf 12282175639)) (node (lf 16711622839) (lf 6346436652957855711262) (lf 16711622839) (lf 16711622839)) (node (lf 16443416773) (lf 1125988426656464904) (lf 16443416773) (lf 16443416773)) (node (lf 139104664576181) (lf 6051171644292049518604) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 34636696838159) (lf 6346436645261274316816) (lf 7748524321546269409330) (lf 34636696838159)) (node (lf 12819292319) (lf 9372026940224896368670) (lf 12819292319) (lf 12819292319)) (node (lf 104576584825608357357961290) (lf 1157560354231730198) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 138005018534075) (lf 111060204470286) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 9740205143287027277828) (lf 3260687) (lf 909809595349286934) (lf 9740205143287027277828)) (node (lf 846773498580074636) (lf 8043564126041450856472) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 50033081294923) (lf 7896134300734210031662) (lf 50033081294923) (lf 50033081294923)) (node (lf 1827037) (lf 141299190431794) (lf 1827037) (lf 1827037))) (node (node (lf 44531361898505) (lf 3547567) (lf 801730900873592868) (lf 44531361898505)) (node (lf 16443154597) (lf 6715371533333206204444) (lf 16443154597) (lf 16443154597)) (node (lf 5436465169) (lf 9150548940839411433544) (lf 5436465169) (lf 5436465169)) (node (lf 1648379043718479918) (lf 8781325793804024987656) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7969822190145161576584) (lf 3408249) (lf 11946262578) (lf 7969822190145161576584)) (node (lf 138001394393267) (lf 8043555122140730982430) (lf 138001394393267) (lf 138001394393267)) (node (lf 119311441748167) (lf 1157532865769537548) (lf 119311441748167) (lf 119311441748167)) (node (lf 1684415537855774774) (lf 9076536751577721241612) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 8191210140627843104910) (lf 9371765723749927010320) (lf 8781541999571487998020) (lf 8191210140627843104910)) (node (lf 1564861) (lf 7600878305864728363048) (lf 1564861) (lf 1564861)) (node (lf 138003407855819) (lf 11007172644) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672121417788) (lf 8781532962685419290638) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 5033271307) (lf 3490073) (lf 9076536759274302636058) (lf 5033271307)) (node (lf 3288719401) (lf 9297978751853001097240) (lf 3288719401) (lf 3288719401)) (node (lf 59928551710789) (lf 7896107282434980642868) (lf 59928551710789) (lf 59928551710789)) (node (lf 1990887) (lf 1107994370789785670) (lf 1990887) (lf 1990887))) (node (node (lf 3422740499) (lf 3260747) (lf 7748542328248197529636) (lf 3422740499)) (node (lf 101717107957911) (lf 8043564128240474112028) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728595) (lf 9372081009808703979598) (lf 1728595) (lf 1728595)) (node (lf 9372026984762366017710) (lf 97865662087176) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 102815008792731) (lf 3441021) (lf 130855172161606) (lf 102815008792731)) (node (lf 8389107771) (lf 9371765731446508404766) (lf 8389107771) (lf 8389107771)) (node (lf 9076770979996205891734) (lf 10805690382) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9372063017957162926262) (lf 137448349712396) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 3557072901) (lf 7600761203478323494936) (lf 1098987168515063878) (lf 3557072901)) (node (lf 1613893) (lf 9150485872852442087464) (lf 1613893) (lf 1613893)) (node (lf 8389369933) (lf 17248337958) (lf 8389369933) (lf 8389369933)) (node (lf 140204578889951) (lf 7305604289999667413014) (lf 140204578889951) (lf 140204578889951))))) (node (node (node (node (lf 2483101701) (lf 2105593) (lf 747680008763654166) (lf 2483101701)) (node (lf 1035927981531660455) (lf 9371657641756916432920) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 179226167279687) (lf 7896107278036934131756) (lf 179226167279687) (lf 179226167279687)) (node (lf 6376054815) (lf 13288128545) (lf 6376054815) (lf 6376054815))) (node (node (lf 112160656195725) (lf 3408169) (lf 7453376403172240179226) (lf 112160656195725)) (node (lf 1378131176279400466) (lf 9298086838244058185752) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 43435743043599) (lf 9150548930943806783542) (lf 43435743043599) (lf 43435743043599)) (node (lf 16711999657) (lf 134151224066156) (lf 16711999657) (lf 16711999657))) (node (node (lf 30238650327059) (lf 3490139) (lf 115459861659686) (lf 30238650327059)) (node (lf 3825655861) (lf 9150485866255372320796) (lf 3825655861) (lf 3825655861)) (node (lf 119311307530437) (lf 1157516372826439688) (lf 119311307530437) (lf 119311307530437)) (node (lf 16846315699) (lf 891787500258377736) (lf 16846315699) (lf 16846315699))) (node (node (lf 14832345243) (lf 7379400270195359711248) (lf 135255903092846) (lf 14832345243)) (node (lf 4228341791) (lf 9371864810638310735902) (lf 4228341791) (lf 4228341791)) (node (lf 16711885001) (lf 10805755926) (lf 16711885001) (lf 16711885001)) (node (lf 69827243499579) (lf 693632415188598798) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 1122313) (lf 3482023) (lf 801723204292198422) (lf 1122313)) (node (lf 12416524453) (lf 6420241640352802766872) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 7600896323561772761134) (lf 13490512069) (lf 13490512069)) (node (lf 778329) (lf 16375513121) (lf 778329) (lf 778329))) (node (node (lf 9961593105864873598986) (lf 3424565) (lf 108862657576996) (lf 9961593105864873598986)) (node (lf 101716973740197) (lf 7379409283991684235292) (lf 101716973740197) (lf 101716973740197)) (node (lf 131405532717199) (lf 9298086856935755857978) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584194637) (lf 630578721870413832) (lf 7584194637) (lf 7584194637))) (node (node (lf 14429708439) (lf 3408241) (lf 9224263840848648126502) (lf 14429708439)) (node (lf 12416524441) (lf 6862945487022662680606) (lf 12416524441) (lf 12416524441)) (node (lf 48934106587159) (lf 725164211797442572) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104664330421) (lf 6125012663782550487052) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 86441664369572614550798358) (lf 6420241635954756255760) (lf 909824988512075826) (lf 86441664369572614550798358)) (node (lf 17114325151) (lf 6641611585233067819048) (lf 17114325151) (lf 17114325151)) (node (lf 121510733439179) (lf 10335035418) (lf 121510733439179) (lf 121510733439179)) (node (lf 9372081034555501002938) (lf 134149948997646) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 11342585993) (lf 3457297) (lf 1071939182069121046) (lf 11342585993)) (node (lf 61026049777679) (lf 6715425574329711493144) (lf 61026049777679) (lf 61026049777679)) (node (lf 1486237360156401674) (lf 8855401021365870575662) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1826977) (lf 1157562555134066738) (lf 1826977) (lf 1826977))) (node (node (lf 82209907429036952849072136) (lf 3211591) (lf 9224173767756588924964) (lf 82209907429036952849072136)) (node (lf 31339772698647) (lf 7895963154052764991516) (lf 31339772698647) (lf 31339772698647)) (node (lf 5436416017) (lf 8855365009061525962828) (lf 5436416017) (lf 5436416017)) (node (lf 132507192090799) (lf 6125057697579801018376) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 32437673631771) (lf 3506553) (lf 137450899849266) (lf 32437673631771)) (node (lf 138001528610971) (lf 7600842271570151194654) (lf 138001528610971) (lf 138001528610971)) (node (lf 122609976631495) (lf 141296640294924) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204444672183) (lf 7231871351402665394188) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 270365) (lf 7896125277042280857616) (lf 1071964470836559940) (lf 270365)) (node (lf 2105535) (lf 9150404808059149271080) (lf 2105535) (lf 2105535)) (node (lf 9224371956933029675210) (lf 882795697723179044) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606975676) (lf 9002920913168100835342) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1155085) (lf 3277083) (lf 7453232287984164061210) (lf 1155085)) (node (lf 7583703085) (lf 7896044216647034552344) (lf 7583703085) (lf 7583703085)) (node (lf 100344237589254090412032012) (lf 9372026952319524274228) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 892997) (lf 141300801044554) (lf 892997) (lf 892997))) (node (node (lf 5570453523) (lf 3391821) (lf 9224281854147646013476) (lf 5570453523)) (node (lf 105015642841255) (lf 7379517370382741323804) (lf 105015642841255) (lf 105015642841255)) (node (lf 1522263958689046546) (lf 9372026973210245202010) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 9372022478413690945710) (lf 115457848393736) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 102265185861787) (lf 3359103) (lf 115462277578826) (lf 102265185861787)) (node (lf 4094009373) (lf 7822257243650597011486) (lf 4094009373) (lf 4094009373)) (node (lf 5973401685) (lf 891801246435426318) (lf 5973401685) (lf 5973401685)) (node (lf 66528440393785) (lf 9002812825677532119052) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 11544101029) (lf 9371648634557661675544) (lf 9002956974950468698186) (lf 11544101029)) (node (lf 46734143692805) (lf 7896134297435675148328) (lf 46734143692805) (lf 46734143692805)) (node (lf 14832853197) (lf 945847192018108454) (lf 14832853197) (lf 14832853197)) (node (lf 140204578693311) (lf 9076491721079005593622) (lf 140204578693311) (lf 140204578693311))))) (node (node (node (node (lf 4630814725) (lf 3195139) (lf 9224119716864478986262) (lf 4630814725)) (node (lf 10920724719606218145800) (lf 6715371531134182948888) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13893181639) (lf 9298140892434703007788) (lf 13893181639) (lf 13893181639)) (node (lf 14967070935) (lf 13557309514) (lf 14967070935) (lf 14967070935))) (node (node (lf 1171471) (lf 3375405) (lf 9076707896060143026202) (lf 1171471)) (node (lf 133602945179827) (lf 9150548914451132366872) (lf 133602945179827) (lf 133602945179827)) (node (lf 100949364644900102929465414) (lf 9298276005921082507318) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16174882985) (lf 141304022384748) (lf 16174882985) (lf 16174882985))) (node (node (lf 10256777031044749778962) (lf 3440993) (lf 137450094542886) (lf 10256777031044749778962)) (node (lf 3825639449) (lf 8043708243428550230044) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206611) (lf 891801246032773128) (lf 134705007206611) (lf 134705007206611)) (node (lf 8389599349) (lf 909801898767892488) (lf 8389599349) (lf 8389599349))) (node (node (lf 8117414157133615939724) (lf 6198817656675055681552) (lf 137455463252086) (lf 8117414157133615939724)) (node (lf 4228243487) (lf 9371873817837565493278) (lf 4228243487) (lf 4228243487)) (node (lf 67626206978075) (lf 909815645481811990) (lf 67626206978075) (lf 67626206978075)) (node (lf 1702428837122097210) (lf 738668411462385678) (lf 1702428837122097210) (lf 1702428837122097210)))) (node (node (node (lf 22541666164741) (lf 3178761) (lf 9224173760060007530518) (lf 22541666164741)) (node (lf 59926403915789) (lf 6641611576436974796824) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512009) (lf 9371783754641110941742) (lf 13490512009) (lf 13490512009)) (node (lf 761945) (lf 16509747233) (lf 761945) (lf 761945))) (node (node (lf 113810124972175) (lf 3506491) (lf 130852890460196) (lf 113810124972175)) (node (lf 12148170917) (lf 7895918118056491204636) (lf 12148170917) (lf 12148170917)) (node (lf 8191291231262545068174) (lf 9150566947541339553850) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68726792233005) (lf 78074452492296) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1253401) (lf 3506545) (lf 9224281855247157641254) (lf 1253401)) (node (lf 33539064487963) (lf 7895963155152276619294) (lf 33539064487963) (lf 33539064487963)) (node (lf 65426781003847) (lf 1157515273583230988) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135041812513849524) (lf 6125057699778824273932) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 122606218076311) (lf 6715398548333900709904) (lf 9002956961756329164850) (lf 122606218076311)) (node (lf 516145) (lf 7379508369780556333096) (lf 516145) (lf 516145)) (node (lf 121510733373595) (lf 882794047985975322) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 7305712371992677990414) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13490266249) (lf 3211543) (lf 9076897045045469675542) (lf 13490266249)) (node (lf 131404458746023) (lf 6863008534118911098904) (lf 131404458746023) (lf 131404458746023)) (node (lf 129207314784459) (lf 9298239972726016966702) (lf 129207314784459) (lf 129207314784459)) (node (lf 1810593) (lf 1126007669787672644) (lf 1810593) (lf 1810593))) (node (node (lf 114908697059469) (lf 3342663) (lf 9002893903664964468772) (lf 114908697059469)) (node (lf 30239992635415) (lf 7379472334386467536924) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948559) (lf 9372062994310682837068) (lf 16174948559) (lf 16174948559)) (node (lf 132507191861423) (lf 738665112927502344) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 32437673615371) (lf 3219847) (lf 13154222148) (lf 32437673615371)) (node (lf 9224227824150620029082) (lf 7379508364282998194206) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 118211661586583) (lf 1107974028415385612) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310323415) (lf 107761535320076) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1319069) (lf 9372080975723843518480) (lf 7748542346939895201862) (lf 1319069)) (node (lf 2105533) (lf 7822257249148155150376) (lf 2105533) (lf 2105533)) (node (lf 1810525) (lf 945846092506480676) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 1098956382189486094) (lf 2089087) (lf 2089087)))) (node (node (node (lf 42333143965709) (lf 3473693) (lf 108861986488346) (lf 42333143965709)) (node (lf 11879702701) (lf 7896107267041817853976) (lf 11879702701) (lf 11879702701)) (node (lf 121509793849541) (lf 7822320307239519846454) (lf 121509793849541) (lf 121509793849541)) (node (lf 565285) (lf 1157560357721391178) (lf 565285) (lf 565285))) (node (node (lf 14295670941) (lf 3195219) (lf 9224317882944665042980) (lf 14295670941)) (node (lf 135801968418983) (lf 7379535384781250838556) (lf 135801968418983) (lf 135801968418983)) (node (lf 1089990970954121427) (lf 88520216551438) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 13577380161132188794928) (lf 135249057988616) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 119859250970779) (lf 3506559) (lf 135253487173706) (lf 119859250970779)) (node (lf 12685107373) (lf 9150422816960100646942) (lf 12685107373) (lf 12685107373)) (node (lf 8120901717) (lf 141296774512654) (lf 8120901717) (lf 8120901717)) (node (lf 13872528070710125068344) (lf 891789699281633292) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 30239724216359) (lf 6641539518842936737816) (lf 9003083075740035301450) (lf 30239724216359)) (node (lf 5704818693) (lf 9150548923247225389096) (lf 5704818693) (lf 5704818693)) (node (lf 16980353237) (lf 1157559255793827878) (lf 16980353237) (lf 16980353237)) (node (lf 140203773386943) (lf 7305649325995941199894) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1630345) (lf 3260675) (lf 111060741341206) (lf 1630345)) (node (lf 92919941079177) (lf 7600815246673852039192) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035945575865450695) (lf 7379508373079091216430) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 14967038159) (lf 17248698450) (lf 14967038159) (lf 14967038159))) (node (node (lf 25840603750411) (lf 3506477) (lf 91270471270436) (lf 25840603750411)) (node (lf 133053390684339) (lf 9372062965723380514840) (lf 133053390684339) (lf 133053390684339)) (node (lf 114912858300559) (lf 7822320309438543102010) (lf 114912858300559) (lf 114912858300559)) (node (lf 131956832010408) (lf 1157560360539963508) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 10256777044239291965458) (lf 3539297) (lf 9076680881059448520742) (lf 10256777044239291965458)) (node (lf 8120639513) (lf 9298140883638609985564) (lf 8120639513) (lf 8120639513)) (node (lf 16443416787) (lf 141296371859464) (lf 16443416787) (lf 16443416787)) (node (lf 8389566517) (lf 9002956938666584981512) (lf 8389566517) (lf 8389566517))) (node (node (lf 52228882915351) (lf 7526983229984559317008) (lf 9002893911361545863218) (lf 52228882915351)) (node (lf 12819325103) (lf 8855419026968287068190) (lf 12819325103) (lf 12819325103)) (node (lf 67626072694859) (lf 1157555956185153558) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067163867) (lf 9002758783581515202574) (lf 139105067163867) (lf 139105067163867)))) (node (node (node (lf 40133852274697) (lf 3178765) (lf 9002893895968383074326) (lf 40133852274697)) (node (lf 103915460010125) (lf 7527055291976643887128) (lf 103915460010125) (lf 103915460010125)) (node (lf 119310502109321) (lf 7896107279136445759534) (lf 119310502109321) (lf 119310502109321)) (node (lf 1056857) (lf 17249026170) (lf 1056857) (lf 1056857))) (node (node (lf 9346855575561) (lf 3440961) (lf 7231925407792333471780) (lf 9346855575561)) (node (lf 16443187381) (lf 9297870667660967264284) (lf 16443187381) (lf 16443187381)) (node (lf 8781650092016033906830) (lf 9372026955618059157562) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574767) (lf 6051207670890045292552) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10268893321) (lf 3277175) (lf 107764085456946) (lf 10268893321)) (node (lf 11585104751533025091634) (lf 6862963501421172195358) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 65426780905495) (lf 10805673996) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827109511223) (lf 7305649320498383061004) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 122608365592719) (lf 7895990169053459496976) (lf 9003083062545895768114) (lf 122608365592719)) (node (lf 499745) (lf 8043591156435308150824) (lf 499745) (lf 499745)) (node (lf 122610245066907) (lf 1157540563290570778) (lf 122610245066907) (lf 122610245066907)) (node (lf 68727329366109) (lf 9002812826777043746830) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 110512261243017) (lf 3326231) (lf 7305649328194964455450) (lf 110512261243017)) (node (lf 1071953480082833550) (lf 7822239225953552613400) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 128656686547147) (lf 7379517383576880857140) (lf 128656686547147) (lf 128656686547147)) (node (lf 2105553) (lf 945864784204152902) (lf 2105553) (lf 2105553))) (node (node (lf 7674638256168252850316) (lf 3539273) (lf 891802893421166628) (lf 7674638256168252850316)) (node (lf 65425170161687) (lf 6862972507520915324956) (lf 65425170161687) (lf 65425170161687)) (node (lf 14027432081) (lf 9371927887421373104206) (lf 14027432081) (lf 14027432081)) (node (lf 140203773452463) (lf 6567788562548890320904) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 85231410240267290920763402) (lf 3342715) (lf 137452107808836) (lf 85231410240267290920763402)) (node (lf 1548349) (lf 7527091324072197799966) (lf 1548349) (lf 1548349)) (node (lf 135804116066455) (lf 738678859104550926) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372063017957968363734) (lf 9396125708) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 24741763391493) (lf 6420169582758764707864) (lf 9224281872839343685702) (lf 24741763391493)) (node (lf 1450145) (lf 7600959370658021179432) (lf 1450145) (lf 1450145)) (node (lf 6241869853) (lf 1125990077601628196) (lf 6241869853) (lf 6241869853)) (node (lf 115457138711704186634616894) (lf 6125012669280108625942) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 81000833945388945089052676) (lf 3440927) (lf 134150754304026) (lf 81000833945388945089052676)) (node (lf 11879686289) (lf 9298059816646293913624) (lf 11879686289) (lf 11879686289)) (node (lf 121509793800333) (lf 9371846809433940754486) (lf 121509793800333) (lf 121509793800333)) (node (lf 1892519) (lf 1071972170840522834) (lf 1892519) (lf 1892519))) (node (node (lf 14228553880) (lf 3342675) (lf 9076870031144286797860) (lf 14228553880)) (node (lf 135801968320663) (lf 7896044218846057807900) (lf 135801968320663) (lf 135801968320663)) (node (lf 133055538446547) (lf 1157502079175065608) (lf 133055538446547) (lf 133055538446547)) (node (lf 16577896691) (lf 8781451894593591590920) (lf 16577896691) (lf 16577896691))) (node (node (lf 51131384569883) (lf 6346364587667236257808) (lf 134154512400466) (lf 51131384569883)) (node (lf 12685058205) (lf 7600959365160463040542) (lf 12685058205) (lf 12685058205)) (node (lf 8120901657) (lf 1107974028549603342) (lf 8120901657) (lf 8120901657)) (node (lf 16712130777) (lf 1125976880844734476) (lf 16712130777) (lf 16712130777))) (node (node (lf 161631833538599) (lf 7526983234382605828120) (lf 1108016358136594540) (lf 161631833538599)) (node (lf 13691846853) (lf 7527055302971760164908) (lf 13691846853) (lf 13691846853)) (node (lf 16980353181) (lf 1157562554328760358) (lf 16980353181) (lf 16980353181)) (node (lf 9445881518900173848766) (lf 8781388851895389683734) (lf 9445881518900173848766) (lf 9445881518900173848766)))))) (node (node (node (node (node (lf 155659) (lf 1056881) (lf 7231871356900223533078) (lf 155659)) (node (lf 12282355879) (lf 8855148807692109463576) (lf 12282355879) (lf 12282355879)) (node (lf 1468220762757857351) (lf 8043618180232095678508) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6376087583) (lf 13153894433) (lf 6376087583) (lf 6376087583))) (node (node (lf 112711552868493) (lf 3260711) (lf 801725403315453978) (lf 112711552868493)) (node (lf 1466419) (lf 7896134288639582126104) (lf 1466419) (lf 1466419)) (node (lf 1695823) (lf 9371873831031705026614) (lf 1695823) (lf 1695823)) (node (lf 16577781927) (lf 1157560358258262098) (lf 16577781927) (lf 16577781927))) (node (node (lf 30238650343447) (lf 3473751) (lf 107763280150566) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 9371783744745506291740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308438262711230546) (lf 725164211529007112) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16577880275) (lf 9002893888271801679880) (lf 16577880275) (lf 16577880275))) (node (node (lf 10478164998020239958028) (lf 6198808649475800924176) (lf 16509747308) (lf 10478164998020239958028)) (node (lf 1564735) (lf 9298059819944828796958) (lf 1564735) (lf 1564735)) (node (lf 14564368585) (lf 747686058896179222) (lf 14564368585) (lf 14564368585)) (node (lf 69827377979483) (lf 9002686725987477143566) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 1630359) (lf 3350935) (lf 135249997512726) (lf 1630359)) (node (lf 97318121808009) (lf 9150341748868272947224) (lf 97318121808009) (lf 97318121808009)) (node (lf 12101460473106039078920) (lf 9150404811357684154414) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 17114587295) (lf 15972810785) (lf 17114587295) (lf 17114587295))) (node (node (lf 9961593097067841052682) (lf 3309875) (lf 9002758795676143108132) (lf 9961593097067841052682)) (node (lf 11363464596172608782372) (lf 6641539521041959993372) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 113813078204559) (lf 9298059835337991585850) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250187) (lf 76974940848136) (lf 16846250187) (lf 16846250187))) (node (node (lf 14429659287) (lf 3309935) (lf 8781541983078813581350) (lf 14429659287)) (node (lf 12416622761) (lf 6420223629252828135454) (lf 12416622761) (lf 12416622761)) (node (lf 9003002018649834406084) (lf 725157614727577612) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028053) (lf 78074720927756) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 52228882882575) (lf 6420223621556246741008) (lf 891810590002561074) (lf 52228882882575)) (node (lf 17114325175) (lf 9372080983420424912926) (lf 17114325175) (lf 17114325175)) (node (lf 104575551798932480008470554) (lf 1125988427595989014) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 138004481663163) (lf 115458251046926) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 9740205152083120300036) (lf 3293455) (lf 9002920917566147346454) (lf 9740205152083120300036)) (node (lf 1433647) (lf 9150368770466037219352) (lf 1433647) (lf 1433647)) (node (lf 50033081278475) (lf 9150512897748741242926) (lf 50033081278475) (lf 50033081278475)) (node (lf 1827033) (lf 1157559256599134258) (lf 1827033) (lf 1827033))) (node (node (lf 44531361882121) (lf 3178821) (lf 8781451909986754379812) (lf 44531361882121)) (node (lf 9002857885867424759972) (lf 6862945485923151052828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7583965261) (lf 9372026963314640552008) (lf 7583965261) (lf 7583965261)) (node (lf 1648386740299874350) (lf 9076473698983914684424) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1269787) (lf 3424633) (lf 130853829984306) (lf 1269787)) (node (lf 138001394393243) (lf 6715398556030482104350) (lf 138001394393243) (lf 138001394393243)) (node (lf 135804250415315) (lf 891801246301208588) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775538391) (lf 9224110704167666089996) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 8191210140627843072142) (lf 8043618164838932889616) (lf 9002902928456405270596) (lf 8191210140627843072142)) (node (lf 1564857) (lf 7822239234749645635624) (lf 1564857) (lf 1564857)) (node (lf 120410684874907) (lf 11006910500) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792886373586534460) (lf 9002893891570336563214) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1812062219) (lf 3522841) (lf 91269800181786) (lf 1812062219)) (node (lf 3288719377) (lf 9371765728147973521432) (lf 3288719377) (lf 3288719377)) (node (lf 42336231399437) (lf 8043681235024925491252) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990891) (lf 1126008769299300422) (lf 1990891) (lf 1990891))) (node (node (lf 5570224147) (lf 3293515) (lf 909817291930681380) (lf 5570224147)) (node (lf 135802102669491) (lf 6862999529118679597084) (lf 135802102669491) (lf 135802102669491)) (node (lf 50033618231379) (lf 9372026969911710318676) (lf 50033618231379) (lf 50033618231379)) (node (lf 8855513644349823500462) (lf 107761266884616) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 120407194837147) (lf 3473789) (lf 134153707094086) (lf 120407194837147)) (node (lf 4094074925) (lf 7379535385880762466334) (lf 4094074925) (lf 4094074925)) (node (lf 9076798002144061472918) (lf 17248141326) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9372058511608756486326) (lf 7231925394598193938444) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 99517413531813) (lf 7895909108658213191704) (lf 1107994367904022598) (lf 99517413531813)) (node (lf 46734412161093) (lf 9298059825442386935848) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241755165) (lf 882796797234806822) (lf 6241755165) (lf 6241755165)) (node (lf 140204578889919) (lf 7453178242589612261398) (lf 140204578889919) (lf 140204578889919))))) (node (node (node (node (lf 4630585349) (lf 2105585) (lf 8781397859094644441110) (lf 4630585349)) (node (lf 1384489) (lf 6346436649659320827928) (lf 1384489) (lf 1384489)) (node (lf 179226167328839) (lf 9150485875051465343020) (lf 179226167328839) (lf 179226167328839)) (node (lf 8523604047) (lf 13288874054) (lf 8523604047) (lf 8523604047))) (node (node (lf 112161729937549) (lf 3424553) (lf 7748542322750639390746) (lf 112161729937549)) (node (lf 1378133375302656018) (lf 9371873814539030609944) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 61028197556239) (lf 9298122883533751631926) (lf 61028197556239) (lf 61028197556239)) (node (lf 15503794345) (lf 141303619682412) (lf 15503794345) (lf 15503794345))) (node (node (lf 47830836371475) (lf 3318163) (lf 11140956198) (lf 47830836371475)) (node (lf 3825655833) (lf 9371846795140289593372) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771155) (lf 9127075848) (lf 134704738771155) (lf 134704738771155)) (node (lf 16309182643) (lf 9002902895471056437256) (lf 16309182643) (lf 16309182643))) (node (node (lf 121506572230797) (lf 7600761199080276983824) (lf 137454926381166) (lf 121506572230797)) (node (lf 8523341883) (lf 7896134291938117009438) (lf 8523341883) (lf 8523341883)) (node (lf 14564270233) (lf 17248206870) (lf 14564270233) (lf 14564270233)) (node (lf 1702429936701104218) (lf 90169483231246) (lf 1702429936701104218) (lf 1702429936701104218)))) (node (node (node (lf 13745036271621) (lf 3514795) (lf 8781451902290172985366) (lf 13745036271621)) (node (lf 11342749833) (lf 7379472332187444281368) (lf 11342749833) (lf 11342749833)) (node (lf 110514274869385) (lf 7896044228741662457902) (lf 110514274869385) (lf 110514274869385)) (node (lf 778321) (lf 16375881844) (lf 778321) (lf 778321))) (node (node (lf 10671497359) (lf 3359031) (lf 111061680865316) (lf 10671497359)) (node (lf 12416622771) (lf 7526983236581629083676) (lf 12416622771) (lf 12416622771)) (node (lf 131406606491847) (lf 8043735281518988918842) (lf 131406606491847) (lf 131406606491847)) (node (lf 68727060930637) (lf 9002641686692668473352) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118209782210711) (lf 3441009) (lf 909818391442309158) (lf 118209782210711)) (node (lf 16711622825) (lf 7379454321087469649950) (lf 16711622825) (lf 16711622825)) (node (lf 48934106488855) (lf 693631317086257164) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135043461982863572) (lf 84671790792716) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 86441664369572614550765582) (lf 7379472327789397770256) (lf 8781560004074392862770) (lf 86441664369572614550765582)) (node (lf 9371806279240076607646) (lf 6715398561528040243240) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 138003542139091) (lf 10805788698) (lf 138003542139091) (lf 138003542139091)) (node (lf 9372081034554964132026) (lf 135249460641806) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 13490069641) (lf 3490065) (lf 1107967979624955926) (lf 13490069641)) (node (lf 11142328850567662002214) (lf 7379508360984463310872) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1486237360290619402) (lf 9150548926545760272430) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1810649) (lf 141300398391364) (lf 1810649) (lf 1810649))) (node (node (lf 82209907429036952849055752) (lf 3227975) (lf 7305793448880598712356) (lf 82209907429036952849055752)) (node (lf 65424767508503) (lf 8043537106642709839900) (lf 65424767508503) (lf 65424767508503)) (node (lf 7583965201) (lf 9298086866831360507980) (lf 7583965201) (lf 7583965201)) (node (lf 140203907735783) (lf 90169080578056) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 50029859676187) (lf 3539321) (lf 108864805060676) (lf 50029859676187)) (node (lf 138001260109979) (lf 8043564129339985739806) (lf 138001260109979) (lf 138001260109979)) (node (lf 135804653068499) (lf 1071945231396356108) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775308983) (lf 747674511205515276) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 270361) (lf 9371864802941729341456) (lf 1098986069003436100) (lf 270361)) (node (lf 1548473) (lf 9371765736944066543656) (lf 1548473) (lf 1548473)) (node (lf 8191345281055680184474) (lf 882795695575695396) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345000124) (lf 945833994321805326) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 15944059559947) (lf 3375389) (lf 8781397861293667696666) (lf 15944059559947)) (node (lf 3288670225) (lf 8043618169236979400728) (lf 3288670225) (lf 3288670225)) (node (lf 100344827939109294114897932) (lf 7379535399074901999670) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 892965) (lf 1157555959674814538) (lf 892965) (lf 892965))) (node (node (lf 12147990681) (lf 3457357) (lf 945846088949710884) (lf 12147990681)) (node (lf 105015642841239) (lf 7896026204447548293148) (lf 105015642841239) (lf 105015642841239)) (node (lf 1522266157712302098) (lf 9372063014101892137072) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 1974385) (lf 9127690248) (lf 1974385) (lf 1974385))) (node (node (lf 119857371906203) (lf 3383707) (lf 13556875338) (lf 119857371906203)) (node (lf 8389107757) (lf 7896044219945569435678) (lf 8389107757) (lf 8389107757)) (node (lf 5973401673) (lf 1157536164438687758) (lf 5973401673) (lf 5973401673)) (node (lf 13872528070710259515480) (lf 9076599801972504543244) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 12080971941) (lf 6198817661073102192664) (lf 1071967769371443274) (lf 12080971941)) (node (lf 4899512325) (lf 9150512894450206359592) (lf 4899512325) (lf 4899512325)) (node (lf 16980353243) (lf 141298385125414) (lf 16980353243) (lf 16980353243)) (node (lf 140204310388959) (lf 90170020102166) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 1171593) (lf 3219847) (lf 97866601611286) (lf 1171593)) (node (lf 10920724719606218129416) (lf 6862945483724127797272) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14430052551) (lf 9371927868729675431980) (lf 14430052551) (lf 14430052551)) (node (lf 14967070927) (lf 17248632906) (lf 14967070927) (lf 14967070927))) (node (node (lf 25840603766799) (lf 3391789) (lf 945840591391571994) (lf 25840603766799)) (node (lf 133603213615283) (lf 9371909843336049639448) (lf 133603213615283) (lf 133603213615283)) (node (lf 100948774286038799349235726) (lf 9372062982216054931510) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16711753897) (lf 1157559260625666158) (lf 16711753897) (lf 16711753897))) (node (node (lf 84023517546408279848181778) (lf 3473761) (lf 7231925408891845099558) (lf 84023517546408279848181778)) (node (lf 8120639541) (lf 8043744272225569259548) (lf 8120639541) (lf 8120639541)) (node (lf 14832804051) (lf 1157533965012746248) (lf 14832804051) (lf 14832804051)) (node (lf 68727597867093) (lf 8781559980984648679432) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1302559) (lf 6346391609265000529936) (lf 7305793456577180106802) (lf 1302559)) (node (lf 8523341871) (lf 8043735266125826129950) (lf 8523341871) (lf 8523341871)) (node (lf 52232909905947) (lf 1157536164975558678) (lf 52232909905947) (lf 52232909905947)) (node (lf 1702429936633724986) (lf 91268994875406) (lf 1702429936633724986) (lf 1702429936633724986)))) (node (node (node (lf 40133852209157) (lf 3211529) (lf 7305793441184017317910) (lf 40133852209157)) (node (lf 11068316686594672459788) (lf 6715398552731947221016) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027399365) (lf 7527172397661583638574) (lf 14027399365) (lf 14027399365)) (node (lf 761937) (lf 16510099574) (lf 761937) (lf 761937))) (node (node (lf 13892837519) (lf 3350935) (lf 134151425392676) (lf 13892837519)) (node (lf 134702322573477) (lf 8043492070646436053020) (lf 134702322573477) (lf 134702322573477)) (node (lf 8781587041621250719886) (lf 9298140900131284402234) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13429788193594314162220) (lf 7231763262812585050120) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 10330573028833030774806) (lf 3539313) (lf 9076743931454231822374) (lf 10330573028833030774806)) (node (lf 67624059232283) (lf 8043537107742221467678) (lf 67624059232283) (lf 67624059232283)) (node (lf 47834326425623) (lf 747686058225090572) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135043461982617780) (lf 90169349013516) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 105014032031887) (lf 7379481334988652527632) (lf 1071954575231909938) (lf 105014032031887)) (node (lf 516129) (lf 7600869298665473605672) (lf 516129) (lf 516129)) (node (lf 138003542139035) (lf 1157532866709061658) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727732084845) (lf 7453286324582622838798) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 92919001391241) (lf 3227927) (lf 9224470997635414523926) (lf 92919001391241)) (node (lf 131404458745999) (lf 7379517368183718068248) (lf 131404458745999) (lf 131404458745999)) (node (lf 129207314800843) (lf 9372026949020989390894) (lf 129207314800843) (lf 129207314800843)) (node (lf 1777873) (lf 1157562556342026308) (lf 1777873) (lf 1777873))) (node (node (lf 97316511015049) (lf 3424585) (lf 9076680879959936892964) (lf 97316511015049)) (node (lf 65424633258023) (lf 7600833263271384809500) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027448465) (lf 9372081008709192351820) (lf 14027448465) (lf 14027448465)) (node (lf 140203773485231) (lf 9076536749378697986056) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 50029859659787) (lf 3244411) (lf 130855037943876) (lf 50029859659787)) (node (lf 1126004373065261210) (lf 8043591150937750011934) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804116164759) (lf 1157560353560641548) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310323383) (lf 108861046964236) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1319065) (lf 5829873772398985314328) (lf 909835983628353606) (lf 1319065)) (node (lf 1515697) (lf 7896044225443127574568) (lf 1515697) (lf 1515697)) (node (lf 6241869909) (lf 141298250907684) (lf 6241869909) (lf 6241869909)) (node (lf 69827243729007) (lf 1107963581578444814) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 42334217707533) (lf 3490077) (lf 115459056353306) (lf 42334217707533)) (node (lf 11879702697) (lf 8043681219631762702360) (lf 11879702697) (lf 11879702697)) (node (lf 112713566560397) (lf 7896107283534492270646) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958119) (lf 1126010968322555978) (lf 1958119) (lf 1958119))) (node (node (lf 12080873624) (lf 3227987) (lf 1071946878650515492) (lf 12080873624)) (node (lf 135801968418967) (lf 7527109337371195686940) (lf 135801968418967) (lf 135801968418967)) (node (lf 119861130461395) (lf 17247862817) (lf 119861130461395) (lf 119861130461395)) (node (lf 16175194321) (lf 137448081276936) (lf 16175194321) (lf 16175194321))) (node (node (lf 1286173) (lf 3539327) (lf 137452510462026) (lf 1286173)) (node (lf 12685107357) (lf 9297996769550045495326) (lf 12685107357) (lf 12685107357)) (node (lf 5973385241) (lf 1157555955648282638) (lf 5973385241) (lf 5973385241)) (node (lf 16712130805) (lf 9002920912068589207564) (lf 16712130805) (lf 16712130805))) (node (node (lf 1324087980348211239) (lf 6715326495137909162008) (lf 9003083080138081812562) (lf 1324087980348211239)) (node (lf 11953868503918762827780) (lf 9372026945722454507560) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 14832803997) (lf 1107976778603741222) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099734106334) (lf 7453223278585886048278) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1237135) (lf 3285391) (lf 115458787917846) (lf 1237135)) (node (lf 11342766245) (lf 7822176175558769311768) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 7600869301964008489006) (lf 1646665) (lf 1646665)) (node (lf 17114587351) (lf 884769) (lf 17114587351) (lf 17114587351))) (node (node (lf 43432789794827) (lf 3359023) (lf 7231871364596804927524) (lf 43432789794827)) (node (lf 133053390700723) (lf 9372080980121890029592) (lf 133053390700723) (lf 133053390700723)) (node (lf 131405666967751) (lf 7896107285733515526202) (lf 131405666967751) (lf 131405666967751)) (node (lf 136354878521512) (lf 1157562559563251828) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 10671562903) (lf 3178861) (lf 9224254833649393369126) (lf 10671562903)) (node (lf 12416639157) (lf 9371927859933582409756) (lf 12416639157) (lf 12416639157)) (node (lf 14564368581) (lf 1157559253780561928) (lf 14564368581) (lf 14564368581)) (node (lf 68727329169461) (lf 1098953083654602760) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 34636696870927) (lf 7600770206279531741200) (lf 9076680887656518287410) (lf 34636696870927)) (node (lf 12819325087) (lf 9150566932148176764958) (lf 12819325087) (lf 12819325087)) (node (lf 50033349713947) (lf 1098966829831716886) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067163835) (lf 97866064740366) (lf 139105067163835) (lf 139105067163835)))) (node (node (node (lf 40134926016521) (lf 3244301) (lf 9076680872263355498518) (lf 40134926016521)) (node (lf 846773498580074636) (lf 7600842268271616311320) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13490495625) (lf 8043681231726390607918) (lf 13490495625) (lf 13490495625)) (node (lf 729121) (lf 1157532868319674418) (lf 729121) (lf 729121))) (node (node (lf 26939175854093) (lf 3473729) (lf 7305712384087305895972) (lf 26939175854093)) (node (lf 12685058213) (lf 9371657643955939688476) (lf 12685058213) (lf 12685058213)) (node (lf 1712209) (lf 8855355999663247949896) (lf 1712209) (lf 1712209)) (node (lf 62129856700463) (lf 82472499068936) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12416393367) (lf 3309943) (lf 108863597101106) (lf 12416393367)) (node (lf 94905178124558541550665754) (lf 7379472335485979164702) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511432038939215151174) (lf 17248124940) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528440148023) (lf 7748371178268217606156) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7010483411371519295630) (lf 8855220860888101011472) (lf 9224471013028577312818) (lf 7010483411371519295630)) (node (lf 1056829) (lf 9150395800859894513704) (lf 1056829) (lf 1056829)) (node (lf 138003676356811) (lf 1157559254988521498) (lf 138003676356811) (lf 138003676356811)) (node (lf 68727329366077) (lf 7305793436785970806798) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 900812294652559497) (lf 3408153) (lf 7453223280784909303834) (lf 900812294652559497)) (node (lf 1071961176731410574) (lf 7896026202248525037592) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 128657491853515) (lf 9371765743541136310324) (lf 128657491853515) (lf 128657491853515)) (node (lf 1712289) (lf 141300532609094) (lf 1712289) (lf 1712289))) (node (node (lf 7674638256168252850312) (lf 3162443) (lf 9002902910864219226148) (lf 7674638256168252850312)) (node (lf 65424633159703) (lf 7527055294175667142684) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948553) (lf 9298239990318203011150) (lf 16174948553) (lf 16174948553)) (node (lf 131407143362735) (lf 7231871349203642138632) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 85232590831888008332066826) (lf 3375485) (lf 111063962566726) (lf 85232590831888008332066826)) (node (lf 4094124085) (lf 7896026205547059920926) (lf 4094124085) (lf 4094124085)) (node (lf 9076798002144061571270) (lf 1157515273717448718) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372063017957968363702) (lf 130851279847436) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 29139809902597) (lf 6862891440528599253016) (lf 945864780647383110) (lf 29139809902597)) (node (lf 2105521) (lf 7822320299542938452008) (lf 2105521) (lf 2105521)) (node (lf 6241820749) (lf 1157562554194542628) (lf 6241820749) (lf 6241820749)) (node (lf 115457138711704186097745982) (lf 84672461881366) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 81000834017446539126980612) (lf 3490079) (lf 135250265948186) (lf 81000834017446539126980612)) (node (lf 16174686381) (lf 9371846792941266337816) (lf 16174686381) (lf 16174686381)) (node (lf 990906280989769924) (lf 9371864823832450269238) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16577847527) (lf 1157555960211685458) (lf 16577847527) (lf 16577847527))) (node (node (lf 14228553884) (lf 3391829) (lf 9076897052742051069988) (lf 14228553884)) (node (lf 7010591510958326464662) (lf 8043618171436002656284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 725157614459142152) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 7305793433487435923464) (lf 16846332147) (lf 16846332147))) (node (node (lf 10478020867438799962124) (lf 7526956208386795044880) (lf 135254024044626) (lf 10478020867438799962124)) (node (lf 16980091061) (lf 7822320294045380313118) (lf 16980091061) (lf 16980091061)) (node (lf 14564384981) (lf 1157560353694859278) (lf 14564384981) (lf 14564384981)) (node (lf 16712130745) (lf 82472901722126) (lf 16712130745) (lf 16712130745))) (node (node (lf 100617059377319) (lf 7600770210677578252312) (lf 1126030756914511980) (lf 100617059377319)) (node (lf 14228717765) (lf 7600842279266732589100) (lf 14228717765) (lf 14228717765)) (node (lf 1826911) (lf 11945787425) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 9002749780780306956310) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 141838208024580) (lf 2105599) (lf 7305658333195195957270) (lf 141838208024580)) (node (lf 15503581351) (lf 9150296712871999160344) (lf 15503581351) (lf 15503581351)) (node (lf 1468220762757857351) (lf 7527172396562072010796) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6376054863) (lf 13154656324) (lf 6376054863) (lf 6376054863))) (node (node (lf 112711552966797) (lf 3309863) (lf 7453367395972985421850) (lf 112711552966797)) (node (lf 32439284441139) (lf 8043708241229526974488) (lf 32439284441139) (lf 32439284441139)) (node (lf 61028331806735) (lf 9371900852629469298742) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175128777) (lf 1157562557281550418) (lf 16175128777) (lf 16175128777))) (node (node (lf 47830836387863) (lf 3539287) (lf 108862791794726) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 7896107269240841109532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308438262509879364) (lf 738678858701897736) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880243) (lf 9224254817156718952456) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537361549) (lf 6420169578360718196752) (lf 16778215532) (lf 10537361549)) (node (lf 4228341815) (lf 7600977379558972555294) (lf 4228341815) (lf 4228341815)) (node (lf 16711885013) (lf 1157516373765963798) (lf 16711885013) (lf 16711885013)) (node (lf 69827377979451) (lf 84671925010446) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 1630375) (lf 3416479) (lf 137449020801046) (lf 1630375)) (node (lf 11879653541) (lf 9297915701458217795608) (lf 11879653541) (lf 11879653541)) (node (lf 114912455614661) (lf 9371765740242601426990) (lf 114912455614661) (lf 114912455614661)) (node (lf 9371950412022486253726) (lf 15973228654) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 9961593105863934074890) (lf 3326259) (lf 97867541135396) (lf 9961593105863934074890)) (node (lf 11363716799950966136882) (lf 6715326497336932417564) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 131406606491851) (lf 9298077849736501100602) (lf 131406606491851) (lf 131406606491851)) (node (lf 137454927306954) (lf 6567671468958578475016) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 118209782161559) (lf 3342703) (lf 9002902911963730853926) (lf 118209782161559)) (node (lf 12416622745) (lf 6641584558137745408030) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 1157503178955145228) (lf 1761367) (lf 1761367)) (node (lf 139104933028021) (lf 82472767504396) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 52231030431767) (lf 7895963147455695224848) (lf 8781541989675883348018) (lf 52231030431767)) (node (lf 12819226783) (lf 7379472340983537303592) (lf 12819226783) (lf 12819226783)) (node (lf 104576584825608357357961242) (lf 738678859909857306) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9372081034555501134042) (lf 9530343438) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 9740205152083657228297) (lf 3408145) (lf 945838392368316438) (lf 9740205152083657228297)) (node (lf 26941189316623) (lf 9297942723055982067736) (lf 26941189316623) (lf 26941189316623)) (node (lf 12175256455500821782538) (lf 9298086850338686091310) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1827025) (lf 1107983375673507890) (lf 1827025) (lf 1827025))) (node (node (lf 44533509398537) (lf 3195205) (lf 9002812838871671652388) (lf 44533509398537)) (node (lf 1499191) (lf 7379454319987958022172) (lf 1499191) (lf 1499191)) (node (lf 5436448785) (lf 9372062992111659581512) (lf 5436448785) (lf 5436448785)) (node (lf 140203907735787) (lf 84671522357256) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 17044376608787) (lf 3449251) (lf 134152364916786) (lf 17044376608787)) (node (lf 105015911276699) (lf 6862972508620426952734) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441748119) (lf 945844441829752844) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775538359) (lf 91268860657676) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1318945) (lf 7600959357463881646096) (lf 9076689904751377694788) (lf 1318945)) (node (lf 1564849) (lf 7896026211044618059816) (lf 1564849) (lf 1564849)) (node (lf 138003407855771) (lf 17248321572) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067245757) (lf 891790798793261070) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 5033287691) (lf 3195163) (lf 7231871359099246788634) (lf 5033287691)) (node (lf 7583703087) (lf 7379535382582227583000) (lf 7583703087) (lf 7583703087)) (node (lf 59928551710733) (lf 9371864822732938641460) (lf 59928551710733) (lf 59928551710733)) (node (lf 16242262246) (lf 1157562556476244038) (lf 16242262246) (lf 16242262246))) (node (node (lf 3422773267) (lf 3342667) (lf 9002920925262728740900) (lf 3422773267)) (node (lf 135802102669479) (lf 8043591149838238384156) (lf 135802102669479) (lf 135802102669479)) (node (lf 1522266157846528083) (lf 9372026971011221946454) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9372026984762365821102) (lf 108860778528776) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 120409073885339) (lf 3506557) (lf 135253218738246) (lf 120409073885339)) (node (lf 4094074909) (lf 7527109338470707314718) (lf 4094074909) (lf 4094074909)) (node (lf 9076798001593970114710) (lf 801729253887852558) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 7453286323483111211020) (lf 2039929) (lf 2039929))) (node (node (lf 98967590600869) (lf 8043483061248158040088) (lf 9224471024023693590598) (lf 98967590600869)) (node (lf 42336097181701) (lf 9371864816135868874792) (lf 42336097181701) (lf 42336097181701)) (node (lf 8389369885) (lf 891803996489564198) (lf 8389369885) (lf 8389369885)) (node (lf 140204578824415) (lf 693636813235109910) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 2483134469) (lf 3162371) (lf 9002758787979561713686) (lf 2483134469)) (node (lf 26940786663461) (lf 6420223625954293252120) (lf 26940786663461) (lf 26940786663461)) (node (lf 118211393167559) (lf 7600977387255553949740) (lf 118211393167559) (lf 118211393167559)) (node (lf 6375989279) (lf 17248600134) (lf 6375989279) (lf 6375989279))) (node (node (lf 112161730035853) (lf 3457321) (lf 909811794372542490) (lf 112161730035853)) (node (lf 1378133375436873746) (lf 7896161310237346398232) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 61028197523471) (lf 9371909859828724056118) (lf 61028197523471) (lf 61028197523471)) (node (lf 16712081609) (lf 141303753916524) (lf 16712081609) (lf 16712081609))) (node (node (lf 47832447049751) (lf 3375457) (lf 134151559610406) (lf 47832447049751)) (node (lf 8120639543) (lf 7600977378459460927516) (lf 8120639543) (lf 8120639543)) (node (lf 14564368595) (lf 10805641224) (lf 14564368595) (lf 14564368595)) (node (lf 9224480056519836713138) (lf 9224263824355973709832) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12684861581) (lf 7895909104260166680592) (lf 135256305746036) (lf 12684861581)) (node (lf 4228309023) (lf 8043708244528061857822) (lf 4228309023) (lf 4228309023)) (node (lf 16711884953) (lf 1157522970835828758) (lf 16711884953) (lf 16711884953)) (node (lf 1702429936701104186) (lf 7231862345302922264590) (lf 1702429936701104186) (lf 1702429936701104186)))) (node (node (node (lf 22541129293829) (lf 3547567) (lf 9002812831175090257942) (lf 22541129293829)) (node (lf 6789194545579406164104) (lf 7527046284777389129752) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027399367) (lf 8043618181331607306286) (lf 14027399367) (lf 14027399367)) (node (lf 1056863) (lf 16375619700) (lf 1056863) (lf 1056863))) (node (node (lf 11745239183) (lf 3506487) (lf 115459727441956) (lf 11745239183)) (node (lf 103915996995749) (lf 7600770212876601507868) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609439662223) (lf 8043744288718243676218) (lf 122609439662223) (lf 122609439662223)) (node (lf 68727060930605) (lf 9224002615577585745928) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14429905047) (lf 3457393) (lf 8781559997477323096102) (lf 14429905047)) (node (lf 16711622809) (lf 7527028273677414498334) (lf 16711622809) (lf 16711622809)) (node (lf 52232641470535) (lf 1157509776025010188) (lf 52232641470535) (lf 52232641470535)) (node (lf 1135043461982863540) (lf 6567734521552385032204) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 87421577519247) (lf 7600833256674315042832) (lf 9002920932959310135346) (lf 87421577519247)) (node (lf 516157) (lf 7379481348182792060968) (lf 516157) (lf 516157)) (node (lf 121510733439131) (lf 17248239642) (lf 121510733439131) (lf 121510733439131)) (node (lf 9298289549712696230074) (lf 137448483930126) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 11342651529) (lf 3522833) (lf 1125982378402873366) (lf 11342651529)) (node (lf 11142328850567662002190) (lf 7600869289869380583448) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 120410416455883) (lf 9298122879135705120814) (lf 120410416455883) (lf 120410416455883)) (node (lf 1810641) (lf 1157559257807093828) (lf 1810641) (lf 1810641))) (node (node (lf 79724190736521) (lf 3260743) (lf 7748515306650433257508) (lf 79724190736521)) (node (lf 34638307680295) (lf 9150341751067296202780) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027448525) (lf 9371900864724097204300) (lf 14027448525) (lf 14027448525)) (node (lf 140203907735759) (lf 6567779555349635563528) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 50031738724379) (lf 3187075) (lf 111063828348996) (lf 50031738724379)) (node (lf 855787295844221082) (lf 8855220868584682405918) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122609976631447) (lf 1157555955514064908) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204310421719) (lf 9076545758776975998988) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 270353) (lf 7896134284241535614992) (lf 1107993268392394820) (lf 270353)) (node (lf 1548465) (lf 7379535391378320605224) (lf 1548465) (lf 1548465)) (node (lf 9224371956933029675162) (lf 1157532867380150308) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606779068) (lf 9002956941965119864846) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 15944059559941) (lf 3391773) (lf 97866870046746) (lf 15944059559941)) (node (lf 7583703081) (lf 7600959361861928157208) (lf 7583703081) (lf 7583703081)) (node (lf 114912724082885) (lf 8043618185729653817398) (lf 114912724082885) (lf 114912724082885)) (node (lf 958533) (lf 1157559258209747018) (lf 958533) (lf 958533))) (node (node (lf 14295474329) (lf 3490125) (lf 9002956954059747770404) (lf 14295474329)) (node (lf 135802505322675) (lf 8043600157037493141532) (lf 135802505322675) (lf 135802505322675)) (node (lf 1522266157846519826) (lf 9372081028500401651824) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 13577380161132323242032) (lf 130851011411976) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 981886983952629915) (lf 3441023) (lf 130855440597066) (lf 981886983952629915)) (node (lf 8389107741) (lf 8043618172535514284062) (lf 8389107741) (lf 8389107741)) (node (lf 8120901719) (lf 945844441963970574) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445950812216) (lf 9076680866765797359628) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12081004709) (lf 6346391613663047041048) (lf 1098989367538319434) (lf 12081004709)) (node (lf 5704884293) (lf 7896161319033439420456) (lf 5704884293) (lf 5704884293)) (node (lf 14832853149) (lf 1071947981584711718) (lf 14832853149) (lf 14832853149)) (node (lf 140204310388927) (lf 6567779563046216957974) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1237129) (lf 3227907) (lf 107762206408726) (lf 1237129)) (node (lf 97318121824421) (lf 7379454317788934766616) (lf 97318121824421) (lf 97318121824421)) (node (lf 14430101703) (lf 9372026947921477763116) (lf 14430101703) (lf 14430101703)) (node (lf 17114587355) (lf 14093533217) (lf 17114587355) (lf 17114587355))) (node (node (lf 43432789811215) (lf 3440941) (lf 1098962979259252762) (lf 43432789811215)) (node (lf 102266796671155) (lf 9298140881439586730008) (lf 102266796671155) (lf 102266796671155)) (node (lf 114912858300615) (lf 9372080996614564446262) (lf 114912858300615) (lf 114912858300615)) (node (lf 136355549855944) (lf 1157560360137310318) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 10256777044238889312274) (lf 3490145) (lf 7305712385186817523750) (lf 10256777044238889312274)) (node (lf 3825541145) (lf 8855419025868775440412) (lf 3825541145) (lf 3825541145)) (node (lf 134704470319301) (lf 945844441561317384) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867061) (lf 9002920909869565952008) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 17044242358287) (lf 6862900443329807499280) (lf 882803390747803698) (lf 17044242358287)) (node (lf 8523341855) (lf 8043744273325080887326) (lf 8523341855) (lf 8523341855)) (node (lf 52232909840411) (lf 88520753250326) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204713140467) (lf 7231871352502177021966) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 40134925950981) (lf 3293449) (lf 882787997585014806) (lf 40134925950981)) (node (lf 90673421238059478307602444) (lf 6862972505321892069400) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912455598217) (lf 7600959373956556062766) (lf 114912455598217) (lf 114912455598217)) (node (lf 1056861) (lf 17248993398) (lf 1056861) (lf 1056861))) (node (node (lf 927837191354318991) (lf 3375425) (lf 135250937036836) (lf 927837191354318991)) (node (lf 16443154611) (lf 8855148809891132719132) (lf 16443154611) (lf 16443154611)) (node (lf 8781650092566125297806) (lf 9371927876426256826426) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 7305550239107557474312) (lf 1957999) (lf 1957999))) (node (node (lf 84628054252200188107210760) (lf 3211639) (lf 9224317884044176670758) (lf 84628054252200188107210760)) (node (lf 67624193450011) (lf 9150341752166807830558) (lf 67624193450011) (lf 67624193450011)) (node (lf 65426781003799) (lf 1157516373094875148) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023543) (lf 6567779557548658819084) (lf 2023543) (lf 2023543))) (node (node (lf 122606218076303) (lf 7527055287578597376016) (lf 1098976173398786098) (lf 122606218076303)) (node (lf 499769) (lf 7822230227550390878248) (lf 499769) (lf 499769)) (node (lf 122610245066955) (lf 891801247240732698) (lf 122610245066955) (lf 122610245066955)) (node (lf 68727732019293) (lf 801718806245687310) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 110511187435657) (lf 3277079) (lf 90170288537626) (lf 110511187435657)) (node (lf 855780697969049742) (lf 7527091320773662916632) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1053962173398221003) (lf 9372062977818008420398) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 2105561) (lf 909835987185123398) (lf 2105561) (lf 2105561))) (node (node (lf 114908697043081) (lf 3457353) (lf 9224254832549881741348) (lf 114908697043081)) (node (lf 65424633258007) (lf 8043555121041219354652) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027432137) (lf 9150548944137946316878) (lf 14027432137) (lf 14027432137)) (node (lf 131407411798191) (lf 9224110701968642834440) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 50031738740763) (lf 3277179) (lf 134153572876356) (lf 50031738740763)) (node (lf 1126003273486450842) (lf 6863008537417445982238) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 135804653068487) (lf 1157562552583929868) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310192311) (lf 111060070252556) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1319057) (lf 6198808653873847435288) (lf 9002920943954426413126) (lf 1319057)) (node (lf 1515681) (lf 8043618178033072422952) (lf 1515681) (lf 1515681)) (node (lf 6241869901) (lf 1157559255659610148) (lf 6241869901) (lf 6241869901)) (node (lf 69826975227999) (lf 9076897040647423164430) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 42334217805837) (lf 3359007) (lf 10335649818) (lf 42334217805837)) (node (lf 16174686383) (lf 8855337958876459368472) (lf 16174686383) (lf 16174686383)) (node (lf 121509793849485) (lf 8043681236124437119030) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023655) (lf 115459526328402) (lf 2023655) (lf 2023655))) (node (node (lf 14228357272) (lf 3277139) (lf 1107975676206350372) (lf 14228357272)) (node (lf 135802505322663) (lf 7600896313666168111132) (lf 135802505322663) (lf 135802505322663)) (node (lf 133055269994707) (lf 137449759055994) (lf 133055269994707) (lf 133055269994707)) (node (lf 16175194289) (lf 7231925392399170682888) (lf 16175194289) (lf 16175194289))) (node (node (lf 33537051025421) (lf 5756068777307456864272) (lf 14093746258) (lf 33537051025421)) (node (lf 16980091067) (lf 9371783745845017919518) (lf 16980091067) (lf 16980091067)) (node (lf 8120901705) (lf 1098966829294845966) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554777) (lf 945832894810177548) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 161631296618535) (lf 6862900447727854010392) (lf 9076870056433054236754) (lf 161631296618535)) (node (lf 117111747322053) (lf 9372062974519473537064) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353229) (lf 1157560355305472038) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099733975230) (lf 7748371183765775745046) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1368207) (lf 3293443) (lf 10067214358) (lf 1368207)) (node (lf 11879653543) (lf 7895963151853741735960) (lf 11879653543) (lf 11879653543)) (node (lf 48933166964805) (lf 6863008546213539004462) (lf 48933166964805) (lf 48933166964805)) (node (lf 14967038111) (lf 1319020) (lf 14967038111) (lf 14967038111))) (node (node (lf 43433863536651) (lf 3195187) (lf 7305658340891777351716) (lf 43433863536651)) (node (lf 1482805) (lf 6198817663272125448220) (lf 1482805) (lf 1482805)) (node (lf 114912858267791) (lf 8043681238323460374586) (lf 114912858267791) (lf 114912858267791)) (node (lf 136355549610152) (lf 1126035157578367094) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 100615985504407) (lf 3211631) (lf 7453376409769309945894) (lf 100615985504407)) (node (lf 12416639145) (lf 9372026939125384740892) (lf 12416639145) (lf 12416639145)) (node (lf 16443449557) (lf 1107974028146950152) (lf 16443449557) (lf 16443449557)) (node (lf 7852433461) (lf 1125974681821478920) (lf 7852433461) (lf 7852433461))) (node (node (lf 52228882915343) (lf 7895918111459421437968) (lf 9224254840246463135794) (lf 52228882915343)) (node (lf 17114325179) (lf 9298140884738121613342) (lf 17114325179) (lf 17114325179)) (node (lf 67626072694811) (lf 1157559254720086038) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067032763) (lf 107761669537806) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 40134926082057) (lf 3211535) (lf 9224254824853300346902) (lf 40134926082057)) (node (lf 103365905588388) (lf 7822203197156533583896) (lf 103365905588388) (lf 103365905588388)) (node (lf 7969930299079227113608) (lf 9150485876150976970798) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 663585) (lf 909824992068845618) (lf 663585) (lf 663585))) (node (node (lf 44531361898509) (lf 3506497) (lf 7453286336677250744356) (lf 44531361898509)) (node (lf 134702859460773) (lf 6420223628153316507676) (lf 134702859460773) (lf 134702859460773)) (node (lf 5436465229) (lf 9298077857433082495048) (lf 5436465229) (lf 5436465229)) (node (lf 69826438094895) (lf 6567716504954852261896) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14563877015) (lf 3342711) (lf 111062620389426) (lf 14563877015)) (node (lf 11585104751533025091610) (lf 7527046288075924013086) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 103367511432038939215151126) (lf 801729253753634828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975031351) (lf 738667311950757900) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8191075032088930599054) (lf 7896026197850478526480) (lf 7453376426261984362564) (lf 8191075032088930599054)) (node (lf 466993) (lf 9371756729744811786280) (lf 466993) (lf 466993)) (node (lf 122610245001371) (lf 1157560354500165658) (lf 122610245001371) (lf 122610245001371)) (node (lf 68727329235005) (lf 7453367389375915655182) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1006739467) (lf 3424537) (lf 7748371185964799000602) (lf 1006739467)) (node (lf 8781505959783715618958) (lf 8043600154838469885976) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128657491869899) (lf 8043618184630142189620) (lf 128657491869899) (lf 128657491869899)) (node (lf 9445732885817342951584) (lf 1157555959406379078) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 7674638256168252833928) (lf 3195211) (lf 9076689887159191650340) (lf 7674638256168252833928)) (node (lf 93696104730989123407855638) (lf 7600842270470639566876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14027399313) (lf 9372026966613175435342) (lf 14027399313) (lf 14027399313)) (node (lf 140203773255855) (lf 9076545756577952743432) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 85232590957989897477251082) (lf 3391869) (lf 115462009143366) (lf 85232590957989897477251082)) (node (lf 4094124077) (lf 8043600158137004769310) (lf 4094124077) (lf 4094124077)) (node (lf 8191327264458147414166) (lf 1157516373229092878) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9372063017957968232630) (lf 134149814779916) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 3557105701) (lf 7379400274593406222360) (lf 8781596043866528170054) (lf 3557105701)) (node (lf 2105505) (lf 7896107275837910876200) (lf 2105505) (lf 2105505)) (node (lf 8389369941) (lf 11140382753) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711701987074490430) (lf 6567734527049943171094) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 81000834017453136196747268) (lf 3162407) (lf 137449289236506) (lf 81000834017453136196747268)) (node (lf 11879653521) (lf 7600977376260437671960) (lf 11879653521) (lf 11879653521)) (node (lf 8117504253868195217548) (lf 7896134305132256542774) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911047) (lf 1098993768604794962) (lf 16040911047) (lf 16040911047))) (node (node (lf 116560313417880) (lf 3424597) (lf 9224471005331995918372) (lf 116560313417880)) (node (lf 9076653869361651925158) (lf 8855274910680699322396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51132995625029) (lf 1157503178686709768) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662547) (lf 7453367386077380771848) (lf 16443662547) (lf 16443662547))) (node (node (lf 10478164982626875817996) (lf 7600743184681767469072) (lf 137453047332946) (lf 10478164982626875817996)) (node (lf 12684992669) (lf 7896107270340352737310) (lf 12684992669) (lf 12684992669)) (node (lf 14564384969) (lf 1125988427059118094) (lf 14564384969) (lf 14564384969)) (node (lf 16712114393) (lf 6567716508253387145230) (lf 16712114393) (lf 16712114393))) (node (node (lf 11745435815) (lf 7822131139562495524888) (lf 1108019656671527020) (lf 11745435815)) (node (lf 14228750533) (lf 7895990184446622285868) (lf 14228750533) (lf 14228750533)) (node (lf 6376087639) (lf 11946696754) (lf 6376087639) (lf 6376087639)) (node (lf 1056895) (lf 9076536757075279380502) (lf 1056895) (lf 1056895)))))))
set_option maxRecDepth 524288 in
private def p37561 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x73c060802f005a065c93e8e0105b20b2c0ba92a10c6e0614418886f10e62404413882b117223b47b5802f032e000495388050c7618bc017802d032e49f416e80c301720034004800325524aac408891d0d6a4a2429e9283022514f6245859d0a794aae43f81f6a553110c2354491805e065c0008491254f02ac947c8411032220c0fb5289a512022a248c02f032e000c000849106c24a3a942c7e10d421b82248c02f032e05ec0018001251e00240e780c1005e00b493e8637106225ac48088b105960b6495082dd050a000c19d92a70922123c0fb8881110a205440e88f312a2215c3c681130ffe0f0445c882710de061431985e125094a9e93e82d905ba4a943c6923312a14a963ff860d0fbd4a3e9478160a5471ffc3ef463790da22dc31b52a19002179c1e0818511724a664b0886ea52b201437883c1125e24c445e527f8cd2463a700c36b046a225444c8827105622e44398637a4fe3daa0bdc197005a00bc06080030c6e05ec125824901323804949c2d325194a268b6847522a538060ba8031005a00bc0e780031c020dbc946800d0172450c944803100020b7494c840901164a4c230844911ba204448e86b50cd21bb494a529f8e0a4a7628c84f8a5330004465881511be1124230808aa523000c000816110d62074471844ca513022c89d8475227d38067008003251a18a600482dd1ed622dc45c8831104e22c4480896b10de061431486330bb617842f387df00060004944840925220cec0b0886710d2205440c885311ea4a14089529180064a4429e811310a620544a8878ca523000c276878d11ea255649c8954a513000c00088cb102a219c4a881610f1a0cea0bdc1970c6e05d4016802f0006000493e82d31c024a241b0836f02f64a440b09143005e00b493e82d305b20b740fb80b9005a030c0e7800d0006000443f88811106221440888151032207448e89511082215c055929902254a6e29a852d0b461904484896d121d4a6670086070116118435a86ed252619a494a52978856106a94ad13b229244f48a3877519194a4e8a486832279181e303848f0a6a122c2968641121e20c4484896b0b461f7c3c75291805e4a3e9198866a51300bc016819724fa0b64169863702ea03040e780091ed622dc45c88bd1062209c41588b110de24bc0c285db0bca179c0fb80c1018602e40068003000221fc44088831022205440c891d10ce237c4a8884102c202ac19d928f2512112c8d5528f8d6a1e3435c86f08c6f00b401780c1039e0024005800306d608d444a8899104e20ac45c8873030a18dc7b5928d82224a2e42b881d110a07e27b5c2cb05b20f0269fc7070ccd1de64b689008eef0a5c14e87070e160acc88040ff9eda34fc7b58f371eca1bec29182c30e6203fc3bb877902854a260458475232d4a1e16181eea50b13b429e528390ae207444281f6a50322a44558827105222e443883c124ff18dc0c2527d800607d4088927b910a49e6491885699bb2034404880719c61aec66e524f8e0a493a468c90d11a149de44484ef104a23ea410c007103f208440f5275a4421022939c825111149c6444840d24df2094469526d92a620fa926d24d03f549ae406880b0d2e1a6420e820d081207dc934c8d1121a221a933c6750d2d499646f844ca4c713bc930ce3d0819497e33a8666a43714cc20692051c7b232c6ddc95311e5238649c88e099132024403921b19121eb43d3870b1b75372616a828e99133724644921b0cce1bf43858e3ca41b1c2c333520b88ea0ffa6e4c8090cc637244059219241937266448dc91c7b39143348e429b9320243318c8910161cb43978523058638f43398dc89913486c40488071912198c90587a899031afc35d8c80a4b70a3492a84eca4b3243447c521f80ea352a905c2851b770f4c1e5834e9927248c47b4c89a43e496437e87031912482a646c42b0d2d322692d8c931d1a07c414283cb07b20bfc74d880d1016202432b86490cd6393c34b842b0aba39842998c890d523232649cdbb24b607c414283cb07b20bfc2c8880d1016324c40e88850d32497610681f89927202c40488a311ee0a2c64984eca4b70b5474d86691d1d4966142921b1012201c1e983cb069e1ea26ddc0eb1b75495e277828f24ab23e448688a4a4a7092c0fd521f8e12487a928c953113d493e405880707b20f2c3ad875d0aaa0bf2649c7190e3a324a926c881102a227c147524b85a60a2444f8953110207e2924c80d1016196c32b8679248f10fc34f524585a6368a921c29f051920ee4a7883aa483146407e523f9016202428d872ca47b248c451523b889648e600388e1246f24e440b5235809a0372919d20903ed315e39f8c5699c31cf467052319016202415a872ea43f487c711522f921a2392916c463089548ae034844ca437202440386650d4a486c3d58e230ca219242e68665243f487c914c6691c61489e2449225889a488e2069221a42a237a90fc80b10121cb428b866b1c1148761fb847ca437486c906d20d1c61486e33283d307960d3c405880924330adc39752178cc2203440583dd07b219ac3368dcf0d2e1a6421e822ea42b254c4654c1d9016202460e8c450e2e311a909c75b05ea157a908c665241f154c27d520d8cd2388a905ce810cd239e2904c9531101481e244840ca40b03a42774dbb81ce36ea901c6850eb9) (ReplayFast.packedGroup 6 0x4a160e881d513d946be7018dff07c144de334910ca26737846f183e0a23b19ec3335101a35619a48d750ff8cd245c2873d0ff21ce0f141eb82b9037a03d41958b2aa1ff0d3c8bf83c505c20794596849313d943ce1cc834ea1cf0b840f28a1509262f3a7b4c2b9043207b2170c0f505c203f273acb49092627c23c6d0ff0cd243e2103c20702ea065c080802d001600ac001878d0e0e1c2c3868881220243cc29b811309de36ee6dd885291030acc07a80fd03da215e19582e08f1b081c07f8175032e00b4049800300023da442b888101321e32440c145020200b401780b90016000c00090e7058e0444429881510ce237c0b08331053639d418e83792136370c6e382eb037a22041f050e7828a00bc05c800300020a7414c833122fe0584435881d11c639d41b8800b110242e46e18dc706920ab41f04f6b86624a4273ac09108c2112a729d0e7164b19a4872488184e609e45924857840e065c016800300022204163811110a62054433816106621246159829a840f03fc0ba8101001600ac248859d040e1c2c38690f3226e0acc0f680f501fa0864170c5890411081e248859d040e02642c880ff02ea065c1704629856603d2170c101001a002c015862910ae0b82314c0b90116118401680030002220416381110c52214a248c207048a03fc0ba810101720034005802b1ed21c2c045849121d611d486b44918e16394c331849105263daa729d13308ea4472248ce7508ea447472984909ceb44cc73a849184160acc10c80f5092203f27b4c17501720034005808b1ed242a423a90aca4ef1a041054f6982ea02e404580ff02020034005802b11020b84159847503da080418f80f501fa37a4248449383aa16340a1420983aa050a103c0ff02ea065c080802f0172022c2308591028a024c006800b00560b8423a84930cc63da42ce92770412081c101829d164a45fe0e8839d03793da63319109215a082444044938b22002c7b4866522fe167493b8027250a1234245849322d14a1600080ab089220fe41f895311bd49de94e910aa2ff199488490ad05660a647b5c20103d93da67b4859d0cce1c2c386917e85c3381c882915b21521c2c159829901fa03d417084909ed348348ba45318d0a1a0c014417ba4ee07da07fc53102f600bc016819700123dac412800d001600ac08081751ed203fa941c8e111e93da60048f6892b324344ac4f698cd23da293ec2cb11993dae00192928a6305ec017802d032e20940ba81010012002c01585309c0338f4277491d8cfe199a3c6c44d2522237c1988815053a214c16381108c6f1c1c6a98f43056603f407a81ed0b120cac0a145a386de4a82298cd3b1ec23cd438382b3053203f407a82e5092316240a1433b81560b6644182cb927221020bdc02f005a065c41281750062030406181cf0172024c0bd82d90496092404c84910b460cec004800300024a44226836111be238c40a881d10a6255c0898111059618dc95088310f1a25ac3ff86090fbd0cee142802d039e000419d844c8a5714c4295864086770024001800111be238c40a881d10a621ac19d45a38b2216742d085a291030acc14c4857a53a42ba3c7c67d0ccd168e017802d104a07c401880b90002022c23085a30d6b1024317c8cb0c53205446f84488b4700342d1915b22b245348a8870b0c0f154427d45a3820200ac2d1878f0925168e8bf929f2325124e38586670d424a748bc4491848a0a140ba8145001a002c94485a309221e0c044808b04621184314840909262204317845308ea113c303915522b242a4375870704760acc3f78355053518a600480030002232446588cf1022205440e891d10ce215c0b0811106c20b2c31492a1100a1ad2249c089011618bc4408475092522068b990ad0e0e08ec159829b05320bbc1aa4491850a05d40068e0108121244045862f0c0e22042298475089e456c8aa91590fc21baa700c0090006000446588cf102a20744338857067705840888361067618dc4a8c96d1161209600182dd2519168e2c881f102ea0404006802b0b46167c412840100512096045862f104a453c249d15509262406351845e904b11d48b9916b0e0e4a722d1c5db0b2205d400680090006124420488d3104a216c08981110bfe14d494d85a3077a24244b686368923022c3178607110211d42488900910345bc8b991750e0e14f635086668927453c248c4a322a90b66017819700024a9c2488591005e00b40cb927d05ba0b1c0bd81750172003400182d925121234245859d0b4207dc442881d10ae044c29391610c0e14f48ad91550926456229ed177253e461216cc02f05b2247440892aa89271c1c44042d9890a14f41b783bd0922053c0058009039e0304017802d032e49f470082dd03e20404049800d0056000c16c848d0886168435a86ed03ee221440e88570226149c24948e98cea22063f087648927124c3c7c0290c0f19fc341918a8927124c94b80288927456c8aa928522b10b662ed800b0012073c060802f005a49f470082d905ba05d40fb84850b2200b406080c3039e02e40068009000622044428815103a254442b81130a4e181c249808b08c21ad435c878f0c5e24048b988e90d06106a480c47508be1a948ad48e98856453a317d14d08ea4572249c601092623c441888e912524aa437886b48a7b12442ed800b0012)) (q (ReplayFast.packedGroup 6 0x1a5439a52e383de3ce2477c5e30d66226e11b846d1136246447752b5839e0304016819701fe00ac0058009001a030c0178031028a2ce40de89f3256a27540e989f913da04041f08279050209d44f78a051cea0d94402809913fa4b8496581930ba617d42fc85fb13fe27ec504871d0d6608dc3e2889912622592965c1d303224b2a970c80506ca00240058003000217f430a86210c36280c5058a01072a1aec96f811110a62054433815b0f1608d43ee92d511254b7e185873f25bb0f0495192db916e4b564b6896aa597134432f92bb8b0a03ea95ac00b000600043fe88071012202c5058a09140e0da438b8315055222a441388b907820e341c8815b02224ace43392af92a6214a955c7fd100e20244058a0b1412281c1ca929f86d20c54412c7170ed906f6015800b001200340e780c3018200bc0168031028a065c07f8b390202024c0e881bd037e0e8c1d383ab25560e1430f8623170a373c3ff85e5167a434c4128a0f0132286a869ca39013229ba412c02d0016209434686950ec642dc7a3c73b0e7e2a4a412c101005a00bc006802b05661a545bc868d043a1d8c882882505a646722f2c35d06160a1c1e085e5054937764b088a89b9f292404c8a8c970b28d404c8a5896f308742158028967b28cc04c8a4e93b7276c04c89e29673040404981d5041215a4322864d0cae16242c6858f0b0606fc5968b7f16fa2e0c555880301da2d4c38c8315040e14e42ee85df16f22e141c183e103260e140438b3d06ca1db615483c10bcb22a44b088b88a73200c28488fd104e24444a186410a721dba103c279167a0d9415488ab1052225c11a40ff832e0514080802d005e03040e780930012002c103878301fe0c241e283cd255a17944f68325063e27cc4fa8ddd06aa4a9a2f2c3cd078a0cac95a8355165503fe10380ff032e0404018802d005e030c0e7800d0012002c01592af0eda27b459c89f90f0605d400680090016373c7a38f390bca03da7a3c78302ea03dc2f292ca9b9f002400592d51e8e0ac41b882bd13ee0ce479b486989da058447a893910d12ce6015802d02024abc0cb80310016002400681cf018600bc103876d13f227b46e792d507860f2c59c878302ea03dc2f290a89e67009c21f45e587960f0c29085230bca1f341b78a0896731e0c0ba814503ca0acc4f7835706d627dc07b85e51671373e015802d255e00c44fc802f02ea02e4049800d001603d4799817501ee434c8544dcb9b9e372c1f050d382ea0fdc0454f3393f227b40ba81e50122051415e82b301ee4a7c1fb8b39867244ea3b6c78302ea040410485690c9a195c2c4858d0b1e160c95980fd16fe2df45c183c30bc2200c59c83fd1e661c4428488fd104e24444a186410a721db2799c7cd21a61c545c24b3996fa1e0c16183fd0f9a2e1438a9156840f065c0a28101005a00bc049800d0012002c1038f33078a4ab40ba92bb07b20f541e68175064e0cac1978b37164e03f496b81e71e7214842918f410e2e1f4459c52d783da08f2964c5730a114a061e383c30481179629083f70a4627ec2f2818510e620ac476846d0fa228243568f4d8d262812799c02b0016002400681cf018600bc016803101fe081c08092af25920f0c0ba8197250227b44fc92d701ea3ccc0ba80f501ee3d3479c92d98a460b127a6c21d13de3d2c1fb869313f628143588f4c9e670acc7a292d31e654b5e016802b02024abc0cb802f0016002400681cf018600c410380ff25924a044f6817525ae079479c8f451e6603dc969852321cd4b5e015802d02024abc0cb800b001200340e780c3005e00c4103928125ab05d407a52d386920bac385829ca50305d408082090ad216242c6858f0b0603f45968b7f16fa2e0c2f0880325a62cf41b59280a5a70794968c3fd1e714b260cb92c8a59f1a5450352cd94121c5c50352c982ea4acc4f692c901e94b2e10e8f4aa5933d1c15e8f349e8f34f47a38d3b07c2085c79a52c784f20de40f28d339a6634c41f052c583ca08f2959c1750202082495985690b1216342c78583167a2dfc5be8b8306d617844019281830a21bc43888271052244447f852b0a0537761b392809bb7376c6ee83e0a5870754104865707c14b060f2823ea57f06141548871128e22aa95ec7030ccd4abe0a2809303a206f40a292ab029e4aba873c1e506f20b12103c20702ea065c0a28101005a00bc06081cf0126002400590e7078a0f34956834f254e4ad495dc9ed25730c9407a52b586c20c24193832b06422c9c5949281850e0e1c94082a4a1cf439c0ba8197020200c4016802f017200ac044814501264ad495bc3c3078e08fa95ad2ad256603d44f6837904f208fa959c1d50412195c2c4858d01fa2cb4958c37904f20f82873d0e702ea02e404452af8792024c0df83a70c8a186431182091486026454352ad83a206f2955c3c9012606fc1ce83a70c8a188c10492a994d2026451b529f869e4a7c0de89f709262d92953cb2b065627da950c875078220b445f529f83a207544fb50e782ea439c15c80f5250b0cac0f650e7817205d4045802b012600bc0168031020205140cb82070476439c1b08239039e002417082c303ca4a141e5929b252620042f3818510ea20b44b387c30cd21f0294dc5f70fa14a4e513849317c94a368a192898cd2451a942d285037a0f844f686570411) (q (ReplayFast.packedGroup 6 0x4441478853a4a2214a3efcbbf07222ec21d7c3af157e2b445658ac3159e1cec2b7825d0d6e1f7c4b78b078ee22bae4148944957f0d9c5dd8bbd1772176c2b7889b82fe224e320886f12c224421dbc1cf076e224c1b3817d10de21c44138829117222ac1e082a505a22f341ca8bac91272b2404c8abe876f2eac04c8bb485b7074408082090ad2191432686570b1216342c78583037e07141c2839d07460eac1db816501da224c44a82db0ffe200c66342db9136175416d8c630bca31d244dcc650bca31da44accc118c231cc40185e49127328c4018c9b193a327c2fdc5d505b50ede1c283b7179e2f8c5e08ac706c2200c1878503a54205f21dbc0fd078e0e141db8aeb161a2c1c5858af30e7a1ffc187850303ca2b4c1af83c1046a22e44b088948a0708bc33d83fd0ec643521dbc3c7070a0edc0be886f10e221cc4138829105622e448888ff113217ec0f288930bc2140c11a8c0b181a200c2954893846a30222fdc22f0cf61d8c01383fd219a43546e6853b0782330c1878c74876f0f1c1e183b706c20dbc1b58c9b193a328c6528c030bc214e40f28711045e0b1496987cc89cb174c2f785f5140627fc16dc5ff09c906f61c385e481ff073c06180c1005e00b4018819701fe06f40498101028a0f1495682db13da27e4015850787aa0f1404983bd13e202644fe8221112d0ef60ff825685b70f341848145001a002c0018001064e0cac190832f153e2ca45938b3701de2cc438c8573049a0d941ae8b2302b623b44338b2f102a177442985390225093640182a91152209c45c894307820b6c3b741bd8a0e4ad41e383c3032e00b4015800b001200340e780c3018200bc018814501fe2ce40de89d503a627e44f680f313fe433c4f7824d13f6224c1b683bd141217ec0c9489391363d321dec0b9049a00ac0058009001a00b401881cf018603040178145032e03fc59c81bd13aa27b495a83c3078e141c867808c849b065c016802b0016002400681cf018603040178031028a03fc59c81bd13aa27b495a83c3078e141c86789ef01e627fc1c289f90202024c26b83bd21e227f4209889703e2080c10081ff1cea4a4419883ad046a188444984b910621adc44e824ca5230034001800113ee056c1cf8867141620543ff88530226182494884d7096612e422892cb8d261b8a878c38513f2073c04c8e7507420ea44fa8a0b0d261a545028a070d720c3c94a43bd8056002c004800d039e030c060802f005a00c40a2819701fe2ce40de89d50a0e4ad41e181d30bf2064c4f683c7219e27bc07989ff079627e40808093000600041de835f06da27dc0ad8a0907320e7c1cd886713ea282c73a88150132214c4fe81130826225c293873f0c12080c87892918c2a280c2ea84e4a1e3135c32f84b30b1611d43b1929b05864352867c0f3032e27e40a2810101260794117868d11da0ffc01381ff219a39d404c89fd09a210fc322857f096612e450086a30a6a14ec33390cf0e0a4352476c1d30bf2021c0c945078056002c004800d039e030c060802f005a00c40a2819701fe2ce40de89f902024ad44f992e71cea02644fe83cb078627540e989ed0a0e27bc1b28693140a4b8496581930bea17e44ff889b13f5141e95a83c3032e00b4015800b001200340e780c3018200bc018814501fe2ce40de89d503a643c44ff92eb0326174c2f785f90bf6280c4fd8a092522200438e92e90f121f044b18965105220ac47f88ed0a0e167423552eb832e00b40de802b0016002400681cf018603040178031028a03fc59c90f113fe27e408092b525ce39d404c89fd09a20f2c4ea81d3000600040c8808713f6177494892e906624bac50583ad0ffe0b1c0888853102a219c0ae860309ca28042bf861b0cbd13962b584e50c82140c977c91125db258447e52eb89a20f2c1c283a50c4227d432f85e50b16200c50352e9870a000c00089f702b60e641cf886713ea282c40a830b0ffe214c1e08113117e15ac3048917905a245c32052e787364b9c4fb52918bba4ad41c281bd0056002c004800d039e030c060802f005a00c40a2819701fe2ce4080800300020ef41ae89f702b60e641cf839b10ce27d45058e75102a026442981130ad6182439f8641121e2444418882712d623ac3ed846b0b424a42878d2b50796065c016802b0016002400681cf018603040178031028a03fc59c81bd13aa074c4fc89ed0202024c2fa858521e20cc49738e75013227f426888970cbe080431083aca5cf0e141d083a913ea282c972c7ff0bc943c6015800b001200340e780c3018200bc0168031028a065c07f8b39037a27e42c292b513da04040498003000227dc0ad8399073e0e6c43389f5141639d440a809910a627f408984d10826225c293873f087e080c34a821d0a321d8c86f853521e14ad60cb802d0056002c004800d039e030c060802f0062051407f8b39037a275495a837b03a627e44f68101012603cc4ff92c713de08dc1f082751cea026497189fc91371774358889aa5c7087c44bc413005108de404880b101a28245038a050bbe0db438a85730d5e142411b88ff128e225a963c37b04f24b1c0f2808707fe372a95ac197005a00ac0058009001a073c06180c1005e00c40a280ff167206f44f989f913da275495a835b06fe0e0c0c789ef141223bc4fd92e307ee27fc0f7871d1e82) (ReplayFast.packedGroup 6 0x3ca415e82b307c23cbc13a82171e560bf4169877793ea025451a42db85b61ddc6d442db846a0b6c04847779b6a07941fb809085b70fdc82c8db3057a089c1f0423583ca369c95841b982ca03fc08080310172024c0068009001600ac10486450caa16242c6858f0b060b6c11a83c7037203f43bb816d02d60d1c1cc8a6707fa1d7c7b28f6f05ae31e463a873918f5299e044808b03ca113c117802709651dde2d3839b02d5080e27a84f70e1217420dcc203020202e40dc423580560404104858d0b12195c0ea816501fe00bc05c800d001208d407e92b101121ddc0b58331001a002400592d1053e00340048003042e0acc1fe8f6524963d2a3bbc2090b1203f43bb92c2846b08242c685890cae075405c823485b7040405c82db073e05ac104858d0b12080c104858d0b1206e617081b90c6f079404442db8412162432b81d505b603f495880890412162407e85830b1e195c322816d02d61e841b887f70ff21cdc33e86370ec20a441a846378c6e0d423bbc37102d5169e2d38099012e2d222d3cb7b012a30da16dc2090b1a162432b81d5046b03f495880890371080e1fe905883730ff4798416581fe0404016802f0182030c0e78093001a002400581d105b6059418483c5255a07142fe86190c3e188c31281b902c6080c5148a21143e28543ff838d0f1608d4191831d144a284439c835d0a571f6c164d2db078108d651487ff143e17ec50e8a13037a03cc508420387aa0f140498325063e0cb456583bd039e2cf45c281bd255106e6080809303a20f140e286250c3e186432185fd07b20f340e792b913ae28a45108a1f0ffe176c2fd817f143a21b44378831104e242448886410a5615bc2d38a250f061e1455f8a2682cb0b6c0808031005a00bc049802b046a0e8c1d38165142e283c04c8a1b0c46134420984b924ee00a20b2c2c9046a0eac1d383a3073a0f2c1e1838505b607440808031005a030406181cf01260034005802b0372188c0df8165040629f45338a3914aa1f7c53a87ff0f16180c0c58a770cbe15a45608a790e760c3c3bb87db12d620c445b894107821dbc1af871121ce28b2560c5870b0229c42fd8a7294ef180c3ff84d314ee1aec3ee833d92d620c449486f08407134420984b309721a8c44b8203259506e611a83ab074e0e8c16d80ff020200c40168093001a002c0158b8521a6373c19e861f03721a547a3875f13b742245bc9062867b00b416d8235074e002c0e780c1073a4aa41d18b850756373c3ff81bd167a00c4869802b05920f2c0e881010126003400481bf067a15fc2c58f470ebe061c7b0433d9b9e2e140498695067a2c3429884d70e7622c2298c75f0a621d7438284150abd22c6079818707fe3dba19ec18b0cbd0b2611a83ab074e0e8c1ce83cb070a0b6c0e880ff006200b401780c1039e00244ed8a1713ae28a450a8a13141e1ffc1b0809902fa286c436886f0c4613444188827116222e41e0830f0592289419e858b0f161e1c32f8a210bda289a4edc23507560e8c1ce83cb07860e1416d81d101fe0404018802d0182073c049800915822eb44ed8623165e06fa4edc3ab074e0e8c1ce838513b52eb64ef8a7d14ce29543ff836102fa21b44378831104e22c445c83c1061e0b2453c833d0f061e2c3c38a7514f61c9c2f687cc965f2cbc2c280f6965f1344597865e97571bec3ae4b2f82e217a407b49db839e2e148698dcf2552276c3ff836102fa21bc41388b907820c3c34a8b0d9512026452247df8fbe29f2568c42909652a5e25984b910e71a8c371423585b607440808031005a00bc06080c3039e024c0068009001600ac95681c50c86192430c861f0c46189411a816310e62a5c5148a21143e1ffc2fd80f314392a5e1bd83e10202024c13a90d3152e1a5456882931616087c1824b0b8a621d6a54bc2752552373c1bd8b850d2a3d1c3bb8187152e1d7e3af86630ec52a5e7b68f4305a6085c7a74777853a1ddc380870b0f161e1c3e68a9690e7073c4398a111452286c50a87ff013206f45078a13040a28c617e830511331c1c14d487390e622621dbca31076d22660e7889904ea2cf495481bd170a28c4568c20105f928c614d870704020c1244cc18907c108d6080809303a20714312861f0c32192432185fd05b603fc016802f0186073c0068009158208d44eb8a291442287c3ff85db0bf605fc50e886d10de20c4413890912221904295856f0b4e28943c1878b0f0a1ca450a8a2706e21f32439c7ff15961a5453e423580160024060802d020203fc16d8ac1046a024c95681d1038a18640b84235812607440e286230c92073c1b883e104f209d44ed8a3106d605f4439882b113208d2567c7030eb528c6515809914612b2e3ff880315352b0e417891a95830b6c07a4abf8e4a1f323efc7ff075d0ede0fe82fc875f295452681bd14cd0b6e0e8819501fe0404018802f0182030c0e78093001a0024005802b05b60c241e283d5064e0cac190832f255a07142fe86190c3e188c31283b7075e058c07787df157e06f45e48bc70bf62f1255fcbd517ae17ec5e947df97762edc2fd8bb8875f00bc1db83af02e10ede3ff880317ed0ebe19880ff005a00bc06080c3039e024c004800b076e0ebc3ef817d15a22b2c5608ac307224b7c35b825c8fbf002c001886f10e2209c41488b911560f043ef82a505a2)))) (q (q (ReplayFast.packedGroup 6 0x288a272c10f14c22254272880714ca1d7c39c8a239b7e27c60c38d5489cb074c1f083a907362994529873909ca297c4ebc5ef165d225618a880306b60e0c1e08a6311721c5c413887391520aa22fec27503a6179452c830b10e61a545448803037a29a41ba83e1101217f4545487387520e6c54692e514d120960808a4f0ba62066528810f149617961d085e48ba7134430d840f0abe159425c87050cee1b5c333452b812a04040e78093157e28cc29585690afe162c2c28a41148a28fc40183150e3217ec29c8a430bba29dc51d452b89a202540d281a30202073c0498695148a200c18a83b71482043c3bb85d30a56202452385fd86d22092295c1d30a56197a2e9c5ef0bea290c2fd8a3e8a5715bc18a88030c2a18845218a490e72139451b85d304f228ac1b283c1160e22ea272c315100614aa1dbc4d10c36103c2b283b7096612e433b8807101a21ca101c02b0016002400680c3018200bc016803102ca05f40bf80ff039e024c4f98203048a09d497385e513ea4b3c0be81d302ca00b406081cf0016000c0008803062a06f427289f701560dd442083e11032202442a8a0902260da438b856f0499179613a850383fa095a272c3151006074c0de89f706ea0f844038809101a282c5048a0507221cec1b486b905924a92101c101039e024c55f8e752576074c4f992ab0d2a281c40184d1076e2804101850309ca197a281c315100617f430a86211406282c39c83950a06174c4fb852b86ba1e2c29545d383a60dd41cc83e08a070e5418a880304f20a044f78a0506ca1aec96e43b789a2074c30d840f0cbe10fc2fa82078bf20ffa101c9f303a64aac34a8a0710060c542688101140215bc10189ff0e3214e42fd85d3165e280a101ca0713ea280439e84d103a617d432f86210ebe276c0c38f4316f23dba0bfc101039e082424980ed01de15a4322864d0caa163c2c1817f012a068c1018275112a0edc103850306160c5463c43b787420eda281c2070a0617944018cc3021e31e244ac37507364b0a2f2c5e5112a0d7463c87190ed9140e636810f1939081e62d810f18c5080e0e785a7187230ec60d8c3f0e320c5440185390bf6177461e8c35089e06e40c383fd08fd06e610185cc82ff040410485830b1e03bc076849302ea2dfc5be8b3916a62e0c38c8189062a200c10385fb25862e041c2816716ca0d743b6417d82ca03fc018802d005e03040e7800902fe0c240be81b9142e2cb45638327065e068c5d989f117c506e6184832506560cb452689f913be28b453c417d82fe0f541e2830902ca03fc080802d005e03040e78093001a0024005802b037205f44f689d7012a068c04b8a0f14360a94281836714220c741948a1304ba043c36f8a1f0afe186c20785310ac90a964018805144a1a3c511417d87b20f5c18481cf0172024c2c6832706420cbc0be81a3012e0a942688b0d082605b451a843e961b2c340f68f28961b022c58681ed20b12c361fb80fc95930f341e2834f06aa0b463858298854b2ed45f689f1159105f654f8b27166e2ca41b3880302fa21bc4388827105222e445583c105a20a92516c1a313e30d9c40185029137026404b89f0837305fc19592b882ff059407f8101006200b401780c3039e002401581b902fe285c5968ac7041206942b485890b1e2f745f185e11006226a0bfc1b902ca03fc080802d005e073c05c8093001a0024005802b092627b404a81a3034a025c507817f143528a61cd83e092d71bf4333417f8202124c4eb8a2d12d605fa50ac273048125ae07b858509a227b4080841302da225c102843f0c2a284c28c810f0abe287a0bfcd2b1a5e3ca47988d2d03da07ac51a82bd056609cc51083e11e5e176c1d4839b074205fc5148a15142621b43c582d7106225ac3ed4a2d8202124c07b858509a2104c045823587ee10fa0dcc165006200b404981b9046a28b44fc8095147209d40b5839b07792b46465840a945b2b445168235037205940808031005a00ac5864b2f8c2a197a586c0f7012605ac0b6839b161a2afe55f8a66946b134430a8a7d146a197c227858507fd2b46516823503720594018802d0172024c006800b005603dc5688b2f170a05aa5d6c6130cbd2e1613a800b00120dc412b821d1a652dee13a8b7903fe08ba597c101157e299c0b580f70202024c5974b4985ae0b747a44b3d9a82350c1f04b2f82da2c3630a837109a2161420984b3087e1154346852316f2199c14a82c495a30224045827903ca0de41fb8dca9583185426883cb079217ac227865f086212ca55fc099012e39d253ec5e90bd60ffa53bc4d70826185453ac44f09651f7e1d4839b07421f7a533c9fd012a28f231bc8b9078108d60dc816501fe00c401680c1039e00240058235070a0f0c1e5863713f2025451c83a907360e845d687de8c6f06e4516823501fe0404049800d0012002c01586371e522de4798463781ee02e4533863720b1299e1e383c307ee4b040484a2d837203d216dc10f14b108d60dc816501fe00c401680c1039e024c004800b05b627e44ef80950346069404b8a3914de03d45338a2d03ca36a411a4a6784ea0dac0be886d10de20c4413896b1172095c12e81fd0d6e1b7c52a8a7d0ffe4a8c16683c085b706e40b280ff005a0034004800b05b603d251ac4d115a2197a16dc101017203dc16d8d2b1a5e) (ReplayFast.packedGroup 6 0x49bc20541e787ba0f2c011801d04ad06f62cd84ec82ff09e40f2822e82fb135c11a41659126061207fc649100e2a5a05cc3cb0c92070a017c031005a00bc06080c3039e024c006800b005605940be80b906120f6407f817f13da285c04a8097141e286c15281bd143a080c2b4857f0b16287c512810f0bf6284c510831d14221c6429c85dd14ee28620dec4d107b2074c08085f50b0a197c30d82da82ff05fc04983d5078a0ef20bfc31f01fe0404049889b0eee299c0bf8095021e28e4520857f076d05fe07f81010a0e27e207fc3d5079a0c240e7832706560c84197817f034a025c0f38bb317822f8c40181bd179e03bc5ee85730e3209341b280ff174d079e197832106560c9c1ec83090b1a03bc0f384d106160cf41008bb917e62fbc5f888030ae61c642ea8390867b043c5e48bb1178a2f2c2ea85730e3214e20f3c3d5079a0c245f68bb517862fa440185730e3206f41268bd106ca03fc5d4417f865e0c84195832707aa0f341848b2716522cdc40181bd01de4a9c59885730e3209341b28b2301ff2b240c392d6817305f40b280ff020200c4016802f0182030c0e78093001a0024005802b017205fc4f68a17012a068c0d28097141e286c0f3833d0ffa20244059293144a03cc2728a1c867b040415280f3040615fc16dca1f021e284c102889683cf040450881e70ffa20244059293253e28920f3ca11142e13440e98101054a079c50e82030ad219142bf858b143e289408785fb062a1c645098a210a720e842ef85dd144e28641c1844f07c212cc25b84110dae09443338305040f1c1c17e4203943a13441858201144217ec50f41e7942e16140f3420189a2074c30d840f0cbe081c21f41e7942e13440e981010bea197c30d8a1f021e284c1d0820107c209cc0f38203030e3ce428c8f3d085614d479d4203a0b2146482f85350856416a100ca1706b60dfc1c181e7141a4a4c4778a1907ee062482c417f83a604040e780930412124c07680ef0ad2191432686550cae163c2c18b2d17662f745f18bdf012a025c38c8803062a043c2fd8baf17b614e45e08be10bbe17741d08be517b20e0c22783e1096e06e413986df04a2061c0f3830505fa3d043808b0a817305f40e98165020200c4016802f0182030c0e78093001a0024005802b02fe02e44fc80950346069404b8a3914de09d4100837b04060f841d08a55021e29cc20b81ff0051080e3fe8809101629ec53c80f309ca29c2100c27503a629343ef820107c21ff4404880b14f64a7c53c42018fbe09d41ba838314f6200428183ae817300ac0058009001a030c060802f005a00c40b2817d02fe074c07f8101039e024c101837b0172068c0d28097067a15a432b857f0b161614100827505b60f841d4839b07421d7c3f7852b14ba2a545358f4710322a4456083848a570ea41d0875f15960404087852b14ca29845608739070b22c41c24201812a04040498abf1482043c1008776867b025c0d281a30202073c049833d0ad61ff4404880b01e617942e98a8915162a0c272c57309c917962f2880b100e1d7c4128a5d152a3d1c51148259016201c080810f14ca298439c89f113b51fbe52d810f151d15ae13a837b03a604041f083a907360e8434a8acb0ad6174c5468a6914b22a2439d830f01e62a0c2b98819150e17bc309865f09ae29fc2ee85fd8c822c1c489456b86f6074c13a83e107520e6c1d0869515960b6c268830b01e614ac52e8a93152a29ac5478a910ae63d1c40c452b821e296c2fd8a5e867b069404a8101039e024c55f83b7148203cc51f856b067a1ff4404880b148e2914272c7150bbe0e4632092ef0a110cf6268830b148617ec4018695148902e61bd81d3039e024c05c82750bca27d419e86570afe162c1f08a01140e0ea439e875f070a2dec0c38f6e870b2dec844433d8bca27d419e89fd0ba6280434a8a070e7a14ac2728a00867b17944fa83850ffa201c405880d1416281c502860d07221cec35c833d25450e162f289f504ea0dec0e983e1070a0ea41cd8a0b13ee18343f78695140e1cec07989ff0ae617f440c8a030bde2eb240cc7ff0baa1e2c11bc641046e1f6a3f7c37b03a609d41f083a914161ffc1c285e513ea280439f8695140e1d7c2b780f313fe17ec50185ef0bfa197c4ed85bf11622dec0c3847e8bfb18343ff84d709ba27ec50285dd0d7219049518237a5aa243a05cc1cf0172024c55f82370c8a193432b857f0b1616145008a0713fe200c2fd8a03103208045038a0113ea1cf42fe87ee90330dec0e992e307c11fbe0e9875f075a059c51a90888bfb13442fe8a77082622c43f784b88bfb13441bd81d3032606e42278413011a12e40f287ef20c508de26883b714021a54503880301e627fc2fd8a0306160f2c11b92c713dd08062098201005114ae403875f14451396503880309a20c2c50185fb01e627fa185c1d313ad080e015800b0012003406180c1005e00b4018816502fa05fc07f81cf0126080c0d181a5012e14ac27285690cae15fc2c5858510320b6c2f2827503a617f452e8a93151e0c2c4018719037a0934535835b145117f613a81d3021e298452d8803062a225438c85fb07c214e452f85dd1582295a16dca850bca0b6a272c275020220942fe84d10d2a174c2f281d309ca29745498803037a29ac1ba839b07c2201c3af8a950e76)) (q (ReplayFast.packedGroup 6 0x16463d865b07be0f74015803b01be270a067c807101a324402c8c7b0992202c64a8809192e14e460086af0ffa09ac379892f1056245445e892d1052217c495882710de15ac746871718ba1774532831b039a09bc2bb80f3026a033c5784539900e202c64a80591012325c1ee83d30a721c5c62e823f101a202c0f2869e8a73201c4058c950bba299418d856b101a324402c8c7b0aee13244048c970ffa196c3288e8d0ee61ab44a48c7d1056235c29c84250dae0f8c2414539900e1774532805918f600ac01d85391385177613788071016325402c8c7b0aee202464b87fd07ba0f4c37486e701e203bc62e8af106d20c543b985dd1286090c41381d910e51b9e13788071016325440486e7192d1ba62b5826f100e2034648880b192a202464b8c010d5e3a34373c71701e231722b5c26f100e2034648880b00b231ec2648809192e1ff438886970cc61cbc2b58c0104d61abc1b686f31256209c4af87c50bce03cc578456b9016202440680590d2e198c397867b0d3e1c44137880707ba0f641e9817f03ca00ac121856b0daf01ac403880d1922202c64a805918f615dc26487fd06361dcc4a288290bba07344248af10102270c13880cc8bbb01ac403880d1922202c64a805918f615dc4048c970ffa177437386ad1386021463e426f80b20ff44048807192e202c64a8c870e2a2034648805918f6196c32b865107b209bc63e848300d611b474686af1802021404389c315e21ddc18c831b062a2f345328c5d009e1b5a236c80d101620241fac72d07cb198c34b426f8d5a0f947264059900e20346488809192e09bc63e86ad00b2321c1ff83ef1c990166403880d192209bc63e84c51012325c35685e3101632543fe83f507c601644e182710de624ac41388eb08da01cc57880f30a46317438b8e8c80b3201c4068c911012325c1378c7d0d5a0164015865b07be0f7406e80af0162309c64283850d7a3a221fac0590056195c32d843f100e20346488809192e09bc63e86ad00b200ac32483df07ba0f641e983cb0042009420a81c5258636646478b63020e2992137c05900562034405826f07ea0fdc2b443f5900e2034648880b192a09bc5e6831900b200ac4048c970ffa196c32b83d9190e1c542b985df0ee6250c41388fd07ea1abc6008539138600e453282090a120f8c012843e87eb20244038c971016325464387150fbe3a32137c26f0dd23a341fa87df900e202c40486570c921cd439686fb0dfe3a3c73c87df1c9a10ac72e855d0a66323a3efc673058637521fac26f041a118402c802b083a195c27e83f702fa393400683f5118a231c408881510fe20d402c841d100e00840138413008a35cc6f68c85013207d2374c0590056201c4058c951012325c32d86570ca20f7c1ee83d90e2a1c5c6438c5d07ee05f407984830042009c06e817f011109be02c802b100e202c64a880d1922202464b865b0cae19441ec86af0dd2300429c89c304de120c21f806b010e2bc43ef86e70e2e3174013817e8fbf201c4058c950ade105464746e79012201c64b836f0bce203464884cd04e2073c4058c950ffa0f7c37347779012201c64b836f0bce203464884cd04e2073c4058c950ffa0f7c38a85730dcf1dcc4a18945104e20a443788491226060c0648641028a067c04980b916c509be4038809192e1ba44058c950ffa0f8c1fb8c870e2a15cc2ef81a78ee6250c41388fd0a11033e0808809100e325c3fe864907be0f2c2f3836f0c82060c1e081a7028a07045b14059900e20346488809192e196c32880cf0d5e1ab46008c7d0dd20164373848300d6021404389c315e2073c13885e706de09bc423882710de0612374c807101a32444048c970d5e30044058c950cae0f6418c831b062a1ba45e68a6518ba1b5e0bf802304110166403880b192a321c2b98809192e1c544068c91019e1ab463e86af18021ff41ee83d30ee62514414884900b214e468e89c304e21cd4396826f0cc60ebc1214059900e202c64a8c870ae6202464b87150ffa1dcc4a288291092203464880cf0d5a31f43578c010cb6194402c826f087a120a137c06b010a270c0e786d6819f201c4058c95101a32444048c970ffa346c219843d00b2033c4968829128a1ba41378c870e2a1bbe2b9877284df201c4058c951a361ba4219843d101a324402c80cf125a20a44468e4d04de15ec532805b179a19cc10a46e986320c6c5e6805b14c909be68d8433087a201c4068c9100b2033c4968829128a217c67a880b192a202464b87fd0ee61dc438b86e918ba04dc2b540cf900e203464887fd0cb6194432486f30dde131426084cd0d6e31f464289c30906033c25c405984de09c45e6805913851ba60808737100e195c32484331cba159429d8c8e8dcf201c4068c911012325c1fb8c7d0d5a10f468d46d7899a03322fdc271099a1bca2f2c3690f8917761b785e70ee61f144a185d392c2257a2b5c0f114c914e632d83df07ba14e22b4d2490d3114e604280de8a571c542b985df0ee6141e28292ed1285140e37f923e89cb1a343334411905e21921dbc26f0de50ebe0f286988723179c0c243858dd2198437342358e1208d21c1c70b069a0a721b2c06708910cf63809230861703ac92b430989de0b6e00388f71246206a152c34d02d509364a78832846b202440387a70b8e3222101c8890403) (q (ReplayFast.packedGroup 6 0x1f024b0c65b0ca221bc262806b0905253e7308d9f101a201c32b86491d02157c49bc53519cd24b618d876f027224a64a588f79232218a477c127041113161b78184897f203440384c5097e337a2f2c7170bc920667228df307b20f2c6cf82fd1031235e43b890e918f196c1ef83dd0162036a425c85f128e244a415c82b1095231632b864907be0f641e5811d041200540e248b180a2013c34f48a9925221de4b68876912b254c49b489381d6202c40488070df61d6c3ae872f0a4e0b1c14f888989d64954145487f9016201c1ec83cb05fa0bfc37d86830ab61d6a439c885247a0a2a359c22d03d911b64068809100e1acc2368cee9067202c4048832908f037c4e848259ca2118c73945699016202407780ed0e6909ae29c826b104a21cc0d2880b100e196c32b864907be0f641e583e50ad210fc20a86fb0e0200840138025060a07141048059108e21fc54d873d152921fe406880711122e64673810510fd2226406880b100e1cf40848ced10ff1ab46cc48739012201c32d86570c920f7c1ee83d9079621cc0108027004a03740e2820913a62e9454e83e5112e10546718ce9012e041c6ac48738cb6195c21f83e4904b005c00d801904d60694406880b100e195c32483d9079615a437d86ff0e021574182882500b2211c35886ad19da219639e8ce68d63202c404880719e21cf467445699016202439780f30e590e46320877315d6244a135c39104d61ddc4048807101a15a467781a510160f741e9869f009a014404580f504860adc412846d8d6230621c8c26b0eee005400d80191012201c2b48b21101a33bc29c81a51016196c32483dd07960e44029869708da274c33a807304be12e46a78c590d7a338a3bbc2c301ea013c0f6426b8ad214e4406880b1012196c32b83d90eee0b0c13582e08eef0694432808b0eed2196405880d0cb6195c1ef83dd0722037401092468eef2024403880d19de196c1ef83dd07a6037c12189d3183201d43588d4a8ad314e40d2856901ea2194027804901161dda359c80d100e1aca3bbc80d1016202440383dd07a61cbc0f687010eed2196406880b1012196c32b83dd07b20f4c1e592c304d7009421f826a8f7f0f741ec83d30796006401192c28ad314e416182b70f7e15a401386f3101a202c32b865b248d15a6406880b07ba0f6411785688f7f14e40d2880d100e0f741e987bf105e11b43bb48479c9249146fb482f901a202c34f47bf834a203440383dd07a601340458777904a090c359c6ad0d66305a236c65b0cae0f741ec839101160f940298f33045d0f96406880b101211b434b80f307c91bce406880b0cb6195c1ee83d9045e10fc33d86968a73148c1ff43918cb60f7c1ee83d9009614e411742a78e2e0da41538773115225844a141a5901a201c668880919aa1aa41c88dd5034a0ffc3bb41a5872237543bb81a50722202c4038cd3101233543798c670e2e148c74646f387b20f4c96c46d7887a0fea111c80d101619ec1118698834b1b5c3798023003e0692379cd1b0722375440383dd07b220ba0d2c80d100e334432d83dd07be03744e682710ffa1334379892f1056245445e892d105225146b98cf51016334c4048cd50c920f641e983cb1b324b0c0e28a81171615ec18d81a503461dcc32087bf07811b5e374806b1016202401586d71d1a20ce3809218905f08bc6f6821117cd209672183d90796006400b8ded05fa366440cc2d300b12056417884e8eef19cc72646e987ba0e44403880919aa203466883d3048630443578e228723201c1c886e887cb198c397439187ca201c4058cd3101233541c887170e2a319c66781e501e6023a1c8c3e500d60764405880719a6202466a8391139a1ddc588808f0bce0dbc0f28c67062a072c95f477787ca201c4048cd5101a33440408c110d5e4a1c7464391900e202466a880d19a20e440f28c110d5e0b0c7464391901a201c66884cd04e2073c1f2806b03b2202c669880919aa1ff46338369062a1ddc54082a9115222ac4138829108e22e443880c9078220541c88b10902b024c4058809100e0f7c0c380ef01721cd45c5819d1b7920463fe87ef92861dca3bbc80b100e334c2bd8315101233541b4880d19a2133413881cf07ca01ac0ec87fd0c920f7c1e582a91152209c423885d1172032409a83c1012604040d181c517150f96405880719a6202466a880d19a21ddc63387ef102207941f28c1116221abc74680f30e2a333a408c8070dd3202c669880919aa1c4c406880b0d32201c3f7877718ce1ba41598e448fdf201c3bb82c318cd0f96403877718ce202466a880d19a2196c1ef83dd03ca08b460880df07ca27323efc80d101619ec10e86988eef202c4038cd31012335440683d907960a7c38b87771d1a0cf43978e430cc61bec34c8e8f043a1b9c6f64777900e202466a880d0d523342374c28507b20f2c33d86771be63a6c373c2ff05aa016236bc80b100e334c4048cd50e2e1c546338ccf01e603c45888a810396179c1b781850af60c6c09c85dd90de258442e456b905624ba29cc01f01b90f960ba82310d5e01c40488d4a84df19dc33d8d211a160b7400e8d0284d70f9439740cf8cee1d7202cc80d1016202440387fd192e324464a805918f613242bb85dd14ca073418d8539180209ac35786f3125a20a442f8139019e01ac40385dd14ca) (ReplayFast.packedGroup 6 0x30c67d40c1877e201c405880d19da1ff44eb8772817b201c406805b18d6250c4058ced0ffa049c02c830f13ae03c43778ce480b722e443c885d1012201c4068cef06de072c040880b19da1ff432d83df07ba0c544b08a99102218ac2b7857719ce331405e8121024e2e8c02c838f078206b404980db13a2016c06040bd87ba0f641e983cb00a24b0a02dc80d100e195c1ec83b304da02f45fa81ad00b62e8c09082088183201c406880b19da20442bb8cc50ade339c315885d12c22a6418a88b910f22024677836f039602043fe8d290242049c5d18059071e0f040d6826d01822fd402d8cfa9023201c406880b19da0c544048cef0e2e20424f6c91110f22024403880d19de179c0e58081101633b43fe865b07be0f7439e8059023e2e8c30586410352024c05f80db13a1276e673873d00b1258618a81cb0af604d24a2c1cd0bce131245dc80b100e1a1417988b18e0e1d72447c931111d177e4048807101a33bc2f385df163e03cc67248659016201c5d5485f900e202c4068ced0cae19246d1856110c91fbe40588090a2e1bfc39646dd928e217a31ac8bb0781178e41387ee8b47095c62a44179016203432d83df07ba0374026804b0d3d0ee640688070cb603fc1c2436d901a202c933436987ba0f2c1de41a3901a201c405864907be0f2c0128021038a2e8c33c84170d2e339c209810719be025c6ac416584da00e4403880b101a33b418d857b039a1ff442f888d128a04dc08080b904261dc40f88737097d02e640688070c920f7c1e584130042337c67f81c5012e2e8a040c8071016203467685a315320c6c2bd806b101233bc1ec83d301720ee41b7836906da2c7c6358c17030e03cc4768081034a2744263852b005600e45fa817f03ca0ffc01386f28173201c405880d19da168c54c831b0af601ac4048cef0ffa0f7c0b286350bce177c2f18b1f19ca06940c380f3010e020c6358c1713a21c5c13482a701722e8c0d187728a57073409c80cd07cb217c4a38848834707344a2894b105220b442488bb10c603241e081a302690a9e4048807101a33bc4058ced01e631ac38b8a990cae008400a817d198a0f9401d8d1c82cb201c405880d19da168c54c831b0af61ff436e81650042007c15387710ee61cdc38884bf13dd0a9e403880b101a33b42d18a99063615ec0e6806b101233bc3fe86570c920f7c1ec83cb1286252c413882d10de218c2628135163e061c0e08ba3020e041467380590abe0bf427182850a560a9c283cce501e631aa25fc80d100e195c32483d907961594182844399ce042402c41658dba201c405880d19da168c54c857b039a01ac3fe865b0cae194432483df079607145d188b10a0e25840838ce7082e12cc2af856519be1c1491f89db09e21464675847d034a110c25f8e6b1ada05942368097163e02044e849db8b462024403880d19de202c6768ce501ee1c540c38dbd032e35e24b0c8071016203467685a315320c6c2bd81cd00d6202467787fd0ca219246ca813513de2174388882710de257c26287c1163e1e0c0c385d11b061d662d08cea8a0f201c40686490dba0f2c1ef81c51746202c67685a315320c6c2bd81cd101233bc3fe89f108ea141c67381071ab204d442e885f104e20a44b088bb163e061c04380831b06305c4e8819d04d20f02283c807101a19241e583df038a2e8c4058ced0b462a6418d857b0ffa195c20b855f0aca138c39b87590e22146c3b7850719c91d663248657100e20342d18a9907960f7c0e28ba3082e159439b855f0e0a202c676831b0af60734035880919de1ff432d89ef020a01644ed875909f227e407f8205005200ac09c892d10ba1c5c4f649f99012201c4068cef07ba0f2c66f845f0d4a1a8c12e8c55014235e46b987b51b01105e40688070cb60f7c1ee84170036105466f80dd198a274401d809719fd27c6403880d0c920f2c1ef81c51746168c54c880b04d627bc0838ce713e2116422d89db0cc227d620a869693e3196c324841713b612e4351845c93df201c405880d19da168c54c831b0af60734035880919de367c09a87150e2e217467289ed98d6209c079886f098a2c7a4edc807101a19241e583df038a2e8c4048cef101633b432b855f09e2171467287151b7a35e40cb8d9e9163201c406864907960f7c0e28ba3101233bc4058ced0cb6195c302860f0c1633ac66f8ce7082e157c25984f10b8a113c672826b0e2a36f40cf8d788dbb201c405880d19da168c54c831b0af60734035880919de1ff432d86570c920f7c1ee8101002e0074012813501ba217442f89d1104e20a443788eb1176244c2628b1f030e02e45d188b10c821814307860b19d6337c67384b30972113c0978441034a0164235838f07c60f0421f826518aa1b7434b48b1900e203432d83dd07be03744e886570c92130c26584c719be33140d284b308ea10fa2d1c06b1012201c4068cef101633b43fe865b07be0f7445888c5002e048c092801d139a2e8c02c875f19ce037458f81c9061e0e3c2b7860b0e7a27442f3836f0b4605940638d2093af2024403880d19de202c67687150e2e33940788c6a915b25b445649cd9012201c4068cef101633b4077856919ca1c544e648b187ba0f641e983cb11624b0a4e6c807101620346768123024a01643af8ce70e7a3a6a458c80d101622c24e1c5cf0f06))))) (q (q (q (ReplayFast.packedGroup 6 0x110a02dc8071016203467683dd07960f4c1ec805502024b0c54c831b0af6202467787fd0e2a178c02d40b9900e20341ee83cb07a60f6402a810125862a6432d83df0102037c4e880bd018a33ac2e286570c9206a405c803917ea068c346855f0292339c0838ba28173201c406865b07ba0f7c04080df13a20154080865719f602e4039817d0dd106a6403880d07ba0f2c1e983d902024b0c54c865b07be020406f89d10cae1924662803b034634642af89371a29031602a8101100e203432483df07960314300860519be2e8c05a81c4818b164405e817502da051422080551012201c4068cef06de179c0e5818110da20c448485a509c6031433086650293192408083cb07be0714406880b100e195c4628021003e2a642af875b097d0316324805502020f2c1ef80bd02ea05b40e280b508bd030e1ec83cb05fa1a1418040bd888201540808081101a201c32483df079607045d180bd19d605343028d2f01862a64403880b101a33b418d857b101233bc1b785e7039602043fe865b07be0f740c0886f104e217448881390c8200ac06288468187201c40683cb0c92015408083df03822e8c302814d101233bc1b785e703960f4c4eb81811b7a21b441889090b521e0c3c48cbb10660d4a05ec809100e2034677836f0bce072c040865b0ca202f40618a9913ae06046de887504d620b44b381a90905030e05e8807101a0f2c324805502020f7c0e08ba3101233bc4058ced0cae1944083810519ce0164061814919ca13c42e785610d4a1d443d44149863615ec1b785e70396202c40487fd07b20f2c27e87151b7a060439a82b710de052418040c380aa201c40683cb0c9204041ef81c1174604140838103101633b42bd80bd0b222024677836f0bce072c19880c302ca339438a8dbd03021cd415b88711b6220a492b818591fe141205ec807101a0f2c324805502020f7c0e08ba3029632ec06180bc82cb201c40683cb0c92015408083df03822e8c32b8107020a339c02c84f102ca15820a4c8270e6e250c3b740c387a60f2c3528354817b201c40683cb0c92015408083df03822e8c0cb808107ba0f641e98149017a069422d88c713a201cc6938015003e4b0c67d822f01862a6205ec441101a201c22780bd19bd052602a8197020205d432b83d9030a052410489d70eee35e20a4c80d100e015407081490cb60f741ef808101b627440cb8d2700de001c40d881d1146052c0ba8a9901ea041414f82b3051235a20c2c101101a201c1ee83d907a60f2c00a8021003e4b0c54c8107020a12fc673805902cb19dc3a88666817b201c40683cb0c92015408083df03822e8c0a58cbb029203840cd81970102196c1ee83d907a602f44ae895f12c620c4413882911e224440c28015003e037c961822f13a22a645fa8165105d06164048807101a33bc2f381cb0102202c67687fd0cb60f7c1ee80db1a4e35744e8800f0986001c3208495104615bc2bb8200817b201c40683cb0c92015408083df03822e8c040880919de202c676865b0ca20f741e980bd0486120c60b81a9030a31ac38b8dd7046635420d4c36f0bce1ff432886490e221fbc4e141858202201c406865707b20f4c162829100b2041454c820901e202fe02883fc817b01544048807101a33bc1b785e7101633b43fe83d907a617943e28c6b0e220b1414889d700b2041454c405580aa209c43780bf1c46201c406808107a60f7405e8243182e08cc6e340bd817a015441388fd1012201c4068cef0bce02044058ced0cb619440c2848307c60fdc6728715259106160d2818500aa209c43780be830b0204406880707ba0f4c03b8241182d060e240846d034902f605e822d105d030638b8315055102f602a882710de2024403880d19de179c0e58081101633b432d83df07ba037c4e880c10e2e31ac2628071182e07944178807101a0154413805b017a3392060c80d100e0154413805b19ca257c437880919de0dbc2f387fd01821f02061c03917e903063c18807101a196c1ee83df0102037c4e8880919de0dbc2f381cb0ca21924262818100e6051437484830a4614642e78e810b3e33aa02dc807101a196c1ee83df0102037c4e888fd10de202467785e70396202c67686510e2a15cc262850900e60f8c02d40bf900e20344048cef06de015e2f38056817b1f7c403880d0cb60f741ef808101be274402a882711d621bc4048cef06de179c0e586510c9202f41f183f7034a01cc26381831a6e11ac0a28c890882355c2e88758817b201c406865b07ba0f7c04080df13a20154413886f101233bc1b785e70ca2015c039805b89061ba202bc1cb03090156403880d0396202c676885d00aa2a642bd831b02690156403880d00b631ac4a1880b19da20241ec83cb00aa275c0788d9f19ca0adc2b98057061e016418086fb0e59015e1ec89d71b3e0f2c403880b101a33b43fe876f0e6e0c0402c850310bd015604088071016203432d83df07ba02f44e880df00aa015c34f40bd900e202c4068ced017a339c2b7891110f2202467785e7039602043fe80c107620c3c02c811f02762e8c3058641035a030c05f8cfa8183250c403880d00b631ac4058ced017a339c2b780c1122222e443c880919de0dbc2f381cb01021ff41e983cb0782275c09d876f0e7a016408f8ba30c160e2c3208cbb05220d3c0a289ed0352) (ReplayFast.packedGroup 6 0x197a235c8050de1110e40483290e4e1e02211c36f0f850f7e321864709010db62bf861b09a2197a144c64111ae06b2137c08706fe2852135c6ff0a3613e207fc31b0af619044258134819f033c07f880d10162024403865b0cae0f641e580150042007c00e843f19921a5c7048e0f0cee1084182826f192d080e10181f8819f0f7c1ec80ff003a195c00a8143003e0a4c406880b0c920f741e5836d019e0c1433b87070d320a24117855f0566146407d40cf900e20241ef83d901fe007432b801502862a74149880b192e09ac40588070cae19242af85650e1a033a1b6c80710120f7c1ec80ff003a195c00a8143153a007c149880b19e219241e582fd192e0db40848ce90abe15941dec677249d0db62bd831b039a1ff409a8d8f1b0e218c16a891912961dc218cc67919190a4e2158292861f0c6410a4293901a202c33c869683cf11d40454165884a213c46188da81ff2024403864907960f7c0f38017038a2e940e48019003600ac02a880b01fe3324264880d0ffa196c1ee84170d3e274c0278271153a0a4c37886b70972097c0b242939012201c4058cf1063615dc02a84c90ffa195c324892f126624c448c894910c223643b8813708461cdc29d829283cf202440380ff19920f7c32d86570c920f741ec83cb01ba274c0f38027004a050c0e28a9d174a00ec67f809506da097c62c41e7900e202432d83dd07be03744e980ff101a202c32483cb0d3e0db425c816503fe097a0b2c809100e338c02a8c590d7a11b207fc80d0cb60594209830f0cea03fc406880b07ba0f2c1de869882cb201c404844313a6338c0b2846b03ce11b6404880719c6203462c8385013235d2235c809100e338c23581650886274c40683df0cae19241ec83cb0286071454e8ba5012e33fc6ba8039070a0da45fc446b82ca015426088071012110c4e98271039e1ff41ef8649079600ac00b81c5174a025c37880cb126611a648c884c88870f7c32d83dd24690596404880700aa202c32b864907ba0f2c35b86bd18b2097c3df8205004600640138a9d192e14c40b2430f8cb6192420984b8854f09c426680c88527159467442899016201c33b875a82cb15940b2426b8ebe0592100c6fb038319dc33341a9901a202c32d8649096e12cc33a84130d2d059640488070d62059467441a78df6224c27e872c8347073418d857b026a24a43b94185923221d20c1c6fb0ccd05960848da2817302e458e8b0502ae2af205cc0b916ee053465b41498cf2199a062c701056e0a6a060c3f7090502f66d78e3b0672380a05cc14f02962e82040c67f0dc1016e21583fc80ab016c00d8807101620346768055163e02e404085691532073402d802b0ffa15ec49687370cae19241ec83cb0032005c182856513b5020602d80b901020f7c403880d0cb619241ee83cb002a006400b80db1af207144e88ba3012a168a02dc0b90102016c05e8d5080b7016c04086511012202c32d80c10e6a148c24140c1901a201c040865100aa2c7c0798ce50bbe202c676856915320c6c2bd805b01721ff432d848307c6069a05ec807101a196c1ee83df0102037c4e880b91a3a02ec6bc8807101a196c1ee83df0102037c4e880b91a3a015458f80bd153200e45fa805b07b2007c153801d103208bc15980fa817b201c4068055163e195c1ec80bc80b7201c406865b07ba0f7c04080df13a202e402a8b1f0cae0f641358d1d00b62fd401c8a99017b273410440b9900e203402a8b1f101233bc4058ced0e2a1c5c283405b900e203432d83dd07be020406f89d100b609ac4048cef101633b405e8c6b0e2e34746a880bb1af202041358d51034a3a342348e4f07fe1464010801d129d016e0d28081101a201c60b846d243d01560408809100e2034677880b19da196c1ef83dd07b20f4c1e58055020202e406f92c313a22a6402d81a500e633ec01c8bf504d6354438b8c6b017a11b46a540bd87ba0f4c962405b8cb6020402d8651090102e6403880d005602f467280c11532202467785e706de03144058ced0af602e2060c0c500b62024403880d19de0dbc2f381cb0102202c67687fd0cb619441ee83d313ae03c4635818110e221d4414882d1156259c06087c503b2090c0c140c580b601540808081101a201c32d86510c920f7c1e5814503822e8c0a5814d197633ac2e885cd0f4a1e8c0b28a9913ae48fc28c8d511c9e39bc23f8465034902f602d805502022024403880d19de0dbc2f3880b19da1ff4328864907be0f2c38a8573017a05140e08ba3029a33ac2e885cd0f06138c3e089631052061205ec807101620346768573101233bc38a805b06de179c0e580810ffa196c328818110e221d4414882d11fe259c28487c507c611fc0d2826b08d2354205cc1cb063604e42ee818080b7201c405880d19da02e46728573101233bc38a805b017a05141b785e7039605d43fe818101ee21bc027882717ea250c18c87728173016c05e880d100e031467585c500aa020432d86570ca202e4292848304d502e6080880d100e195c32483df0796005400d81c50abe2e8c67381071532275c291894e80b7203440380bd028a016c67280b9101633b41ee83cb07a60f6402a810125862a6418d857b018a33ac2e285c9101233bc1b785e703961ff432b8649030221bc41389430ee61dc438887170e6e31ac38785610526)) (q (ReplayFast.packedGroup 6 0x1f663ff87d88edf200c3b740cd839e0332064c1cf019104e60e68138826b073409a4137839a04da3e0c8010f811f0e40087c2916b2464485487d923221f2411c8b51045229e45a88a690b722d442d4839916a20e242cc90d10b120de48688369207251c48148d5928e2352435c92310d520f649c883c906b254c41a464192361902484c9150c8123fe4898640917f244432048bd921e19021e0c8bf0781203e45e83c0800f203c00348239046001a409c813000d06ae0e481aa8197073c06541ad839206b223fc61508fd131e40384c681b7075c06d42a7839e0a9a2fdc8050bf50ee605e83b882fb16140be417f864a05fa47ec8092535168e2d18cdc81bf075c06f40d983ae036206ec1d701b9064e0e98192838b07440e246f9901a1be23e8c8090fa11fee40387fa8f03202c3c041bf83a206fa0e1c1d103851fe640387f88fef201c3fb47f5900e1fd23e7c8090f9d1f3640487cc8f9720243e547c990121f2224ac1d70929219605e886491db0dfc476488d928e2232460c3c10c822b0c46048b7916e0f02461c3c11186230247cc4fd11e3164427646f3889a12ee94184ee896b14cc2cd84b5000a498a25ac5330b364892130c4bb0c8e12d212dc25b078e0982283c0650a0d088e3ef80bd101a202c34c82230de523ae0cb8b4a91cb030c2d184be913b25b444e48db88ea090a46cc0eb09d5068e05e880b100e195c32481a290231c2433340c38186202c403881091af1e544ac88e49037206c00348c58176029a45cd215113d1d8e05e880b100e195c32483d907960bf42af8762915708340fb4871817a49aa42ec59f09d9211605e880b100e1d743ad82c70a4e1ac23fec33b03f515be4868844846b14ec20641a38e0e484c3ae412796ba025c4df40c39016201c0618ce100b1030e39c873f190502f633d8127018619e405e40c390ba198c3308809100e0f4c1e587a90f4e171c1a740bd818619d443786490cb6024c25c83dd0796095c42e86611012201c1ec83d306a202f4463884b1892311c61587870cee3a8417f88c4817b0f4c1e58351018619d443786490cb6024c25c83dd04ae02f446b8c2a824f19e442e80c30126198c3308809100e196c3248675097208d446381270b8e1e9a093c0c301260f741e5825710de212c33b8e370c92196c06180930972202c62287fd07b20f2c39b88c5117221c4182856f188604041488127183a068c51e4235818619d443786490cb6024c25c83dd0796095c3318809100e0f4c11a88ab06aa19dc14e82c711ae31246238c2b0ade1e1c75048d78186383c2478e288adf20244038c49188e30ac43887871bf61ac4733423590ba19842b782351bc515be06186751096192432d8093097219dc714856f1c6d205e40b800691972d8404b89c0918f171422f48c5984222e6405880718921cec62248ab90ba198c3308809100e170c3d348a3881a1d044678879924624ea43ac92312ad217633c885c90e3202c4038c490e72311242ec67b10b920464088cd890c70264050899e909b399c4268ea090bb19dc431484b90ba212c72f48639c6e195c324855d0186024c1ee83cb04ae19d44378863097e0b1c324865b0186024c25c86630cc220344058809100e310c6258c51189e313435c8df11cbe39f40fd848b110e39b4486845f11f2164427384fd0e2a1cb474a486f9bc6092c71448639c3614cc707485f8f6a033a42ec48d091e3962427c9bf012a2d72426c5331d0d212e2458e6c8e7b1cf4206484792722482420d239089920ce2ce921a9063033c417c6a900a920b63ea879490531684226481f83f62076003881f110d1cf646685e58faa24e449086c4818717946b2867b0cf2201c331866110121e9c1ee83cb07b20f4c8998c890b9238543d4834d0cb61924707873d0cfa096471484b109120074061473d900e198c330880907ba0f2c1ec83d3226632243d385c90cea1cf2408cc7f0e76335a3a8c5350f8917963a886751aca008433b867b1c5238ec71b87d51c1e201c1ee83d907a60f2c12c91330dce20a441682c70bca386c299881c8bcb0f4c1e5881106aa1792416c05905ba00746c648298cae1924413c01d0ac9207602a8c510e861af449e88d10819206648688f909dd204633185c509f51f1620687bf800e232c4a988128eb3254c56847519aca19d433d86770ea1030e6c6880d07ba0f641e983cb235e030c1698059190230823a8c6790e791b9e71b83dd07960f641e991330dce46ba39ece3707ba0f2c1ec83d3226638a470a865b0cae192470784b1091200746c68565060a0b7429d8c7e8e431f5436246f18a760b5c63f44bf9016201c25f86f10e761ce461146f1900e202c25f80590e7a3142377c8df0d8a1ba64a9891e8d6349c40fd468d9d363a143f78e508bcb198c1ec83cb053a007418245e38a4e10322efc78b0f12033a2eec6b9137a025c5a745a5980a1e1c60945a38d7e1af402a4577936e2724050899a8ae7025c04c8b4c8adf36bc70a88070ca2192471d85d10b421f5466d4569834a20344048ccb0d72303c3578ccc8a6332fc60386af197914262d389c68a0f03840cb80ab000e48dc420450583960c5c09c4503807609a4038852a89931c8433343b7900a0eda06dc27b01b5131e30b87fa897f309462b8c4c8287013c0a1449589c20a0c06e447f899e29d2236c4d70bd6) (q (ReplayFast.packedGroup 6 0x22ec1a88cb90d7232ac22886ab194d030e04680cf0faa1f7c06141a38b462a42061c66d1bb1015602c80bd0346199c35b880707ba0f4c149885f10de0cf402a80cf018608fc3578222852702f40d18667117619a490b833d1c61068e33480bd1016201c0d1875b05250ef6229866685271adc0468059017a201c1ee83d310de015406780c30d5e1b9c333823f0447114c60a41a3834619ac418808d0cae19243ea868d1ca2138c149855c834738c440580bd100e1d7411183bd10fe068a111c80b017a201c3ae82fb004e195c324855f0fde088a0d3c0590d4638a2046ce93034e104c7338e93017a203440583dd07b20f4c1e58697083a19ac3368e551bb61fbc19e84bf1d0e392c443808d11a22134205456988ea1b5a25fc80b101a02f434c820d0fbe0cf46fd81f9058e21945454417841a07b2209ce930cd62a3a11bc611072e08da1dcc7a502d50da6559810513c9081e2e3816c83532a845a1814f1675069e3348e9c834b20c471140c395a20692046c0bd101620240d340599c2a02f4406880b07ba0f641e983cb00b2030c7078e232266007c34c87df0352105c6b281ff047e122c1dc856915820232061c0bd101a202c0138025018627d410340c3817a203440589f5017a2034405869900b2009c6fb83d90796009418280211abe385440688070352030c1b4848d070a37c202cce15017a203440588070cb619440f886990d2e1d8c01280210526104c20a841706d211f4103838500b235f47478e97104a092c2468c4080b30f641e581f1040e0c144068807070a19240e280c3097e23946cd8d7505ba01644274763901a02f44058697083a1a6410681f11c1e212c00e8d8d119638dc3b182071162149c1638202919714ec16e82029097383c405880d017a1a640f883691aca0ee4425473996662fac04b89a680b3016440588cb0e7238da586c0e305a60a2a103c0bd1016201c1ec83cb0ebe081c3ad4b0b996a052c58d4b078b3a13b2582c187011d2a46067880d10122a446234af1830e03f2568c0550d5a033a565c19700ca0584959811a9593171422e4ac796da2d5c08489f690bf38ec437885f1c612b0e23a845a9583196c328847d08c202f4406880b05261a5c7078abf883a224a2b4c65b0ca20f741e98241090234f423385691c512a763de88c09127122c93a83648347068c44948b1817a202c40388b095370b5435848939016202437d872d09fa02f470d88931c052a66075925a94a70834529486f90de38a2370c0bd101a201c1ee83cb04b2095c25586e0952f065c0554a95849607da549c5d3117d2a4635c8c52951f0a4c72a4a8b9bf63a8416a8e4a9247113c2e5407d80be01f2438c05f124521be71d87d51c6d1b9e71b87d50fbe1b9a425c84b10de21c241cc83911a525c62b58970877f073c48488ff10561b7406583bf02712a260c9837b01f52a1e2fa837503252a0e2f485d089231c2c2484a8186fe090253fc2770df129ee2c2857d083529e638485c709f129de3df840894eb107434d4a738ece1d0245cc8b9051529c631084b094af03ac52b4a6f8f82174c31b4a1d858e2872535c51907fd29a62e3826a916b1a5439848b3916a22ca533c6a124bd29962e38a2094c70b5c071828e94c3206c435815c94bf0b0c0f64a5b86f209cc1f04a599a92351c1f04a5785aa0a2a52ac27d0df1294e14f81ec94a321e44424a4f8f7a17644604a4d81ca14dc16e811a949714cc20542c985921f72524c4fd09d9036e26d80da8f3b0a6c3ce8732948f10741fe4a458a2e13e2521c00d1d95290691e881a947f1c2427c84f70a8616e251dc0e1104528e63d887a7146f0ddc3e8491986fa1f42191c3230f010c1e245891886070c1c1e28302923324642044a338cd23ff2516c51707f928ae21583fa9453145427c4a278a2e0ffa512c5910a4e2882196c32d0f0116e62d685b90cbd288e28b84f694431c2427d4a1f81a2022250ec29f0515286e244862f240d286626c86f8942f134c37c4a13889a284694184ec941f19ec1e383d504a2087c506c30104152816350896a93fb0cc448949fb82da074c0c6865e925b167449649f98f021a624f8c2db09d527be33590d08f5b10f41fe442d885a0ff23d5c7ad0cca1eaa4f6c4cf07f51016244840493b702b408e81c493af0b740fd49d3a55e046a4e8c18702d5273643e83c0938f19ac7c749c38a460ff24e0c669214926f61fe83fb0afa17c432f49b78d361a5c196896d8b021e024b1c01300163b724b0c2a30515257e20e895d89fa0ff248ec6a11239139e27e84e692b3122c911844892af0fec1ff841d09fa102c71e88d892a72084452828a928f0d144a347e98dfa1a843d887af0fd21f1c1f0494f89b603724a3c34b07c1250e2c780fa9277250c2e987c0927311ec1ff49378746071203ec0bb00f924c675d800d1fe124be1638382925b1134941890a92530e043e849238176002440b883d00f924861b98240923f245c4b9491b8e160d3414d49198892245620e846107f51d663ac88129227061c0b849118516214c08b490f88ce1122486c8a711cd242e2ce92048d7f122c20645038996140a2eec6bf0bb903fe0e680fe9137226c5334763877a1d8a282c5750a09050e19581428847200421144c5839613123b9c8030ee51dc640187708303072c0c047db8ffe1f6a3eec7ff0fb9) (ReplayFast.packedGroup 6 0x2ec60758308925b01a44964baf80ce12342268ba711be00bc93680a6907f1234125883e975b000c0cb811097571174267845e975317ac2404ba7891a2102450c8a111ea0a34276829f09fa03f2312c6250fed2e9646385c51747199427d4b9985360c7414e4b3788ea116251cc6a5147121961cc81ef10ca07b2406c42907f916e626787090b721c24510880d09f12a4628583fc8a8f143c2a384f480db1644329864b166e138c03685cd0b962a440e981d1054a2e625d0c67908561a6a5cccdff03a600746c581d102d60cc400f80211bc22de47064b8b843a1a6a5c1c65d0ca611f45c14a91968601b60eb81d300da113c045817b003a2a440368485166e00142c892630a6a362a548ce0d00da113c22a8a9102f62e0e0eb81d3011501b603681d703a6114c3518b7b011605ea5bdc1d703a20f6c1e480b7003e09625aec537061501b65c18b5d00d92d8e09880250ab901b659b81d703a216440bd8021002a02dc122801f00d905ee5bd8d3a80db00745b18b8b07920f5c18284e30cb2192c2ae800502f613bc479921524122e646fa8d531b4201b40fd4b9983ae07542058b991a0200f401f89809733075c4eb8d351a1201b401e89be96c70f241eb830509c61964325855d03ae074c6a28e631b22379c29b82dd16c505ee27186590c9615740028b991cc636446f3853702f52e661e483d7060a075c0028b8b09de23cc90a92af241207dc69a8d851a1201b420589bf0076045a5c5c5330a6a36825c1c6771706199a5c2c66f0cd63a2a5c1cb370e0e194c32584e30e06173c5bec1d303a20f441e4884496f7017c6b1406d83ae07440e981d500d92de629a82d3061501b61b4806d16412dde73f86691ced2d8e4df806d15d92d866db84211a092cde59b8e190b8a36b40308d3b16bb075c0e98b5383ce2d3e703866b1c3d2cde59b8b439c26019c6b14b3b8cda39da59bcb371673384c0348dac966f07440e9816b166e081c70c4b37803a008400a801f0c96075c0e983d10ca60f6c1e485cb06a21c3443680890d1a2ce411f8e1f0cd22cdc7164b399a1e0f241ed83d707a244cc7068d8b0cb2192c0eb81d51c6a0c142b2853b05ba0a6452e89bf02fe00e45e34b37856a2cce3ba872e90db34ec0318e12830306040d5887710d92cc636e8634965f0dbc3e04b2d8eea1a72594c70105312c9e520828e96470acc0f64b21933e04144c04b1f9bd20b746c94b1d89161f12588c31d03d9159e13884cd08d50f9618d857b026e0f9406545638ace19142b14ad3812a0e4c0d6476f86361dba568c62503892b063868ad1053a45fc1ce81c30a9e2b02568c70d074604b40e18ac18c3213ea42ec0e910b92a4e11c823b03492a46252845a951f1a8c255845a951714d42754a3f947e2a16542848d091e4682542d1ad0916469a537c3ab0c4a070a52dc5ed0f9d28fe7dc8fb309123ed251ac21d065207b2509c7ab0f621bf43e849fb86b2186c1fe857d052527d61ff845d07f6161430a85e909a20a4a43fc61310fd27962cd8a12937b2a4c3e049ad83de0c940f54229845207b24d3c57d0ac925c615e818e928f07ac1bc81ec91cb08740f548cb899e12da45dc6210ff122c62cd86f2915f170c510487f8afe0db243ec48d089921be23984290525219618f885e825b0e8c096861f038920fe226883f0155217e13c83730349213e10e867b0d3918a60e981d50c5121161a8816a8e73075c4e781d1133e02844dd8845020a049c04e80e502020f5c0e983c903aa0c140fe87390066206c64984eb09fa03da426c1d303aa03da425c29102d521160eb81d103aa2a144c08097140120c638684f6905f187c0df48258236103442d88d2901b15f4405c61b0525202633e87e10eb5201e2e1845c8fdf1c2c14d47e985a6038c40e81f88fbf1d3419147638afa13c42b047238d4219d44b546e78c6618ec31e8787071a29ba2aac5550e0a13da18ac3150e2e1dba370c61d074a1d5c3fb468d87021f3a343c68700e601dc4d6468795a601d44c542838506037a32fc6cb0df1196e37c87cf0d0e1a8432bc96b0fa1063e0c780f48ca31c8c1be86670d421f3a324c7030f1d177e327864d0c86007c01385650abe1c142dc85a30bde17d427c45b98bd617c427c45a3811e022c13d80dc897f19340c8846d8a2a104e07e80f7064e082202ac05514b50f8602a87e887bb01544de43d980aa27ea1e9c055147d0f2e02a85b8875f01544a3436d80aa11b21acc05506d90d5e02a8a348527015432f41a580aa0f8205ec35707860d6202cc73f0d89015602a8e2300b21bf49144059817a016402a86a51012201c1e983cb0f4e1ea42e4834e817b016402a86a5017a483202ace230cda016402a8665101a201c05e81a50dc61b843ef8dc6834b0a4c0d2433d8b22121422f42939c46015443786fb2451088e43e88ae834f2c2c5cf41a3829a2c0a02ac0551c4502366188c330f0a30ba02ac0550119033e1d7823e818725c4235408d834e02f43334055817a199c046805501861e1441740c3811a01542ef86b7017a20344058809100e0f4c1e580cf10de1d7406186bb19720d44148872f2451030e35b80cf10de02f4406880b07ba0f2c06182590346121434b80bd100e202c3ad86b707ba0f641e983cb04b244cc0d18845081e383a061c0c3019e023402a85df00b2203440483d30796)))) (q (q (ReplayFast.packedGroup 6 0xf4432981370b260ec4186831b06262d7c5ce8b550d222e6c266874b0172110c39b874d172e18243ed8973122e17f43bcc7270fa1110e0e881d302961d2c05c81d7134213341b08659038e110c19185fd173e1eac3888e9f0f8225944b3856b122e1f5c2b3474b8cb2192c1e4874b17720c8a2c9c0cf0296074404681d30b260e241c3838d169a2d7c05c81fd0c1a2e6c36e8b9f0e261b543bc87898c960f5c1e487f705fe1c2c3d747798fc21aa63548e908e270f6c1e482588dbb0f4432987cf0cbf093c3e8460d8cba0f6c36886f88b27033c0a5813703ae07444d0808d038e074c1e8865d0ca60f6c2c9826504e22d345cd865f0df21a4c35b86d30da22e045c780b91426132c30687cf0fba17f448f4593819e052c09b81d703a226841b085a5038e18d436e853f1702164c34a8b9c8b331f045cf4593819e052c0e885a503ae26840e3813706c218d436e853f17021a4c5cd88c312d225341e886530b261f4438887728b27033c1b0814b011a07440e983d107b617f45cf84230f821c5c3578b55258206a229fc03b027104de0e8880510062e6c3488b9c819f074c1e8865303aa04dc58d87d1019e0d7e393872501f109a601c826d166204e2067c1d3026e2c6c2d28b19063615ec0e98b191006194c1e887cf0fa21bf438881d1156a0e2c0eb8991038e19741ed87230ee61be44a68b1704e2230c1af835d15ae2b9c12787b10cc2033a127c64b07921e641008bb8826f07440e98ab50716075c4c885a50cba1ecc1b1813716320c6c2bd853f0f56093c134826504e22b5c5718b170da22952127c7b30f5615ec18d880103a6075c4c881d1156a192c0e383c9118622dc4a68935113a1dc439b87fb0d6e1e2c94a8b170d9e1b445898ae3012e093a29fc1d303a2023432583c91d2214fc3fb80b903a2074c55a86111002075c4c881c70b262c5c13884cd118623044a687bb0ee5164e0e881d3156a184440081d71322071c32e83db0df21adc3ee896f12e625d457588c30ee609943dd8ae3122e1b4c2618b128a7f20040e981d7132202340e881c70cba1cdc3b88941129a4b54461826904ca09c456b8ae3162e295436886b70fb202e209bc7b30b4a04dc3d5808d03a6075c4c881d1156a0cdc691803b00722c2434a8acc866f005400b8d7f032e36920d3c05d0072348a09bc7b30cb2192c1eb83c9026e1fec3fb87810d421bf43d7413783a2074c55a85a503aa1d2c3a48aef0262031e0828d8a811b192c0e881d3079207543c1808d0fee069c3a587490262031c09b85a5066e052c58a8aef021e362a19bc1d103aa04c45af8b970212362a09bc1d103aa04c432983d10f061f3c5b78cb5195e31bc0878d970f6a1dd46ce40c78f06192c1e487f70e6e1fe432983d10f9e07440e381d50b26167c2cc83370c16068c40080c7029a1c4c5638b6d0ae223fc481853e818f20040e881d50262075c0e381d3155226245748afb020a0c341c785710a7e365c48387790f72104445b88bd018e04da19bc1d103a61e220d3c08d0ca60f443c187cf03a2074c0d383370f13055c0a7878915750cde3c1864b07921fdc39b87f903ae074c3ab83370e2605344c484cd09862bfc3678af6866f0cdc30547b783ae07444cb827116e11d5e0e881d316e6053458041a383a2074c0d1471383ae07444cb84cd09862dc43678b688c1707440e981d513ba05344fb43378b32164c19ac1c7077d069e3c1864b079202343fb87370ff2194c1e887cf03a2074c0d38339066a0cdc389860b1632052c5ce460b8b4a1cdc0eb81c703a6200c18d857b0ee225044a4894d115a15ac46187b7077e203c0a5860f0c16066c4c88b13162a0b7c13286df0eae2b62407c6b703ae07444d0856704ca2e6c3688b4c8f6f1adc0eb81d10f16052c4d0856709862e6c3678b8e8f171adc0eb81d31322159c2618b170d9e2c4a389c65307a21e0c3e781d103a617f458d87b71c3d17f60a585e7173d16960e881d303aa280c0a589e6877f200c18d857b0bf9069e35b81d703a2071c0e981d516de271465a8afd14da32cc40085e7063615ec3b88949129615ac2b38cb10d9e32a430784c3122d023632983d10f061f3c0eb81d103a619740ea80b90ffe069c4148b6f138a32d457e8a6d0c22179c3c5871304d209c413682650b4a32c45eb808d14aa1a4434986d31966327c654857b0076132c04b83be8e27074c57e865307a21e0c3e78cb50bce0dbc0e88b6f0c220e5c0ea8a6d03ae27143ff81c7101e230c4a688d719621c4c659868f193e132c2bc88c08e27194c1e887830f9e32d40ea8a6d0af61c4c3b948d7838e230c49a81d70ace2712407c1d116de18440ea8a6d03ae27143ff81c7062e0c6c5eb8cb30d2232c4266869508d6327c4998579122d1e2e32983d10f061f3c0e881d30172069c4148afd196a0dbc5b78611072e075c4e287ff0cba0f6c35b86f919621aec13884cd011a075453681d7138a07445b781c707b60f2412c825d01261e2c63781fd17ae00e418b80cb819620ac407478b820a0c344e681ac834f07440e9878b0f0e069a414c1d103a61e140d1c1a316e918be03483390b4220a43ea88d6880b12241fe83ff083a1184317840484bf0ea436d825f0d0a1fea5dfc34105352ef6309855e977717bc0c94bb98fee1c8c3fd4bb784f6037a5dac5890a492ece03280e71045) (q (ReplayFast.packedGroup 6 0x1a3c5958b65062e14fa07fc0cb03a2074c0678aa90bb6075c4cb860b011a19641eb83d10cba194c376827101fe1c443e88781034619dc21186ad0d5e2d9c0d4813716d6015c5a88313128a14fc03580c116c9015e0e881d315520dbc0bc806b00ad05e61e8865d0ca60f6c121848303ca0fdc34d413783a2075c4cb81d315520f441ed871d098a2d44035824303b207945958039062e085207fc1d103a62aa41e8865303aa2cbc5ba835f0fa1033e06581d307a2194c0ea80cf0fa203fc1af875681ff074c065814d026e18140e880ff01721ffc32983d1019e1f4438887cf14261a94305831b0af619843b381d703a6262457f84cd038e197432986970ee6252c48b85d70baa2bd490e8af8819f075c0e980cb029a262409b8aff099a09c40e880ff01721ffc06786050c1602340e381a30f56176474881790eae0c6c2bd88c1122e1ef44a5877282f3075c0e98989066e348c01d803915e61a5456240c381861f7209bc1d103a603fc05c87ff019e075c065814d13121814305808d0cba0f6c0ea86f90d6e04d43ee81a30f5625bc4b989750bb23a4457581370eae1a4434781a7158904de0eb81d31312071c18d857b0ee6245c3de84c311862bdc13286d315b503fe06781d703a6032c0a689890c0a023432c83d703a2071c32e83db01fe2bfc37c860d0d9a1b3c363813515b62bdc05b81790346099404a84c31ae235fc40087e10e4635ec3c08d770eae1da43b58a9c81ff074c065814d0c16023432c864b07ae07441e481d5026e03fc3ab874b061e2ba409881051b4a1f8413440ff8d6e075c0e9814d1312133413888050c0a182c0e3857b01fe074c2ec8135160504de065814d03a604dc56d80cf03ae2624302860b0c960f4432983c90ff61fe40cc87370eae15ec0cd85d916061f443cc871102f21dbc3a9875512822bec5748877021e2b4a09bc0cf019618140a6860b0c96074c1e8865307b60f2409b87fb0ff21cdc0cc87570af6066c2ec8b030fa21e6438881790ede1d4c12f875512822bec0498ae910ee043c0d6419b8196182c0eb81d3029a262426686050669066632583c90ff6075c0e9814d1312133413888050c0a182c0e881c707a2194c0ea874b061e2ba40988afb020a0c346cb85710eea1f446ce8a4f034504de0eb81d3029a262426688050c0a182c0e386b70daa1b6c36f8af7012e05e409b87570e960c3c5748afb020a15c414441378af604da0bcc1d307a2194c2ec85d516062be426487d0826f075c0e98989099a09c440281c701ff245c499846a819f075c0e980cb029a26240a881550c1602340e883b3072e06740cc8393071e02e456d8ae90c1a1d2c57f8757099a0f9401c802d10422b1444386dd03fa07d43898df90daa1f843c440cb83a2074c0658b6f01fe32c40678397072602e43068c2e819f074c0658afd03a22dbc32e83db01fe32c437c813516160dbc2f386b703aa29b40678cb30af60c6c09b81d7138a02340e38179017218443ee897312ea245c46184c304ca32a43698c2e82f319741ed86f903ae27140e88b6f038e18343678c2f1952099430784c3118105de49d8772826b0f4432987cf0e461f4207fc1d5019629b40678cb30af60c6c09b81d315fa075c4e281d116de071c1e8865307b609c426680ff16161f3c3e88179026a0d9c1b5817718be3014295803925822f5a0bcc1d116de074c1cb824f017104d60cd84cd04e223041e0817908d223dc15381970269066e138819a81ff09c42bd831b06de03fc0cdc1a103360f0447b813481ff0dbc2f384cd04e215ec18d88c1033203fa067c1370196075453681d315fa075c4e281d116de023432c83d7038e0f4432983b1019e0c5c186831317ae31bc62f86910e9632c405c84cd0c220d843e887810d2a2c2c39b8c9f0bce15e411b436183aa29b40e98afd03a22dbc0e387110e521c9c6568b0b0bc215d44de4137819607445b7808d03a60f4432e865307b620143ff880119ee32c405c8b0b0f321be43668656819f032c22183b1019e075453681d315fa075c4e281d116de02340e383d10ca60f6c1e086370c6a11a447b826d0ba6223464f836117ae00e42828cad026e1f44585868f0bce108c10a8cb103b2133435780cd180a01ac12143618196110c1d880cf06c1110e0e88b6f03a60e5c1c780b90e9631ba1d8c1d301962bf40e88b6f07a2194c1b3836f18be1de4585436183aa29b40eb89c5038e0f041368695193d09b647b85790a7d04de38887251616179c3e040cf83ae2714136827117ae1a4465840cb811a075c0e881c703a61694067814b06c22684065862b0c7618cc2ba85710af215ec5ca8b9717022e7409b830f01720ec422188c304da09c459a86931735110e0e883170d2a2cd21d8c65907ae07444ba89690fb61cdc3c087110e4a1662187c6590c960f5c1e4874904d32ee43c0413783a2074c1c3838d16be1d2c05c40cb83a2033c0a581d713420d842d281c703a604dc59a803904da0c5c1d880b901962e6c40284cd04d20e1c5af874b173a14ac18b826d007207440e983d107b601ac03881a90272090c43081d9111e0c3a134c31704d1032e0eb81d11342071c32e83db0df21b3c3068b8f016e2d342618573071233cc06543b18b4a0c5c0eb81d1029626841b081c70ffe0e34134413783a2033c0a581d71342169404681c703a6) (ReplayFast.packedGroup 6 0x2e41c680c2819f00e435b80c903a6032c02b815703ae07440a7898301822adc2668805038e0f4432981350cea159c49989170bb2175455d8ab10f9e1f443cc84c88073192c1e480cf0cc200e407f82010ff503fe01c8711019e198406481d30196015c0ab81d703a2053c4c180c1156e1334138880503aa275404681c707a2194c05c8a13071a1f3c55d85d906c61f044b389690cf619e448b88c31bf239942b88579062e0c341014039819e03240e980cb00ae055c0eb81d1029e260c0608ab7099a09c440281d513aa023432c83d707a2194c3e88039157602e42ec8363071a03fc2bd86770f022ae2067c0c903a6032c02b815703ae07440a7898301822adc2668271100a07544ea808d0cb20f5c1e8865d0ca6033c3e88abb0bb20d8c01c80b90f560e347488e990d5a1ae45568aaf01fe15d42b885790af62ac45598aab15720fdc3c0874508fa114433340ff83a207540e989d50cb2071c45e88c125aa0c3418d87db154e2ae439b83228073074c065805702ae07440a780ff154a194c1e887d115760d8c2ec80c903ae260c0608ab7099a09c440281d513aa023432581c70cba0f6c1e487fb0ff204d438187af117e242435285d310561f0c35686af155a06a4240823f00d607940668039153d03fe02b81d10196055c0a781d30ca60f443e88abb06c6176406481d71306030455b84cd04e220140ea89d50c96071c1e4831301fe1fec39b813511fe23045758387062a2a9c3a58ab8826b074c0e881d513aa15c42bd8ab3061e2ae207fc0cb00ae055c0e881d3029e194c1e887d11576030455b808d0f561aa2067c0c903a6032c02b815703ae07440a7898301822adc2668271100a07544ea808d038e1c440678abb0bb20d8c3e08967122e15d42b8857b15622acc55c8729061e2a9405c83130dcd033e38880c903a6032c02b815703ae07440a7898301822adc266880503aa27540e380cf0e4e1cac55c8ab1063615ec2ea8390819f194c1e887cf0192074c065805702ae075c0e8814f1306030455b8271100a07544ea808d038e19741ed83c9154a0d7418980cf0172284c1c686a50782230c23489750fba1aec551825d01260a9c035848104822ab403a81a8819f194c1e887cf0dfa1e6433340c98196015c0ab81d303a2053c32583c90bfe180c2cb85950c022acc05c8aaf02ee074c0658057029e055c0e88601155e180c05c83d10ca61b64064836306ba2aec55286510fa1032602b80cb02ae053c0e881d30c0602e43008aaf0dbe2a8c1c486b703aa27542ff8ab3061e2ae418d81d71306030455b84cd04e2071c94a40c18196015c0a7815703a2074c32e83db0df20304301860101721b3c55740c18196015c0ab814f019203040e881d30cba0f6c37c813515760d8c2ec880103ae260c0ea89d5011a19641eb81c7122e19044b384110f821c440678aab007603fc55c86910f02017469187e10f5503fe0e881d503a6275418d8138819f03240e881d303ae260c0ea89d50d1e1a4c55c8a9f063600e409c40c983a207540e989d50af215ec555868f1571030602b81d10196055c0a781d30cba0f6c37c813515760d8c40086b703ae260c0ea89d5011a071c31684c309962abc55581370da61a3c05c8aa315720e34132831b0591015e065808d03ae07440e381d307a2197432983db0c16033c5548997033203fc3ab831b00ae18b426684c309962dc45b48b650df204dc369865b0d6e02e45a381a3072a09941b782c880af032c30580ff0eae15ec18d819903a2074c0678aa90bb6075c4cb81c700ae02e430186410822030429f818516ca00e43498b2a8183032c30580ff0eae15ec0e381d103a6033c55485db0332015c05c8603122e24cc4a5831b03ae265c5b887730cd217ea02bc0cb0c1603fc3ab81d103a6033c55485db0c96071c1e4805701821fec39b83be81830664065860b01fe1d5c2bd81d103a6033c55485db038e015c3208411102a245c4a5831b03ae265c0ce8b690336183409a8b470ee6068c13280990e2a14fc0648b6b01822d920cdc1d1019e1adc0cc80cb0c1603fc3ab857b03a62aa42ed81c700ae245c499819a833b1adc0cc80cb0c1603fc3ab857b03a2074c0678aa90bb6071c02b8917126604dc0cdcb710f6e11aa0c2c411027105e63a7866682ef1fec3fc87530e9e05dc352866682ef192c32e84b10aa239a202bc0cf03a2032c3008b69026e17fc5b6860b01fe1d5c2bd831b03ae265c32583d10cba194c1e480570ff61fe439b874f0ee2252c1368b65081e29c435282010fa21eba02bc0cf03a22dc4065860b01fe1d5c2bd831b03a62aa42ed81d7132e023435b8675026a159c0d1893312560dbc0c285d302ee108c38a87170d5a1abc5b58b5116ce015c0d441378cba0f6c36786f881ff06640e880cf0196074c09b817901fe17fc3018b6d061e02e20ccc1d1019e02340e983d10ca61ffc4008cf70172197c5ba417983a2033c0e980cb0c1615d42b8857916d62db45b2830f0172030434787b703a22dc409b81d7132e0f6c1e48695165600e418b80cd109211a44468933042611ac0f886b70d7609645a340c183a2075c4cb81d315521974329806b00e603045b3413783a2075c4cb84cd09962dc43478b6481ff032c0e881d3019e2aa42ed81d7132e182c0e38917117e19044b388912532104407f8b710d22))) (q (ReplayFast.packedGroup 6 0x131236fc06905b61b7a4cbc6a3026d264637d8b328da7004436949898cde443a4bac66b22c125ce37d87750e5925be33591a4830b1bec0c2496985ae2d724b3c6a30df125962cf859d23b5256e4438a94923f247c410495980ce017c7b3494d8cd625324a7c66f0ce6431a4a6c66f236d252e2ce922a929319ac8a1494584fe03724a0c61d0fe924ee6dd84ea926b1c0433349338cde3fa23cac6330f2924ae1068a74923f14dc42c9259149a05542774917801a3b52484c53705ae206c5d89279247a046c0ab8a62920f19ac85846ed8dda1b0a481c06511ff207492948e9a412494a46bc19704962d12461cfaf12d63eaa45fc2d524a522f63359184917714dc46c880b85a6202a459c66b225922b6335910c9157173401c48a18ce23c6a44ec00d1041223e33591768993167450884c8858319ac8c142718d4619948c190b105820b0c943877504e122361698b2690ef0ce48c3486f8cde41ea434c66b209d21863379022909319ac80f48478cd6402a1f2c66f201d0d4e1e4865307a20d4c1f2482b80ce2e9a414c88703f1205630e87f8900f1a84408480593ae201c52647db85a60b5c89a45a980ca065c402881a881f16a4459833e858319943e0840f0eea0b043ed872c901f167c19c816180ca065c0b0881a8fb71f3c52d87da881f1994330880f0eea103c3a5c74b0eb5203e3ba80c10d3a0a0450b480b91e623ec90488a703f220265298a56900f026c4114805a4f2046a401c87901911f7e2f885f50b451f76352845e8fb717dc22c47d980ce3e523ebc6fb0f811f0e35292bc8f831dd4398418d831a168a3dfc7750eb514f6385853c8f7b168422547bb8eea07bc398827184e21cba3dcc14f052616cc22c47b78d4a48323d3c2dd03f11d5e35287568f431a848b7479794e61cc23c5c6a510211e2645581ea8ef30b4c40f477385a6254a3b8c24b01551da63b4908e8edf01a48b8476b80d245b2257c81d1529127e257849f05251da603490768ec7172422e47578bbe16f42d885fa82c321ac0b045df88be177c22e43a18742095a3aac19710d11d4e16992528e9f0ce48b4474b8ec20e9445d472b85ae0322393c23310e11c96034859d2459132603484c88e27122c91247118c8a0712373c657051d1b7e29a890a819b065c05580a5048e033236ec4ef0236055c14746db8f7e182a280c501160d1a360cb868c8bc712142f146d98fc21ec232dc65b0ec91b5628084c48da7018441146cf8a021b363058e3d09891af679a801121511aee02f88228d73017c41046af90e607e2356d26d01491aa629d82d71049141e247824b0a0d1a3629d811a8cbf172422f465b8fa61b1219ec2d30679195e4e9889e867b046c93c92af119e23cc19e4651a4c213aa324c0651045190646988fb067918ee16a82028c6f14d4700860a8c6b1084204430b91e60c2c9578153023518b628e862c8c67229c4ad462d88760fe21d9c59d00d20eca315c5350819189629a92610989184616d84c48c1b167423f88fb09d1182e29a840a8c1314cc20646078c8619342af46038c2a2a0a300c0691f0d17f60c380f68bf7053c149849708b5179e00d85748bc3117c22d86130bd6173a2efc4a1029d175e044894f011d17561bc823e86f70b141bd80f68ba70c9c2c182088b4b074c0eb80888aeb0dec1bc8575079e0dec1bc80dd0111166607285978a6a498a2cac2f30415164e17a83828af74954275457988fa168a2bac08f09b60222208c3990349053e2388410829715d40a58aa5029e2d520a5c157029515d65728c5f029a2d422b9c0e7051915c622f8bab1015159e3f087a68a7f18640df436380320d8a295c3a7038914160ea81d301e9140e0b585d089c312cc30a861b06c113363e9875c8993167422544c581ca2a2a261c2f305310cf6902833d081912ee2f485f108b912ae1518b0c88ff01a451d44778546295a235c49908e2116a234c40d067a13ba19ac5c3066a16e422f4451a55e045a221c59d00d248ea211c3390b3e0c2a208c47705250f962e7803887c30ce42cf8a988783082424983bf8b06106a1d9c2db09d90c1e0338306876303ac45043ab80ce2c721cbc42710dd0e564fa845a87230384565438d80ce25621c4c03907c10e1e2bc850284db133c13642678dfe288a0fac26703e90dbe18f8b1080fb002403e43678d4219221b1c0230bbd030633b80c0817319dc05c43618e1a13ea1afc43915210cde3098762866b1a9440343238e0623a218dc7031011050e0ea8142834f0e7c0d3431587561892189c3ab15a10c3e2c087de85071384141430d8bee1a32164c70d05390a9e386829a8513164429384fa84e30e042f987ce84db13441fd4269891e092c3584265878e0f5417e425f8a76102a127c24b24a61b14423888284871c1c17a8298846f1c0439842138bda1f320fec27304ad07d635e846a8353006c23f41a78f42068e30b87f8834301a42ce8bb0833b292407b414b82962b9a0cdc535125906662998956830b1a1433341778f2e199a0b7c6ff148904de33e8182826b1c1430340ff89562402067c4ab08bd032e1ed83c904ae1a0412e40c98faa1d0a01cc1d103a605bc01c8dac818708b40f540c18eea1a5a05cc7750d31023625d844a80af14cc54d403983ae07440e9808d0196015c0ab814f1306030455b8271099a032401c86b7019e) (q (ReplayFast.packedGroup 6 0x1bfc27c41ff8eea1bec342801f040a07fc3ae80b90da20ea413b825c89ab08740f640b18116135405885a2900b15f42b845678d42159a3e0c5e90afa184c14947138e260ff23d9c9430e611e86031846508951e46336910c8edf0d441ce816c8ed71ca434e47698ce644123aac18702d91cae43f847306b2117a389c3ff10fe13e2319c47507f513fe8aa824b220913be02f88fe87e7092c8a243ed859623121f5c22d164509c63358eb8819f033c009800d04e20fb4337866b07d509c600d81438cd63bb2067c0e50552033c4e98887114a27da067c0cf12ea19bc1388142871719ac83b42718d4a1a8c07285370cd646048c3872b127e00844028fa682870aa435281d90cd609c48c24137816a05ca067c66f028604dc15480e5020207c431991650a6e0b0c0f6880b045a13bc0678028826f19bc154866b026e14dc25180e508be164440584ee826f460c09b91848307061c2eb414385520b4c142810109c607c40c1866f0c66459439b85370606158c16181ed117613f41f480fb18ea16340a1418380420aa4169813901ca1104337866b23020fcc929824b110e2214926885924b248f443c828b06ba460c0c185370e560e2a0c1c679030646121f9c2d301ca3eac33c820111863eb43ea85370e8624fc52283f2871703941c584ff09d5103e02f8f348717039408d84ef07161814207446991a623ec23444c981d2132236dc0670e25140607485008c2303ac30846cf80ce20fa32bc76b0ed1179e01085e6866b1a9419a46018d4a1e82261c70509851306033860083eb13040fa446b8d4611aa2efc33102e5107e20f85bf0bbd0efe2c683be8c67459c1009164886310c41b645fb864e0b12219c59102e5107e2ef85b30bf50fce169885b114e0fc608b8ab505150fbe2e48912861719ac769421584f20e041204159890611620a9c0651f2904e607586730cd619bc10a81530a6a04e44e986db07da06844528657225a47c429a81a101d61dbc37d877521ca213c20e86cd0c6e13f40ac830a82a719ac10a815301d60fcc1f884c922d9054e10a866b02a61dac1f780eb121247c20a9c153004e1b9c37d8153042a19ac8ea8a1d14e1054e373866b083e10cc54f815322190fbe07583b307de110a219c41f042a19ac54e81532245107e37382150cd6107c8b6843302021eca219c6330eea1bec33b82150ce645d450e90b91dea08b4219869c8c6703ac367441f8dce0854080841f0f66457220fc0eb0eaa259431991da87c319bc8b2421581d60f8420f82150db60fb40328657003e3eb210ac41f0cde19cc10a87c1001a0fcc00f880f1556009c3c886ed1d6d203e0138f0c8f83107c1f087c11556007c5588fad101e464a3e0c41f0cde009c8b243e18cd603ac20f83e10db6019400f8fa68dcf19bc160441f8cd6107c09c910c883f0854337866b0ce60f8420f800d07e63c7476989a10cf22a6c4b488bb154d107e1f0866f083e1b9c33c8a9f1546247a373d16702a6441a20fd18f152245921f0c2150cde19ac33b841f001a0fcc78e83e10f863c7a20fc6770cd603ac20f87c3230e1b3e2cf8632883f19dc33791650f8646444078a8a842b19bc20f822d03da00ac1618214883f19cc00d90aa87d726848f1433389ba2952154c673120d085653a91648273055c00680130a6a03ac16983eb110e22940fd81f9051e0a2c131833306220854448888b11ee377415486d50d9e23cc20f81388617490c3e041578a6a03ac1698157061605640aa86e682af0b4c29a80eb10362ec40ab888c956b0a7c09980fa956314dc16b842301d616a4555801f1f5d203e075880e955719ec5514aa79546006c7704a9b801a2a6a48fc1530a6e0b5c211911282a714dc075891f12122294531815302b24abc4799204953f2a7c8b9847f11ce1c948c24a9f8cf22a7c8c98aa38d4a25aa54fc0eb0b3e0ce40b080211f592a768ec847f11ce1c948f24a9b80363bca0a9c0eb149a054c4844a9181d614dc16b85a9151700847d54a7580363bc24b4c0eb0b3e0ce442e896911f6229c14782d314e7006c76f4a1d8eea01a433b80eb113a06841d988a50a4e13f43b08a1d0f8129c600c8f0a9343436c5088f0a8f671dd4381867701d60a140d083b30a4e13f456787610f821f9418e82fc8c670f8427e86328f23268487047558df6167403480eb0eaa13f43e0829f0ee644ac319c3390c651d5607583b2899b1dd418d43e18eea1bec19c859f0cee03ac42e83e111ea23ec14f8955114e264414787b3058e13343c846ed8672167c07580650ea918ce37d87c112e60a7c3d9828d0c661e4a228c6ed08a129b629990b6949f04cc0984a49919e234c91e927314ae0a1c6e4492b89d638f42054451a42a4824204892b03ed04e609c84508ec71a943b1465f8d4a197a522c4fd11751b6e1f685350db627c20abd27902ae046a32bc53505ae2424185815902aa195c531430b8a6a0c2c9024a3b8cee4af22bdc5330af613ac47988fb2412229c1438a56819f16440674a238e8210743b3869c942308b452f49f785a60a2c1478287853e0a1c92e81ec8af714cc2bd8dc893eb018c7aa49dd8392073408849c589b227122cbc59b0912165a4e9c8d124b2182c1f484c4900b216c9398804939b1a744e2c2810df10fb61f983ed0d991b6e1f486da93430b0c3598f0e87d7234492c860b07d6) (ReplayFast.packedGroup 6 0x197425883d703ae0f440ea8e131c4e44cc7068d6311b61f2c1258893002e28f44dc803b1a1d031e40686290f4612dc4228709123a031c71344b78c960f4432983c9096d1e8e4068629018e1e8c71348f7984226cc04b8b448f471fec45586a10cfe199c3d1880a9157192c1e8865307920d442e58038908b192c1e88653079222aa405c3d107b609023fdc1d103a60f441e482071089031e06380211ac512de1aa85d10071031e40686290a06192c32e86b7012612dc06386830e061fec2a883b98cce192c0e881d307a2194c1ed824110160ee42e647fb8d06106c1e883db08562e0c12040c78cba1adc0128a55018d140e32581d103a60f4432983c906a2140c01c45dd8c96194c2e6834d0b95031e1e4864b0d6e1fec477865d012612dc1ed825907ae07440ea83050bba28f45a580c7184123be1eb83d107b60f2447745dd87ae0f2418281d703a212342ee8e71163e309a477c24b2265236e244848d1ad5230e27880f691570d3c45548bb87a20f6c46d4867891e10320b0c0e102c1217e14f85048acf1c0c2b344198c96197420c867d09712156325865d0cf219d425c450983ae07442844829845a01723b9c629069d169e07187728a13169c28489b501422662284c1d703a21422406c3d107b608fa3f7c591066200e23d1c7ef0c9607440e983d10ca60f2440587a30e120d4428147a38c9607440e986530b9a172c3d1816a9017196432581d107a219741e4803907b20d3a3f7c6590c9607441e8865d0ca60f24385870d0b9600e41ec83548f9738341eb81d107a20f6c1e481d51c4e44cc6b18d8b091a092c1c68a3d020e2d2a3c3c34f00711e1609f851f01ed1c5e38a8939101a0a4a38ac51d0a420a4a370c707053118ee92c84c48557086415581ec846f148c11b462d83da217c0f745f38b2209aa2d6c61706c1165634285948a271f2c3e885ad0be6224207cc7cb14b603e43e744c78ff6131c30e83608723160c2c484f6861f09fc06f42f183ca1cca171c3430fdd086e37f87328427198c34e40838106202a102c6b91051071e13c8a80832303cc4ea41698ce238aa03cc0790259058e00d8e0a82bf14dc275415d8ce6370206ac95d098901e603c8e1701ca0b1c4ee9279255e233c47980d51c56006c70586d5022b1314305895f1c09035616380791c2e03944ee92af113e035414f82b7051637f206ac0791c2e0394163815f1c3a19b46e0407980f237f408a80d502ba058c6e082a31c561bfc28d84f700320c0c2a887b282c70b1c03c8dfd022a05746c480e302bf07b4106821b1bbe4a2c4ee415d822a04ec07d85190a3638143378e2a81ab01e46fe80d501c604b206ac2c700f237f406a812d802e362208ac2c700f237f414f80171b12038c06ac1cd039218ea03cc2c7025a36ac03c82ad0562057c08a80d501e62eec44840d5839a072c0e381cf039227544bb83a3158203540d2411582c61c340e681cb039203c409d84f711223624293859101c20454959815c82bf36ac0e681cb039e072400a8ac102be230c4ea415f802a35841598dc10e1a07340e381cf039200ac07980ed032213dc44889790a4e184c06b8083052623dc31680e10b52004c7024079825a36ac38682c7054e0cc403c84f7112203ec2938591027600546c483911ac101e60968169054e0e6416385150a3638ac03c8361061e28dc1024079854e0cc46d58163039a072c0e4859102be219c95780151ac2084c17180f500f204ec5d68d8885c7143c0e681c7039e07241ba80ef06aa25e406b83ca80f30a9c19881cb039201e2109cdab0a3238140e481cb054e0cc400a8d611a722a1c008807981ea2a9409d807902c236220b4c015158104b63868169054e2efc48d890904d60d844488a291c560c3c3e68205002a04b2102c1cb039208140778aa515761c5c55c4205839a072496689f282d31c340e681c905620adc1488e2b02ce16ec2e382131c7205a410280f301da13dc4ff8a09061e1c545034205839a072c0e489d515522aec078878709ee1b8455e41698746005c00a81c482cf0a4444880f302e1058e0328119802a358207cc513040901e614f80f91a1a01e447b40f9853e071c01580f91b5603846c482f105c6370207cc70d101e0a9c0e681cb0392246c71c80f906c213dc0b381690a1e27541908123041103e648d870d177e203c153811909e2059c07c832111750466370870d039a0724135889114521f34287811910aa058c5018a090f0a282a42ac1cd0396279c4f4878513d5046619088ee80f303846d5880f058e0a9c0e681c912120d84293811910aa20f403c8d39002a061c096816c9213072c0e781c902ce05a407a88c38092260a03cc0050006072c0e78079046207bc70e82331b810bc614f880f058e000c0e681cf1b120bc46ef81df03f2221c41b8041118523de6c488c3802e3432208c31d0821214e074882085cb0b9415682988f67146c10286ff09ee1f5c30987b30ac91abe0f781eb053e0834357463b8516214c08842ed8a6618ea171c80f054e07b40f782e305da217a45dc58311dd22de21a869a84a317a430b8292843f094410f820a91231c3427c480589762012445c70705e61a143b2487f91be1ba439048598cea1baa41fc16b07460a72368c35d0da1203e3868298901717e40c946d1862222da13bc701056a0a64432829a840b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16442cc43ed832e29821dec0390c9607440e9865302d6173a1c7c3ed102d0dae21e89c2862f1974329848085bf0adc39942a58076362a12ec1d103a605aa12cc5c5115500d64cc803512f108f607280e11b71088e031890e8303202c6fa414d84b201120a3cd45001e374204cc81d03ed0256246894a807700ec04a802d0b4a34ea01dc01d1ac6005c04c8095005a00ec08083d703ae07440e983d107b60f240118257045e44cc6878dc3042202ec4d48985132626944d185db06d6053430282490301026601d81d103a605b41e8803b096200e204ac03b007207440e983d107920074281816d06aa1c2c352845f10aa199a01dc01d0a0600ec4228e070ce618a46e1403b83aa0744281803b0a4e009409882f51c3238d42998e0c807b1644184403b8a06008c01e85910cb2192c0e881d5012a0b1c0988b630ab600ec6f58099119e324c273884c8133379c6b182a510ce37ba01dc0171a1e075432c864b03a202541638b630262156c7068503004600f40ea86590c96074404a82c716c6005c098855b07b60f2412b8d630e0e00ec04c840a8077140c16381d50cb2192c0e88b630e0e00f41ed83c90046095c098855b002e08f439b806d1a7600ec04cc41d0ee6097201dc8cd0596232412688d3007604040eb81d3001202ec4118043008a0c5c0f980a3014e261c307838f028e06ac11182de812b140c011803d01320bd400b80951ac50a96351867d1a7d02561ed83c904ae08f438383d10cee07041de86a308aa0904152809511de3532152c1d703a223da12ec23d0e0e097420c84550ccd09761e883db0a12097433b83bd0482025211ec1d30cba168c22986771a7d026601e81d703a62d4c1ed850307a20264314823c83fb263c4d88077139502660ea86590c9607441528b62812b075c0e881d303fa15dc04a8bfb00e22b7204ac09501322e1a152c3db0792008c12b803d03ae07440e98017025e358c69d8d0f054a02ec431898f1362273c03b844f13950a960eb81d315c226ec0388bfe807b140c32581d103a6194c01e85cd054a172a223c6291ba5024627e884c807b384c012802d0a06008c036859107ae075c0e883d10cba0f6c1e481d51c1a44cc00e84e104ae358c2458091088e203446f8527242a48240988409058e005c0fc8d0f007a00fc4bf409183ae074c23081fd012234ea281c03b1bfd0bfe27881308077236c39c81d103a60754461801d0046204439c802510be005c46d828507ae0f2416382ff0aaa19dc382865d0cb210fc14283d703ae074c1e8865307b60f2428d85050f9a0b1433385030b8a114c4b3845504ae022c120803a8a070a1428148118e72009432e885f0cb2005c21f88db050a192c1eb81d703a2074c1e8865307b60f240ea85c30b8e03dc28d850509e20b14098802d058e008c00e87d108fa022417f82570966204401dc03b1212039c5b08db292131abc5c28de49187230c09848db850a0f441e48039069e22ae0e881d302d9217e39c884583a6075428c80f6901b122c35f9221088d1dce1fd845303811ce639c877316ed1f2e94780a68ee71dcc0e881d30f9605ac0b683310b222032408c65d07b60d9c37c480d909a13f442f8a988ff7122435a47a58d4a070239cc2850cb2192c0e881d50e721fec0e881d302d605b440687a50401203614285308ff71dcc3e5c2850ecd1dce14286590c9607440ea87398e722d8a3b3c67706a61f0c422474d85fe04c239cc3d70792008c17f46f194820a32343c7a512d514c65be83538c960d4a25bc67d0eba1b1c34b41fd83ae07440fe84b70a6201dc4ca80a1135514c60eb81d103a6261c0508982896f07440e98075012e01cc55041fd877201cc0fe43b983ae074c4d78077131909761eb83d107b60f2467c8d4508422cf201dc50903ae074c6928d710d0e14c2016c02d101a00ec093c3670c52140a01dc4b7007600b4342880d0032075c0e983d10cba0f6c1e486f104ba08743a08595024e140c1dc82410df2022c34c8b8b0e9a05f427b46f1803e00ea25bc0270075049e3828703115504260848c75020e2d62084c109020a2dfa016c03b003e2034314802c819714d429d8e82805b00ec011803b004e0f241eb83010a061964325865d07b612cc2b2876704ba032c35088111c1a362c5a1803b003200b471f8d111ace391c720848b0a76039439c802f0f8900b65a1880d007638d4071801903ae07440ea82d70a761bc425b8a5d137e049c409802d19f91d9e1e483d70602203401d8741843a19ec10544b7a42a22543a08767081610744274259906a204a063c1070f8900ee01d801d1bc2031c706880d03a2074c3e5825902d6362c3b986290ff509663e582590c96194c25b85cd11371a84384925e90170b4c72347cb84b207440e983d1079200e40b6834f096e1e8e3858a668ee70cc42c885dd1c322de46ff44b187921dca0fec1d103a62b7c04a8aae8077031c325865d09660f240fe83d703ae07440e983d107b6075470991331c1a358c245803b133a25fc405808b08c2224c1c68365083a149c08388df1b16482409882c703f2083401f805d1a1d00ee0e883d107b6075444d82410916075c0e981d501161184449838d06ca107401d88df1a1e482402e8017041a362c08481f884b3192c32e80c709622dec1ed81d703a60f44120808b08c20f6c1e482590c96) (ReplayFast.packedGroup 6 0xa4a03ac02d034901c6016806f08b6117c1fb87c1083501b6016806f00da032a037c42708de0fea036c7c108bd00f62cd808c807702145db403980ce122c53b402d969e074c0eb810f054a00b4072803906d22cec2234039969e21140bd402d805a0c5c01c82591c3205841528535007500b60938d63005a0da46a381811a8a0a9429a80e5007701b4037803d012100b60c08127007200ec32c864b07a20f6c01682590122157c2c8824100e101ce41188d3080d01c6038806d00de0a942738077012e01d408180c6805b2d3c01d86590c96197401684b309ce01cc04b8077108a157a03bc2a509ce01dc08381d703a607f20c0c40102c301c42c8809080ef075c0ea85db00ee1682093c03903a2074c0b6812700da01bc152859100e205841b485dd1c3214d45d88dfe82f70a9407280e31c8101d62ed8075096101ce0e984e1077201d40398ad482c3097401c4127854a00e4048859100e22a3c5bd848504b2049c29a8e18824f01c4152806d00de1f140728e1880e301c4036c06d012322ac01c407180e22d3c1528091024e03940b0412780de208c0934161908a396a093c071012223ec5a781d303aa21140ce8e5a812302440168b4f03ae074c32e86530856022424083fa819719e494b409180722d3c0e9852703a205b433c844e80e338340488b4f03a6075c0f3802102f601bc15280710072096470c4091819600e40e881d3024e1694436820703a6075407b84fd0042024472d412786d22d0c5a781d303aa03dc27e8523012239fc6b781270ce2111a093ce69169e07540e980f70a4603d414f806f054a0f5c1e882c51c82038c41589531cf60b5c0938e8282b720844528a62828f154453240cb969e211432586590ca6172c01c81d10cba0f64436884d09fa3864048c06f054a039416d84e880e303941844039969e01c432583d10ca60f241aa8039108a173a038c07102c20d4c6db82a5169e074c0eb814703ce0ef432c803b0c96159403788af047a36e4298881b083a324c06a407182c238d40b086590076192c1a98565028e01c445782a501c22d3c0e981d703ce0ef403783d703a20f441ed83c90122032c39c87c5110e121405b8245003e275c899409186a63832038c1610cb200ec32583530aca051c5a781d303ae079c1de84f300e2056c15280e100de192447d88451cb614dc04884ea82b70a940cb80e1169e074c0eb81e700de14ec0ad87590b520b340e881d7133e075450083d107b60e1c1208b4080e30a94279819701c22d3c0e981d7028e079c1de81610cb200ec32583530aca01bc0e88e631aa6056c42280cb0b52267c03980bb00e22e2468f8b41117618a400c818089e70a940708b4f03a6075c0a381e7077a1a940b086590076192c1a9856500de35ac6bd853b104622bc3208d6e828f16945a78845077a051c27e835302c201bc152823d09e6398c72d8db71cae14dc30643bd877a36b2279c161054a032c11e806f1036324c2758e18828f058432c803b0c960d4c2b2814709e6383459c82a5047a058403780cb102648545a78a47081514c603782a501961d62279c70909e5051e3258147169d0d4e29883d107921e1c32586530c0a0d4c2e885cd0e1205221a9c67906a6192c01d865902c2170c2b08b4f089f10ac1fd844f08350d4e5a7853106a518162988b4f0c0a1a941a9c84506a518165a7865d0b4a2ea451545a5805a1692298c62902c2009c01d8b4f00360f5c1ed83c9060a08bc33c842b0c0a1a74380805b0e520a620b0c3691b5a058470c43bd80c234ea0b0c5310e0e0ef43d282a5047a0ef432586530b9a2ce41b38e130b3a0584242806f108105865bd82a500720cc4037859d02c2358a1dec3d107920da41de473980de2082298cb4f108a1d9a282c7030f490da64228b4e828f194c42285cc80df2d3c0e981d700de043e0f3802d011101be5a782a50076196432583d703a2074c1e883690a62003c0048d07108a006c3d68dd3028e157c00a85230e7214d42828d5b021e065c162806f1096369a298c369169e0a9401d86590c960f5c0eb81d107a20f6c1e481d51a62002c67c884500361eb400c843d14b2051c2af801509fa34d402e85351a4a083431284c510c648cc47943699a761f343148b4f108a0a9401d86590c96002468b87730a6210ac1b48d130abe1ce429a810f00dd1dce0048d171a220a9401d86590c960f5c1e483010ac2347c29b82d700dd14c65a783fb0c52211433b87730a611f365a781d703aa10f4414436983aa074c07b84fd01ea0a7c3148b4f108a000c152803b07ae0f2416382fd0032345c688828b114a496426280271a2501be0eb81d315da01bc4df410f854a075c0e881d303aa043c1b4806f16411ce6152803b0cb2192c20085350abe1ce23b9c65d0ca61f0c240473983ae07440e9899f00de2aca302c6790cb20f5c1ed87810d3a006c013822e85bf1c3428d82de80ef01dc4bd45a183ae074c0ea85db13b201d44bb415b854a206c435815a89cf168427345db83a607544f081d703aa28bc038897c82b7065c0ad87ef07d916860eb81d103a616845568071133516860eb81d103a601dc03a89828aef16840b043bd86aa0ef22adc6770ec914262c881608a0714dc18444e783ae07440e98b3f154201cc4ca44e183ae074c4e48c0f00e22c3a258c1d303aa27640398a2e8833)) (q (ReplayFast.packedGroup 6 0x19f448086a30dd61fb404b856080f30444702842b004e00946c481111c0a01e4719853702ba0ff203ccddf0222381402d8683004a36240888e0502ba149c20d8021090a358403c851d0a4206446fe82d3015238941dac4ad093906460e681cb03921c1c3b28299062603c40c8415d89fa03940e681c902b9058e0728537127629320aec93b022504b62f88076822304446c483b5025a34340ae80eb1bfa000c0888d89039a073c2108043049a23243398a4b02c637020aec1111b1205740118dde82bb04b468681111b1219bc715815d001a07340e78a5f041a010441a8813076a073400681cf008209344648837110e07dc31a809f0c6300746b043b5804a382a096c1110259058e4448e32823314cc27541118222003468681630222003468686731b8203940e681c90a6a044c95788f30daa284471541118ce637040728101023234343188e0b0222204c01380211bbe3584033806500be38446d58d39019e061c4408dfc822307340e781c9106a4abc0208111041a2c8c0138dfd05a6377a08cc6731b820ed4708811902c603940e681c90a6a204c95781128c730adc594463181ca07340e781c90a6a10840898043049a214208cc06702310ed61da80191bbd0ed606783eb1bf9098e3358e1c80f301e468682c7039e072424280a91c4a098c44388d10ade0294033805f1c2234e42518e0b0a6218d47024263858e12140548e2500f234340e781c904c60294033805f1c2234e42518e0b0a623814210883884c7121403c8d0d058e07340e581cf059623341318e0b03f2102431a820d042210747028dc107fa07b41fd81eb01e203cc01d897684c749b446f82c7090a02a4712867503e2128c7088067076a18c471982631c7211342cd8e170e1a009418146318df60eee71586691c3902a60e781c90496494c16c80a8876b121416381cf0392128c3338e110d92019c70e80a5059649b444188df03f20d94106846317423812131c4850c7e18f431c83bb076a18c40e781c90dfa1c2c3848e2b1bfa385c07588a31c16128c7088067014a210c165923d1106205c52b81fb03f20a7c20b8262914703ac29988a3081a194438c88b8907307340e7800d008620e431a426383ba0c441318dc51b82230244cc2b30e0e21fc159889891130acc121487f833a0a6243ec5910db50c2e00680130615217e009885f10eb0034185485f8cde217a436c2c70e8121ae0cb8b7490cf0e641d1816a90cb176c1d3816a90bf217c431c2c309a9217e006866b1e392156161851b0dfe1cc432580fa909b19bc756484b844e07aa422c66f23f120ae8bb88298cd245ea377c6ef10212076468922f060d2046033887c8d5b017c05d86ad10250a4e1b88292901b1854267807690171fd430b861d09e920162c5878083ab10ac33c85510e0a106c02d81d509f50fc60719279247a0fc23fbc66f22a51efe33b87be8fdf13f423084c88f9b0f0c1e782568f97122c20445458e0a13e427b85ab0a8a01da12ec519253a199422e825d07f91f0630f8623174909761fb84f909ea199412e432f8e021cc44e180fb05320cbc091805084eb09d411783c504ad1ee617382f703491e968248669208d1e4e1fd83fd099e0cd21bdc37b01f51e1e0b6862d02e11dce0c38913004218b40b647678dca0ea40404757879e0f54162475181a6022a3a4c5af14511ce628c8a788e672a2407b472b8ba603da058c18701611c760728750888f005c0e243938d4a111a0fac01d0c9506b60fa80a1072606b21d4c3a90fed1c5e28883fe8e2b19b484b471385aa254a36cc57f00ed197637f851b09ed196621c83fc8ca7005c1894381879a0e02325c32f0b1e0822316c39d0389014602884928c5317c426b80768077136c01d460d8b1e0cbc3c046058e9225b2301d0ab22c208cc7aa45dd8e0a153427d4381879e0df41c081ef045d176e1b8839b00e916e6075923d192621d414684ed0e3a1e4a2d2c0eb01d2420a2d0c50b00ed15c633089b68ac3116c046845c8a631a8c23a812689e7142c2c683fc861303a418444e9891e092c3e541ad915206b2227c44f218d139e278873289c30ce477a44b3a00e4044299900889630cd41fe449f8ce2463a24ec49d00ed0266108800b0131113e33790ba888f16c422e44318ce644ea20fd13b22b60ce4838441181d60a32203d0b10cd642a21eed0b50cde42a21edc51906a5059e2e3838302ce246a1ebc0e10c910cee4eb81970675075630a85e90a16075403b808d13d90dd60b6837506a10f4e30c861f06c10f460fd927b02350f2e246887f08990f2638186a10db10ef630d83fb099e043a1dcc4f70c0613ea1d7c6ff072f145c1a94395a11e19b482e43878ce645421b6c67320e10da607580f501ee0a7c27e888886a70d4c27b435987fe0ff42308abe86af49c40fb427788d616c403b402d805a09da1a9c02d0e250cd60168714862f00b438b42db805a2012166c02d0ae109460168250854b00b43e04293805a104212ec02d0e550966016862c847b00b421841fd805a107a0ebc02d0f710756016849e83a700b43ab41d1805a0cd20a7c02d029d06960168a92833b00b44324181805a16e20bdc02d13f505860168396824f00b41ca4055805a0152087c02d07b9041e01683d2820700b41e540c7805a0eba04bc02d06d902460168358811b00b41ab4077805a) (q (ReplayFast.packedGroup 6 0x1bf43e3872e91eb233447a80a4916314cc35f456780ce2082289c2d307e10d0e1e485670686144a197c2b7065d21f607288b0903f0ac45df455f891612d21e8c0eb05b314cc23442218a320d6206dc26702de149c43e40a184961d4c16c89aa810b021406d409f8cca198401182210efa1d8430e869d013b15fc2af409b81360f4408d882524f2027c40d409b8136234c20680a1013a207a04dd2731046026c0fd4235891e08d20b1c19702c526ce2548076936319ac7fc49af894e01da4d5c065152d26a6005800f1d4d2696929824b0cb70b1c32d498385a6260a4d1c00b1dc9268607882b909260ff24cec69d138a1a5a4cdc9cd0d2d13fe27f8f9e8e571cac07e43a58b5601da0d1c7750f7e1d841d281a284a3161412849999e5a3d4419c8f62932b00840be40b98eea19dc05c869d09ba10fa3b9c1870ee605b431180ca90cb0f1c43245ed8bda1f421f6c06507d91de607187788677019419d46ad80121ab2377c48d0ddd0f2e03383ca8b5303842d4463781ca18da221c0e908850ece07483b28abb191c2ae47bd80d21ef2197c523065d09de2de8276907f0d1c41f49938cf62e2a406c0eb05151ed63da880c931f171412e47bf8df61efa4c6c2c3033908de15b8236843f19ec10f480d8bd62032314c5850c51262e07189f68af703ac2bd488d81c622324c3c7750df61cb41be87d683ff19dc0ff820a8c3b1d8430e875c930b16143828551085e1efc12884fa909701d40d2884a93070b5c88d42a58c7e0a9201fd215007e102a4c0c66d22d916062c0807692ff19b47e0403fa4124abc08b803f03f106a600a81a892fb186c30e86ea92f719b47d349798cda3e624bbc48f091647b22aec6550c7e0be42ae49698ce23eaa49dcfab0ce23e322c1c58312752596338916492bb0f5411f49438a9201da49dc57d01ed248e4f790f4923f1d5c17044b38966247c89485352269247e29b853b224124761f98f9c921f19b48a1490987fa11f247bc591244d040e0818a208c1f0e6c3e6834e821300fc08441ad8c1e06b2477c7af0c2e1ea246dc39b00a923262f5861300ed230e341855108350bd617a88c18b7601da451c43d0f5a1acc11688a28ab71c342ad45158b5e145427a418983120d040b5472b8e5613da3ccc2b70a3603ea19dc24b06751e563ca8a628a07039428141778f3205da24bc4a1092e01dc2c385449177136452a48b98e0a13ea268c3ff07f6134419a48ab908e4014454c6d70f5a10f406186b3045a0214451c0f100b92226210848914ed0f961f2900491030b0c07e487f8b0e196226fc4df07f50c06180807504fa02e2435c5bf166d214600488209087061c04445f58b8a2b2422c86650942125c27c84fb0f0e15f42fa807690730b540fc48378cf210ac34b858700b520d629d82dd04d1205626b858b087d05862508497066a1e4c0b083fe8fdb14cc93147df801620823dac6450c9a248a3cfc673207119f62fb87ce8c7f191c32a855e8c7b050c77246318d4a115a316c46f00ed12463388ef085a31244159819d05a103063ba86610182165e34e8281045d15c624786248ac303942cb44e78cd23bb20acc5b70c8e190c0ac449d8ec21d741cf881485c70ac417143bb830e03d21a9c3d512da19842b882810d390bd627d84f905d3152c288807684c70acc43f41cf8f6a21aa0e6c6691de1072e1fe84d70901072637f879f09cd0646179838282d319cc772415d8cc61cc208ac3c5079a0ab41a841138c9e1f7a088c51900b5036626c810e81ab1c341ed40b38e120f6a054c61f0c59011e02382631c0901e628c83fc808f011c70b851900f1025e2dd85dc80f3011c70b83531c3a1bfc0544047839a025c6c4804701ca072403c8e0b02264abc4799279119e044408a40a58c16107406a4097802e343404b84fd0166007403c8e0b008e04447028d61014a019c02f8e111a7224ac20e8632814b01e47058047022238140528485091e122c7128e110d462b0c69c800913e102ce02380791c160444702800501d236ac00e8d61014a1214247848b1c4a384448086a30b7e116c2378334812f03643188d0d02223814059806700be025a059c04700f2382c0888e0501660294004848b012d036603c8e0b008e044470281cd039e072400280e91b5600746b083591c220294242848f1c4a240435185bf0b662b0c22d846f00ee036409f897902562602052c1cf0392029493e840c8167044470281cd039e204c41a8a470085025e69c920b1c21011e02380791c1614d40118d88808f04447028047012e37044e18168812f01e470585351b12005c02381111c0a0ff41fd846100f2382c6ef85351b12149c6868191012e07ac0f780f1026203cc0e681cb039e25dc4ef84db04fe100c06e80b313c5025e68681111c0a0ff41fd85f1012e01e470585351b1207340e581cf039200ec0ae89771306262c201898d04da188c2c4807682bb08c4230808702b9064604b80791c1614cc71985351b120b1c17a82f905d237f43578231034a057669c88710c61011e0888e05087a011a054c6691c55011e6ef81111c0a02a421c8046815334341088dc1041a297c1dd409780f2382c2998e330a6a362407588891bf9011e03c8e0b083a073468681cf008e09344648409090a20dc44381f7048a14cc71985351b120444702801d1ac2122c54a8e111c4a) (ReplayFast.packedGroup 6 0x30224ec707093a0a72441c551034604d241bc0eb01ca3f7a401ca3b0a3609ac3cd897288a31ba422847f9883a270a3d9c0e502bd1dae23086d68ec310ac4e1432d9742323441b832c896b122425a4715887a01e231fc6710e29179e3369094820f179c08341df83be254a2f2c5e511051876160905887e313f41f888ce82ef05dc4dc439589fa0fc20bbc17710c60e5204ec6850ec21874011863f013a043a325c803119d12de36b843d0cee22ec34d42a38012208a0bbc9b5054605dc4dc83258586148c3eb431f8a6a0b4c1014177a0ba26cc0bb836b136905de3b58fe520d6417476482110546192c84182d30f6626cc060c6770df61dd410080c10d3a0f1418f83250c3a1d7425b899102ee1fe23d9c9b520d61ecc20e842b211614d4101476ba0ba26d415189b30b4b19dc4e18523087210d41ff8973130e17dc33e807702ee15643df42a3854626d43b587b320d6424c4e590830b4a271400d908a93971dac1f582a28ed7417415189b50f5a148c4d942a3a1261dac15149c59492272a3b5c9b90f66271484185a5136a41ac3d9876b041a20e444388d124b2272c845805b004a13f40af8fe48ed726d483587b303da0a7c52b889f242a272c845842b00b619e43b549cb8af627264af8a4a938b18e44da49bf891e092c1ab475993e2257c3ac42a39d92417483582110f66424c4da864b210620e4442923d14ae0a8c84889c3083a0bb4215908a8c9726d482e89b30c7308dc31c82b70a4603ec091864a93770b544a98821053e221c0f6820d1071185e1e682e0854f0acc153455b86c220c4164855b0c2e069c3f08a828173006410e83af0171236e15585ef8e82236c47245d18bde17423d9c7b313734244334908e936f183419480fa933f083452f47b3a11a1bfc4cf87b2936b267c84347b387b6421a251c4a3056e1eca4d9c671212126be10e8b22933f19ac84742a7901e06741534229857208a221dc7e500e910de21d84368c27118420e87fa825b133c09645818c26160236cc6130db10dd61ba8172879f0f1c1e7835092db0dc41a849438ce640da490d03d0cde414a3e7c66b0f9d232616988b8918319cc80b48b9a4e207e243fc45922f121de29f882f09f521be38284f905b622e23e7d14310ee41da039c067091601ca0dec59b08560fec02d846109fa112c94181bc8eb742bc7f6920f215517d634187050eb6094445c45458e0a15142db84f88a232e8c5644499893226ba25dc3390519115e24d89b2885310a422b4459a216092c7d243b98b8a2b2422c92110be90bd628882e902060bd41dc841a8853142c21483f888af1f3c0378457094212ea3e7c6f70cca13dc1fd84270f9e13ea3edc3fd0fba135c1fb8429118213d20dcc74b0a3217ac30a81b88b4317c42d0415d8cc605743ed872c8fbb17ac2f884f48f9f142c1d2437d861a1f3c1be81ee8e9f44f43a790728fb70df43e747c786f209023ccc66508bd1d2e28c84f4892f1a0c38284970e951d9e43f85e08def152c2a1830f0dee109c1fd46f78a96150c18782e907fd115e03783a508ad181e20a863284f309e449040918c0e11d4561845d01220a941fc45f5894a17d2379c01d041110b628c842c8c5b18b403b46e588f20fea316c5111271179e21383fc86530ca44b645578aae250a2f0c6790856266a21bc43700ed173e2158a2c8b3f19e44b5430f88e618b2141d19f0faa466206fc0df061e0a0c1ea89f88a9324f406444bb8e2e01da251c13b0f31120e07586f2877f1c141ed43a98a6a1b6a01ac02500690b063359060847b415c0fec66d20ed05e633590c2810319ac8154035805e2124017866f004e00bc456823d005e033c01a84bb058100d64a4802f8f8e128c00d8ee5010241c40108f9f00ca405c0cb823d006a456c2cf84e30d4624042f085490a7e0ea48ac84950a6e140c017899e8103128c33f86a31202116c2d987c703fa120c26c84d701020ea40bc841a83fb19fc25186a303fa29ec1df85fc878303f41e080f68b630a741b8829889771a8c33f8934847b12ec11e888e8a93128c351845b0bd6009c01a867f004217842e7841b0c2e1bac04086f70d1e0e843af43a9806a128c33f86a30dca02044da83a8874b16dc1d244bb897608f625186a308b6128c33f8549083624042db823c8a9300d4251867f0d4615442a585431202232426c876689771f1c8a843ed85ba275c528874282a70b742d44071911e454201ac4a30d46116c251867f0b62074c32287dd136e16c40e98549082a149c251865f0976179c33f801b004a0f0403880f7010605d401087dd0a7e164401381d108ea054c1f687db202e41c47cf8ee5005e065c01a47dba02e4564281915087db07442c881530b220a7c3db89b907da0c240068ee302723af21f6d01d22823bac3ed80e3001a254a0a9c3ed02a60adc4dd806510dd26ee3378faa82a726e403281531f3a3e940678f7c937341bc7ee9075019e41921f6c00500020fb24dbc23d08350fb680b907107da3e7a2d8c67f094612ec00d80250782197c03887dd0b621cca1e0c327078112ee251867f09760f3403880fb077e009400d820880e319fc2518a7b0d4601c225dc4a30cfe1a8c4db8a7b00e3074403884bb0e4614924dbc4a30cbe1a8c07d80fd077e074c0c98bbb0bf2115a4dac4a30c2e24023e3c42b07fa1a8c251806c8e5f)))) (q (q (ReplayFast.packedGroup 6 0xb4c29a8ed10c8200fc42d88a711e61b72227c01d00421eda1c9c4e3067a113c1c986450d4a13420abc4e3067a0d240e986d300421edc0ab894f93623fc2369c4e3003a0cf2227c44f09c60cf40e98f3500120054766444f8da6138c1a4844f067a074c3528f3500c2253c85b870314591b4e22781d30da642a2227c4e3089d1ede86681391fe5113e227833d93fe0cf435289e2867b0cf40e98f8c867b291c3db834903a61a94073833d14b33cd47f68009002e3b32523c9ff0d4a02341a487b713fe074c52386a51476074c85b894f81ce253a4ffc1d3080d1ede1a489ff0f6e214e352808c8f6f1edc0e98f352156002400d8ecc8f6f074c52481d3148e214c44387b71f1a22fc4fb90b68f6f1a947c888bf0f6d27fe4ff81d3215129268558035216527fe1a4813903a627fa523c06100ca3c8a4ffd0ab125700947f644198d4a05243db434983a61a941a48a490832430449589ff217611d4561845d090a00742c885991fdd27fe0e981789257074c20c90c114920d240e98f3703a624ac00a8ece9257074c352806101d2002441189ff1476432220cc1d3215e074c1a48a491256291c35290a908ea2b0c00e845d090a10647f64a479492291c1a44a4d9e6a00247664a478e16074c3528a2d81d23cd403081c1002a42dc76682a313fd24ae49581d3215d24ae0748a490692074c5238393002a1c2c3528ecd145a1084299866f125642d427e877f056e1cc2523ca4903a61b4e07486a51e6a1b4c5234a49889e0d223dbca3b21bd113e01081d321550d260e98f8d0d4a1edc04681d32152113c0e990af0d4a074c0328a49001a3b3400b8fed032e0d245164a4981d2074c3528823148f27fc516ca3b216d113e3db81d3145a42f4352808d0b3e113a516c1d30e161a940a490aa93930d9c85b494f904627223dbc1d3215e253c3db81d3214e279c0e98f8d0d4a074c38580e91e6a42a40e0925f216e42cc29989c9091e194441184fd00121eb4766494f83a6241a3dbc1d3129e1a94516867900da1edc85d4a2da17a43341978a09a1ba19a486d494f83a642ac352859f129e19e43db41d383a22964504839303a619cc8a8851d0cb1134623a84d115850e4e352839308b6117c2de814e872712a422b814f0725282e00991509413074c52c86a5011a19cc0e89150934719b481b434993fe216c52643238cda465a0e9ca590d4a074c1a489a3064600743398a0b202d268e074815705a614d42349273114e07e40ee880c8647296435289e30692074c50483230c13004c4d1432381d21a94516867322b23e7c772867700ca192410886090646204a516c0e913fe292432482111d65282600b88c08693296435283491416074c50483490ce600543528ee50422291c5164a0994b20d243528a09141711d456184a909a128261a4801d11810d2652c86a513c62822177c70b05de0d2414e4a0983a61a945048a0b14ea004c5164a758a6a1a943398f9f07ae1902505c0e913fe0b7442d868d14e1282621886a501d22a0c53a870b0ce63e7c80b8065002e282c5044a838026002c53bd017002e3b9253ac64914e319cc7cf4a61832a04c252cca5914bb19b47ad4a5994b2074451e4a5983a6003c03080e90d4a208c4ff8a51947628ba524c9ff24e620e2523c9ff24e61e9a522c8d124b2046219ec535032e0cf2520c5c30e124a7251ec66d22ed272647d88d301d204664e481188e4f450c3938ee2946f19c48bd4a2f8cda4612304c6a50c1228b651d9158945319b48a94a25891e092c5fe4a1d802e4072508c89b22a9282e38586a5038203a400587df10461e8c304918a9413497c0e086091de5281e27e87ac940719c48ab460991f6234c074860914960464247841d09fa0ff48aa4a018a76054a4b0d14122fa45ec16a896093ff14cc32043098a660c224fdc66d1e0127e63368eaa93ef1a0c3e144af80ca12ba4f4c6711e09074e4ef802113d200d40e980e90d4a023400d86731f3e01944f8406d80b6058403649f38ce23f124f4c9df13d200844f3803503a603a44f68aa313df19c44f749f19dca45543ef8f9e93df3bc47d587df231127b600d89de93d73eac3378f9e93d319e44ef49e780c2019479249e388ea2b0c22e85bd09a1023623a8ac308ba02341fd49e1801e19b47b949df8cda45824e5c6731395276633691a493ab19b47e349cb8cda47020e9c1d30cf2272a4e7c66d1f99272e0e8866d23b925d633991c2879725d48a641d38d4a272c4b5878b0796008435287b70f8625ac0a289cf03a6191401281bf12b627540f883030d6e07c412d917d203a0b5446b49cfa282273c4eac6711f9d273e0738065139e221c45f917c92b719c48d947df84221f7c4ad49d38cda46c24e7c8210fbe003c00d8ea8939b004c0078f5293971a944b5878b139600d433891f493971a944b583cb8ce247821bbc24b07950b7e16f826b018a0ddc52d48f784d623dc32e49b980c63cb204ec6fb013926d6033848b136502763ba809c9367148c4e183ff083a118435a48f78a4e23da4c8c4890ca213f42024915922a18da4b9c59b1081220e3e28a2510811e7616b80e312a5178e16b89528ba31c144414323a41248543f086a103f207dc16382450646178c37545558a460adc3ce454d8e0a146494e855509ee1cac2a685d08cfb14e429189870cfa25ca060c01b0856) (q (ReplayFast.packedGroup 6 0xf6c0fe443d92de46520fec01b1395058e4a4913a80b301644e7805902c6002c0fe8eb2869314cc0ee890a85df004c4bf41fd80b2058c009802f03f9090e7dd86691f6d07f60fe8f9e846f1c2c11b855513861a244b541fd8dae1eb423084fd099210f44e18348812b065c3544059812a058c0058eeb005e025402c916b03fa122c12191790e4620aa121c0a1143907f604a81db8036457a02cc09502c6002c775809500b21a8433a8723241a256a02cc163012a076c0178a0b03e2096c200826100b245ac245814522fa45048bc801705de090c12592ad11d50166017916b0002122c36b84610892237c02c917883b702540b1800b03b61a840fe8f091df219fc90641fd8d4219d400d920d2345076e0178163012a282c00581db1df218e445041db802e076c00d91de83b7002c0ed824b091a07f44d5926d11be1dac1b241fd803641020edd1d300363c4204ac16303fa076c2ce83a90916486c04a800b08d213bc00b83671de511a62348eee89df0d9c81244d18d4219d492f920d0e0640c2234c59d0752005c81041db805e058c0fe846903b613440b1802f09de0d9c8b944ef80163ba4001853303ba281c27544d1801645bc774848f014213420edc1db0d4200bc89f84b78e16497a0edc02f02c607f4234840103e2098412d84ef001645bc8b98ee90a0226fc10681db096e2892280c53509a113be005802f0a6613bc78a81e1137d13be017916f106a134600b901a88d3002c0098469091616742cc8a7688d3004c8a743c98dae1fbc3d641dd91f6229c47992091072077452b43938fc21c0c35083c90bda1ea20fec39308d213440b181fd094a28ac3f7805a894b002c00984a483fb19d4350800b0026000c8a6925f140a1c0c0fe84fd0f5a3b9a0fec59d09da49540fe43938726058a234c46902c513460b187a308d1129600d8ee48937004c8a64469872602540058467a2c6006c7774095812a237c90481e115290e4e017800b0cda475400d8f128487407412182b7146d058e0b18a3c80b3092c245921524121ba435f805924a50db633b8b2c82c7058c1b6802f01d20e4c034882311ce23ec233894b091219c4336890b1fa63f4429384cc88cf0e4c034859d061219b47ea436d805e0db40b14443891e092c228436d81d2192447389810916252a0b1c16314790b063348faa82c7058c017839313aa0b0453841758ce63efa0b1c02f0886058c160866d01d2019441188e7012a03a440d8c9302ea460428087232305058e0178425004a016c27e801b00ca0db480d860102c628ec8b94425805e1092227c66d0ce247ba221c44f22ba0ece1d984fd07fe1184221444f883203a4032882311ce4584392914c884b19cc8a744198ce646fa1f8c2c724a50e4e3368fc886db03a441188e7012a1f7c77443498ce23f2a160c3b309fa016a0fed13d22ca11dc8b3417582ea074e33891cc8303119c22141758e464552017c1d1005d04e621c8632826f43bc33490ec805f04dc01790ae826f00bc09b85c90cbe1d8c0c08a3c826f074c339802f0bce2904838407b8cf21e2a017c137005e01ec3b184752152241c09bc02f00f61d8c23a81298ce628a203dc02f02721a9403d813702ea416c094905908ea2b0c22e8485003a16442cc8fd882eb008409bc02f0d4a023403d81fc825304e403d82c0821341cc01a907880ff03ac0728fee805f01fc09b8401005e138c35281f102ea197c3b18129090a12a485380eb06920c3c00e8fed0a6a0b4c31284691192209427e885b032a28ec3d68439022e0c0c2b181091d990d26017807f02ea04a485390a9019e0cf600e8fec8467109446a887a80ff00bc79a8139005e01fc09b81750cbe12147c690a700be03ac1198a590a6a0b4c31583f10c4908ce32f84850f8a141453641fd8272187209bc137005e05d432f8763099e42ac01a84a10ece0c3a09bc02f026e07f432f84a5215507f609c802f026e008482d4137805e04e403f8f8d214e1af479a8a4901d613bc16a8137216d05d609c802f20ad04de381841880ff01fc82b402f80f604dc01781578ec6197c254830f09360cd432c4137805e0d2432f8137025219cc00a848522763b94108801d202e14d44644137805e0d2432f84a5139504a62e4865f069a04da017c02f01d604a403f890e825300bc075813920de04e4094832f0c7d04a601780eb069201fc218402f94ba00bc03d812900be25ea094c65f090a003c3e285330d4a294203fc5c90cbe1a94094836c80f704e40fe402f827200bc0ab80eb072601ec007800b00fe006c4fc407f805e055c07581390726278403dca5d0ec6118432f85c9067a128400d80250f0e05d44bd805f102e20f403f807b046602ec776433d8c06113c00b8fa120320b4c27786710679113e7d088711dcd0e4e352806d20e5055e35281570cbe1d8c2e4846107260db489e844f01ca4052227cf511f3a006c3934393825200944ec4157805e1a94036813920e500be0ab839301d619cc8a6802f139a405c8aa8f9f1ea60b4c277439382ae0d2433985c90cbe1a9489d836d8e160d341b686210f610db61c1834d126e05ca1a4c13906d9055e0ab80eb0ce63e7c7a9914d00be00d400b89f0867b4594391916282af04e43399071227604a62e48383069a04a40b9413989c61a940e9833d01d20d241c98157089e1b4c00a89310272) (ReplayFast.packedGroup 6 0x54438483db005e00ac04c80c502a2002c00980010342074c0668efe83a7005401541a1802a074a0a8c00b002a3baa062c0c50166026451e4119a2f21c8c1b38960818b19cc06281fb047a0464073815106450466017914f00d20b8c336811882a3054450141199136472a030c0611ead03161c38099847a00ac04c81a10002002c08c859d040e083c1a483c9003a3bcc0ee87030a6a489c062420f8042002c1e48ee6840f06840098a2883a7008477e41198342002c01781190055068611e82070342167403480e903a6208c18488e70cda07248c083670ce247fa0e9c02b0042277a0d0c723047a081c03480e90342208c473866d039246020d0c1a1047a081c03480e91046239c2ce80690896118451589de8343026411e842500d216740fd81a1061219b4293820f0ce6074c26691ce841f03a4034882311ce07243368673239507ee01580211395076e2f5847c813300bc11e802b0132002c0ed80151dc5076e005801300021c2c08c859d003a00840ed81dd0a6a489c00a80c483bb005475e415fa2ae19a48a94119802a3ba204cc02f047a00ac08c809902be02642ce806901d219cc01081db10460c2447381c90dbe134481041dba29a0cbc4b2415f8b3a01a480a847f0a06239c28380210d4244f40e491448233007401540c594ce3bba04cd13f0ce6453c197844e807319ac8b6402b807200ac0058099018319b475c409985de1eb42918968805700e4062802f005603040af8099080207c408c89810916076c014800b0006000477983670b4a27ba0edc7ad002e13f431281ab8cda407a08cc00303ba14cc08c88d1041d057e01c802b047a057c00780131ea602a48a8415f8072002c00989fb005e00e400980c1018a453c2458017202e14d40f088c88183057c0608039001600bc0d58ee7012a3baa0d5c0b303b5057e06080390016003c0018001005608f40af89ed1dce28ac02d80250be23a9423c84770aae0cd42e0877282bf031401c800b001e000c015823d03ba06ac773805b004a13f427584ed02be149c2c887731d4506ae00187ad003613f40af80172031030601c84a50935029e7e786691f99026e0fc88b9110e111440c403992f6030409480c5005e00ac01c8099816628f201cc3e301d60a8404d898100ce122c01c85670756204c44385290a5e19b49368099049646141b39180813302640fd80ab014e0b3c0d584cb04650a860758533148a083e16a80eb0f06221c452893d107207ec52b8dc90e86083c12482a10ffe0cfc02389510da103060948207018a00bc060806708ce025400d8eeb04221fa4012901c88cf02cc8af40c180ce00ac0758567110e229423389df003607c423b80c106ce27ba23bcef30fbe462c391849e88cf03ac3c182d50e2620e445f84771b9207ec150820f0422092419f804708ce25443918e2f0da1081e01789808153061c2e38a65040e244c09580a88aab2bc447c891288670654219409b85a6026a296c013227514260128a3e8a0f28ec8a440c5818a243a251c66b2275106633687f723050e4e80f866b202d0316015823d069a03141b2c66d0ce2460a04dc0e50a6a026a17acfb10cd63eda0e4c489129505d641188e71295016624683648057072401580590e1205d403483db0ce60bd20bac02b00b200bc0ba42f593e61c241ed872311ee3f0a0bac70907b605d2171c489110507f607380e11efd072602c802f0056072404a8a7083931c2433983db1f7905a67c0866b1f050546135865d018a0adc0e441038cd63e9a066c9e911ee1c8c781402b80560164081815102d21c2410880cd0e120f6c3398a1082d300bc02c802b0206054438483db113608448b7914f091e2a54934863482a31c241ed81688207040c0158059005e038438483db03fa08441718151113625d4012879e82a30194125848d02a22a52171c70907b6038420c8025203507f607081fc82a3221c2b7922f0156054440841fd9dce009475e4143876a230a081c05900561c241ed8143020505968cc866b2369050e03287df113627c4083c66b2301040e38483db00ca226c0a189f0819b2a544df88870a4e48bc27d85911021025633c870903aa10ac08385170a160cb417a84d9145500ae02c81fd05c60e4c007801301ce00ac032870907b6128c2458017012a141c0cb82d3104a149c29684f70a1e040c25e81e103f2221c468856f0f96059406645078e120f6c81e88030a0319c481d4095891602544d144a38e120f6c00d849a872701640fe82e300ca039c1c984a300ca039c40d923d002e1404335801b0e120f6c81a91c70956200c8e2450180364582251c06501ce077e409920905aa077c41c409581ce0252050c48d014111a62c881348727122c44142e380b21c2401782e3002613ba171c1fd00b200bc171806501ce206c91e802f002e0e4c40183428727406c50091728687406c255917085c7006c8ae41fd80b207f438483db02c507f60fe8059005e11a400985010916000c17181451582100438481f107b6005c2519017032e141c284915906860e4c2c88f6a8a1314ec16e88248a0f098412d84ff16951406234801300b200bc38484ef87b6453a234c05908d21c241ed801709de038446044ef89160194441446980b200bc1718401002e128c80d8469140245cc1c9834306621422234d01b0a0e45ba0fec0590e12))) (q (ReplayFast.packedGroup 6 0x774071826514d219ac255426594d2132a0eec2dd00ce26ec13241a3821a110404a81a3004a051e43081468347083c16e82df021a050c22081a3012a038c12341a3888202542b3888700ce23fc13281a303b90b7e222810d821a0a9c0a141dfa03e19a4811410d841e07c417481df02190a86125848d00ce159c47f89250cb5043616f810d05d21a0c3828551041e0a841ae824b026a164440883778dde237c3e9920907e21d921aec02503aa40e20eec1dd23a10ba601282df021a083c1749031206640b4246824b0e422494917805908c240ac04086692052289c81742e985d20b7c086820f06ba1bfc1cb9039207a140481f435d85d20b7c08680d9028d0ba616f810d041e21a4335904b0a02413216fc2df05d2083c0f881de85d30b7c08682e903aa0c46012901685d300944304247929a091a16fc10d05be173c012839285bf043415080250466051a150c025021a21820eec71314a620e20a3d03b0cd240da086c1dd028e083c0f8810d03be0b7c09a859109e20754150919885bf1c142a8868300ce159c0ea8925129a4664246824b0cb623fa150c66f23750a0e3f4820d03da0a7c2d3410d828e050c10781dd021a1bfc14183db02c90a0e1258283133e07da141c887245e17cc40842498d5601620fdc66b07c6099416e91b8821b083c0a381dd02022534088810c83bb083c03385a7053e050c0fd81ec834719ac42241478cfe068c0a341c783da071c0f741478492083c0a1814703ba173c89d4249841e050c0a381dd0466091e8cd8669232d0776071806703ba173c11bc9bb22b107760718567110e019c2d3829f046e49fc0ee4237882e1e9a0fdc20d0fd1077611991ce828f19fc0a381a3841e04040f88250828f051c4a44179857207b20a3c20f01c6159c452888700ce050c335918505a6038c40992af13ba07642f18a6313ae1e9c1ae8e21048e0924188866f0ed9050e107814300563e340a38143041e00ac4954147841e050c0a38167047a065c03380e1102e0b2c0fd81a3005642ca0a3c067041e068c0a1802b0e1205e43418551028e009411e81dd1fde3fec5d980e7091a092c47f89270cb507760a3823d00ce00ac0708197102e0b2c0fd90c503ba075486841fb80ce12343b841dd828e08f4070802b05a607720bcc20f028600ac0bc823703f602cc86a4237816642ea0fdc20f0286068c0bc81fb00561c242718401046e08f42e3875a83f700ac03380b321760ddc8684179841e050c015817903f508de03382d501ce23fc85941fb804a26c20bcc20f0346050c015806702f243241bb90fa82f30b740bc81dd80ce19ac47f90f4834711140a1c1dd046e04d42a888310e1a07540fd85e90aa2068c4c2850d028508de11b82df03b908de17482a083bf1a0c0128251080907760ee83a1080a077410781f10d060094128410d80ce4674814919905060b74246824b07da23fc08687fc83bb07741d090a70b9e10c20eec1df07420ebc0ee83af14e1077e1d0823703be083c0338025075e253c16980e311fe248a0efc02500ce083c1d7867303be40f48e8837784961de20efc06703be038c81c903f0be60dda11bc507216219ac854810f821e08da283c3a1004a019c107866d0a06077c071901e8a07461433583af22b10e8633c83a08a03123412585e5117d13c640886cf11be042c474437d86fa19cc280437d9ffa19bc7f842a183f6036606c832d06fa0a8406544eb810240a2269c669205d0e8627581d503f5099603388ff02c9094638286670aa2006c09a84f70bd2094444b83b50d921dec34b4251826a1c142a884f7118610bc12885f50eca1a3c13283a107090a8626982a089d70ba40fd842b01b20df41968a2b0836136415042e983f608ce196805b04661bd41744233865a1bd411944d180c6019c79244cd80ce3e7a1b7c36f0609132e84280e1205512ae81480e12101126e8dc866b2339125e8e8866b23f511fe16b85a888ef1e044ce446d8cd64412233c66b1f2d111633c8806884b00d424b41a38cee068a20cc6fb0f75074e32681d2880b19dc2e840b9804e02e21eec0eb138902463038090870f0e6c1a8437d8caa1d9a04fc2e7013d0d261e2886486870384346432d8cf20cb219fc46f07fd0ba628582e8864717dc1be40e981d220da184c06913710bbe2e2851085cb11cc38b42a589e20a92171c70705c900ae0ec802a859f0034444420f8222083a06cc1d50cf20ebc196854b0856036451542a18cf20cb42f08a1707aa1e0211bc1d50cf2173c196410f88561bd4119854b021d08ce0658a2b095a168402d420f804e081e4569104840719c48c8417981c605e20fdc41907b907764e38f9283a7062c23641ab8c8e15e20bac06901d205d20d0c40509fa18920a8c2bb00a1033624489b2813300e48a7402b813200ac39c8a690831026e3389022805700ac0178129002a0334010801d01350466075875881370a144ef809b1dd645ac80e821101c60b4c0fc8887110a234491e8119095612248bd87f90811026e07581510342084400581ab05a614d404d87e8834319b4776415181d63ba480d821105a614d401f8203113e10744e18342819b04a406689d3046e28da066c1290056026400e8021002a00bc48783830f4608dc163844f0ce245947789189204608442448535117103162e081b702d9026606280990056) (q (ReplayFast.packedGroup 6 0x61c0f384df0b4507f6291920a83bb1464448419f88ea29aa0c6c47b031905a607581bc82cb018c752415b8026056c857415f88f20cd20adc013147905561028a5312a5054e336912c828b229c9398809107104d607384ba80270084009411180c63d4a084c66f2209020611281ea80270a84153801280f71b9c0af4013804a0204009807b05be27dc01a840513d501ee0ee807b01020ddc7c4866b1f1501ee0ee80811f3a0204009803500f63f0c3358fd080f702040fe8027060601ec0b4801b01021e0c0a280bd1f3e3acc7d683390f061f5453181090f2a22940aa889c80f70204009807b1f5d0206009808105be0772087d00f0cd2402a084c2d70faa2d5c18a8c7081030204084802506ee3f72040c027021205940a280bd0222020401290150d061c1401281450aa2043c009803504b6138c07386830e6e00d420090032042409c1258339249a30b45a382c7033e1d942a087d3120a15ac09a8bb3095e249c33586c50d82121c1db4135801a006c75e4081804a04440b28145017a004c01a802702120c0c040825b20064094810902705aa092c19c8c1e82230c44084c1650026042438285510d0604d40ad84f6821f29bc95683a30ec904260808377021241f40b28027021245648a480e100ca004c01a81111042221c888810f0ea64802088c19702020c0c1bb80bd001a29cc169801b04a213844178b5682131004009803502ca009c080837702220c0c12d815320de02f416b906502121f3c60f4109849604220a9c02702020ddc0b28013006a019407081531042221c127910307e6275a127c2d70286093c8894153832e054c009803502ca009c080837702220034132801b1dc50996080830306ee02f416b82518026006c2708b57037e14fc2508ba308bd054e009803502ca009c080837702220c0c29385430a9620bc00d84150716065c1c9814f02a6094416e82d704c90e4e0cb83930022054e23f815322050e4e05e899916922d5a1bbc0130b8a0ee41bb8ba509ea1284287812c86ef004c1dc85c50542150c2a5814f0f0e17e4166866509f20d7607981c6822313fc080830304b602f4088841f062a20bc6198c1f0e7e30b20fdc05f1e59059603d80128223096c27f873703f60594838403980120a0a009c1110026453c0098038867722cc88c430b857201d2174c66b22310b7e37b8429115e11cc037842511860fdc2a242a1822204a2127d07f231a0384481415b8b5610944618a7b02b507564a085ad0fe9056e21783a4825304a4203414381c6019419c815a821f019419c888c8153201434c40138026043c054801281b3109c37240a9875e075406c401380260a9c0a140958542093a009c0130152110404a42718fa21eaa128cb5b07ce2d620fdd19d2102466488a82dd11ad05964c181971689041e417853f144102a600d82df0152041c012816503f63ad20b2c00d04e102a601280a905be041c0fd8ee4815302a40098107004a05940068ee282cb00340b28ebd001a3b1c05084451ddd059642f800d1db102a60098107015229a417440138882004c3418705004a009c128816485d30ba417ac1e100123d4a174c00d00222132009c02500250b7e083830b021b3b9400590a88027077400d8013021a21544f5401380360434083811105be3ac40098eb485bf002c0068f8e854300340088ea684cb3b6c0069114849f3bdc0048f64821b006c08642338cd24642107c20f1e0e0044757420f801200347b8410d821a041c0ee863d03f7003442a815e83c33a940088ee483bb0ebc11980d8821b041c08681dd1fde004c0059029085a3afa0eec1fb1fda002c0ee81e1085a3b120f0c00305aa07840f18873107107ee7f681fb004e404a0fdc1fb041e009c808420f8026002c007826500363a8c761824f041d099680280191d81083e246862f047907ee0fd81dd8026405a086c107041e04340ee8265218a432c864848d049617944eb426583ba14b40ee82650016452400d8efb091a093c19d823c849f14645358af10bfa174c3ed41dd8222077412790d7001a006c76b424f83ba006c127891721a9093e0ee801b10ea077416990d1091a1f5412741dd80260772132c42d135104360838111021a009c00d8a4321390436013810c841f050c0fdc5cf0465050e083814303bb12948544143820e004c483410d8036258a083c107021a00947c18107021a19a47c283af0cd63e02086c143054e04320b2c6a703810436083810d0b9e068a086c1070286083c0868165041e050c0ee810705e907764cf87e883470b047d3410d821a059608184cc821b0a0c4a68fb0820f04340d186830aa21c24033820f020e123412581350b220ddc2264107828604340d182a7020e1114012904b0cd60d72083c1a30aa21a0c0868709041e041c150846909e1041e0d181d5021a11140b2820f021a111403381f10ef2041c27f41a382860a9c16f810d034607ec1d781dd04ca0e4c07382e914d23faa0fdc10d088202540fd4393804a40c20fdc1a303f60094490426580ce208c24b88e7004a01648268463207907ee0d1810d088202540eec2df041e0774071849a83bb159c44384970ea607ec8ce41a385be043410781a3075e077413282e98aa61972132c26509d6039c174866b14d23f82174ca691fcd09962b3888709d622fc81041dd82020b7c0868143041e) (ReplayFast.packedGroup 6 0xc1b281858e0212d204ec42f013a06120e4d1710abe46420c2c97b0cda45b44bb802300ce1c7480f409d813a000c1978968813b10bc04e80e500060cbc011809a813b1104336809d06c9050e30c81c480070f4485383d100063e32048d0b702863fb2001c3d1120e0f448548019000500f624581c8800700f4001843907a201ce11090ac807b0974001c3d1215e008c1e8800300e6061401e843901223fb424580010a6a00dc241823d0b22061c25289128323122c0c8409187a242b2039c3770309000e00183d1215d000e01183d11fda10e41e88031088a061401e80030122394c24580010a6a24b4241823d0b22061c489844d068a11fa01ec18507a201cc1bb803d08720f441d190e280e7061413b837708720f4401180eb215a019c24589732002019c075853500e6257c308437788720f4424b803084ef06141e8843904ee0ddc87183a3007b008c01e43a380ce13a21bbc43907a200c4350808c84ef0614075809108720f4413b8031088a0d9c127427781d614cc1d590ac812310e41e880310d4211d423582771586117432284850b220cd401187ed07f202442c5831b0b323ffa0c2c3d1149a06120c8c533032219420c2c3d1030a0ddc85784390916019c1e880eb102e2384220897307450dde1e8837701d642ba1bbc439030a019c1e8881711c20ddc79e822321d90dde21c818500ce204c90a83d111622724018418587a242b41e8840f07a242bc21c83d106ee00c43518315216242dc0c2825088bf122c41942778d4a09dc22e845f094e053a111c48b04450f4600c83d089d3208c18343d187a2002c06084e90c120f42274c43909d2122c1e8800b000212464d9849089d30f440fec00f0016124433681fd1e250c4e18989d087a30f4448744e3890a197c54244e18a6a21f21e8c3d112f50a26245806705110f461b283d10cda19cc1d7915281f31dd437f872d130e03e21e8c3d101c603ac011901c87a310e41b283d1099726d409443d18cda45dc094866d08720d94265916d132e1a8c8c2808d07a21aec7ad44cb86ca19b421c809d880245b48c084cb0a6614d48c2809d203d132e247807f0ca2017c27e920b1eb512ee02f8f5684ff09fc42141fd83fa3aaa25ac6810d46199a257c48f019912960b684a1873a0fb224dc5fd0bf62bc224bc6a30119054629189c315e205442fe4487a3ae0ebc8df447f847e060a23dc16d0f821e1a234c44d0306114611f85d50c2d11361ea891e829b017c0a644458d02281221fcaf10b120eea0a6c0bb029910e62178433804e42aa218ced300123cfa217c02713bd10b62e4865f02da188c3c344298cda0f6c4a144278026277a212c129082f0ebc1b244158d02201a203c35f0c5906060048180880b1a0429e406180d201821f8c67300610fb61a883710c2d0f9e01890aa84bf14ec511825e815302a434d43b98caa1dec21c899a876f259c34d428987560a2442043a98b8a21ba1d2c64b240d0e8e87590f904463d121d0c6770d350bbe27e844311e62172132c06300122102124c64d0c8a172a066c05f019907264f2819189fa0d6208cc533023105d644889a706c105662e284f909f615f42b2861b02b1046e2e281870a8e05b43e0812b029e0bba03fc48f0f89015e21f899a806300c4094403d80fe43040718ff6806300c485940378b3a0ea2019c53501ca166c48a803c8063015c853803101aa42ba018c03104ca42b42448033047a072446f92150c56005c7f64033806209948568057214e00547c681912136005c7f685610a6a42e44978268806300c4857805701aa429a018cecd04ca42b42448057214e064484d80311fda158407285350c5642e446688cf11a6238493c92730392415c1c1834d058e07e408d8117032a00cc4e883970e3900c613290ad00ae429c76681912136122412483a1047a07240ba88df242a102400e8031006e13a47c643a184ca42b41248057214e064484d8489003a3e3412583a1216e164c33b90b908a2166c93243a1891214cc25a86b1125e42e20c8c48900463fb42b080e50a6a18ac85c88cd119e238493c81c920ae0e0c1a68191058e42dc08d84330fd90c1e46988e7060d0e3e42180ad13a1015e1328057071e42b40cd8067002a3e321c7c26500ae42b40cd806700c63e3479a8069047a0d7c28c8af10bfa0c9c379424980ce00747c6419b8a320ffc30983fc819b00241c74057a15e033413290ad2136066c02b8fec83371224075853507260b4c2cc819b00c620942c890571e6a06543aa4057a16209948568489003a3e341258057216e207433b892508861b0c46f8248872f018c79a43938a6a26421c5c2cb24da233446f8306862316e447140cda162094413290ad019a019c18841a18a6a06821bbc0e301d6008c7fb43158a661d62150c4fd10b9097603c835f086a0e9412e426584ca0a840eb852324163cd41d790af01d600645558ecd0cfa002485b85330eb2017c188c01f1f190bee3bf899a84cb0994853409d85f6027216fc07906be10d41728077074a153c3a542dda18e19a486142a184ca429c84d90b3005e42e40eb867d216e0b541d790af01d614cc522854884cb0cbc0eb424f84ca43da0ebc251216104e65198ff8816311d42b481390c66079c0588435049e075a132c66921f9094633490b4849f12a44354205891e092c39e41e788ea))))) (q (q (q (ReplayFast.packedGroup 6 0x71c23a81270cca087e131829a84071a8c0938901094e01ca0f1c1f30122078a0fdc1f30581029629a82d3007e227c479898b24d2029207ac06310a101fe41481fb01ea080c11982c1043e43fc334902320f601fc8b2421fa1fe166c10f81dd0cd2408c7af80630065087e00a810b030e0b8414f82bd1342212c2fe81b509fa274419886691532451a102c0150216061c170829f057a2684406884b0bfa22940da84fd24b223c40b6420382160acc1f581ef05c2071c04383fb07fe107427e866920461b348b241fb803a0b0207ac021058102ee05d80f504a242bc001801d13861074855803101fe164431b8fec81eb02ec12890b90cfa42bc4e1841d0a46000c07a90e921b2292c29988cf003a0cbc7fa8513217d03d64e1841d0006166c85586370679014e07a80530c6503d611282b303de071c13c824101ea0a5c1e1813b06dd07260e483fb07fe148421b41c988e611bc21b84b0819b221c452898a8127024c00180cd03e620a40f981c903e2024c01a90ff0186042c0fd8669231e459429983dd040a451c8c482b3164614c40f781fd838e09e417080f502460a5a01ac1f30216016c51581fd0a3a11bc01a87810bc107260f9882903e2024c22081fd03e619a48c781c922c907f606181f30216016c5158025065a148426c848103360acc0f7808705c1033604980cd000505a68f991d71e2e3dd412584ae819b07cc0fd816903fa080c33b88290126030c075821f0cd245c48b28ef12312123c221824b11e603347af80b124160a8483d421f81d6024c061866922e2459477885311ebe017c004815505061d6400381de8407226494441fd82d207cc04890fe82d307ec0f9889902d20774334914722f600f603380eb00790776334916482d3019c0ee816910510776012806703ba06f407284d281871b5c0618085114507ee11981f38a46270c52f853905861a54191873483c7042c33c842b00b628ac0cd851d006a11da0eec6692365075633491a8837319a482241ab8cd246f2048c05b0a4201bc0b08090834f07ac11381828337042c33c801b0856016c515802513861474290820906061c3c19687810292136434e899d0d96120418b8281076a1b1c4b8841b00ea0cdc30f83ad0eaa02f20cbc013090d063633b83b8830b195417d410d837229aa005c10d00150536004814c82f3080c3c641758c9e06320b7c49f049d059e00082748273042c12c410d80ca07ea085c22b02f1041e00f8000820b20044de40e18dfe497a001c0031f19036e32181aa81931a9403640038006030685581d70ec204a205dc76103ad028e01281870776006c19082e0813f016c2908a2b06ce0cb437a8480813b061c23440918aae032a001c003215e000484d81d70996024401790ac812304a404890ad006219d40eb86a3126a429a048c1d70cfa42b407581d70062125c20790b7062a0dac52640458c76221a021c3670061001e29382c7000e093440b82cb017601042018045008607cc0998a6101450106163805f0012001c12680bb019a1ab40f98195149e0102039c46f08e6003e19a865900ed000e09483af0006004c504400382520004001800f005e170c851816f1381003e01880030d4604a4039800f0e0a1e3a039c6ff0a2e05bc333833f05ca05742c08266801f003c0018129131e14643c6920b05be1eb482b8a4d0121003e01880030d46497c38686ff05b9000e03981288003000401383e7000604a404e800f004e027a04ec21f0251003e000800f1f1901fe0348032801f0004857800f000242da007c027001e00040018405018201fc04e80e5032242b2060c0030002003c0138185092e030401181388183103c00c80e501810276011809c818342ac5268314813b3fcc800855f1fe901fe00090aa801f00040188432800307f40008a708017279c7c340018006002c000870d096a09dc094898101b60d92005c0030002002c011870d0851002e33980030002003c0608527013a040403f800a81830bcc1648361034e222a03fc00300021c3413b84ef00ce059c00192270b220302005c001013a000c007801905e609dc386823d0ab60194070852700fe45bc777800b051101fe03f800b021a066c774409d80060004007868505e6074424e877506c9003e51782770002004c001853b001e110424586bf04c2233c93c80c90ce6004c080853b0db616440ba83d311220e3423081d50e1a041c08581e302ce122c29d87d5074a0274634810501e22a32085c2890216059e1ed9154821714ec1d2810b0139041e535915a8193004c130853b0202000c0b392d3020e08f4263819706862e4c5c682c70e76203c1648b9106521ca433d86871121003e339866d001e07f48e4409d891e1f545c9400f84ee000c00081d1001e17140ee9152801f454c29d819f001e460411a88cd119e19c44aa887901920b1c1648331105a16440b79182801f47f404e90991ef6003c1eb42778ce60004001866d00261c341ed91c0843f035400141fd8006035400040c19122130c2ee80f30f0d02764698234800304a4217809d0032002c060800b000207f42458490813b28f421784010006027413b809f8e0e0bcc0e0809f043e1b8414e85b10bb601d42ca839f1116480c34a8691077a0e1213bc97b085e027413b8003080a008c1bb9027204a157c80d437781ca14d41d5898084ef) (ReplayFast.packedGroup 6 0x1a94034810b147600f432287810b7a190c168829f057a246403f83c70fd609045098a3903d60cc4307839d0cc6083434986e30176233c469923d24e607dc48e81f1082220e422c91f68177102c2048527090a189a049c1c701f901b63528069021628ec01e86450f0216f406182d107f601b447e85bd0c861a9403f87eb142628e43078663133a129c375407f869e01d43d7822703d609f4331869880db0f0c15e8947070204e447787ab0cc61f9c4ce40698dfa270c2728a5e806700cc28c83af00da29ac153846100fe024c00e8015021a020c034829f0176004c074410d8bfa2684578406980da00cc535851900fe024c00a801d0106268407b88ed03d60af415c82a7017a0efc0f8830308ea0f6c1fe841d09ae11841d7840710961a4c0dd81ab10160eb41228789110e2344917840b0812149c3a5859101be1224225806920f1024e019806d14d601fc28c83fd09ae118415383af002607c420380930a9e1d2c2dd8083053e043407480bb806629ac03f847501750436019806d0a320ff453584d700fe101c0f880930a9e1d2c2dd8083053e16440808475083a118415383af01be1304449844b11c648f47c38091026a3eba06fd171016319a48b6408394d607bc476924080ff0434019806d14d614641fe83bf054e135c03f80b106be0f6c33183af01be056c09380130bf203f414f808308c202ec074d07301d245a205dc3e301750436019806d14d614641fe83bf09ae01fc058835f07b6198c1d780df02b6049c3ee80130c8615942fc80f7024203f415e80830a4e018420e8461021a102c35a88d3090a49cc05b8245142a1e220adc51907fa29ac26b82a7003a074c00781b70b760dd40b984f5073605ec05b410d806601b4058851907fa29ac1d7808300fe10741538177024e1f742fc852701fa102c14f88cf247a440409a9174813b07748b0407f806614641fe8a6b09ae01fc04181f1013a120404985f9024a03da074c0e903aa4692074c7bd121a04d205dc01323aa19a40cb40838a320b944c7873301760b7c249407f818601b603680d5006501b601983af016201b4074851902b6007403f83cd093608f4009807907fe107423084170106149c0bc8e530f7a237c90a840b2155020e01980b100da03a428c83af02b6007403f83cd0936153425f83ff06be104c041841708c201e421a8077047a1d2c0868619016e09140bc816f1ca61ef446f920913ae3fb20adc03300da03a404e851900260d7c1ff83bf07be209a04ec07914d6135c04e41278a321ccc05d801d092503a628c82e5003a263c00a807f033e02ee1e6873303260c9c07e40b18e2a00ca04eca6b17521d2a036c033075e14640f8809305be01b2049c5190f5a004c014407f875e14641bd84f3041101b60018013089e000c49d835912c900fe8d591ef1e26475482180eb0a6a00fa019c06d03b201fc019406d812602741b2836b00d9027619783648123405400e8f9c80db01b4049866d06ca450c8bb8eed22c2270c33e8211083a01be176918480db10ac4e1809d00de0584036809101960cb41a98966813b28ac230805b09fa10ac4e18025003600840f880b10176027411e815b099244fc7d191750dda406a05dc05b0a4210ac4e18a2b003600841ef84810f26136406583191742059c196877d0e8a18140e083850d4d02c602d85210a3a10ac4e18a2b0cf2006c01080b1078a0f541e682ad05c6095c11f832d09b2125450c800f0902210c1da835501960a6c332897c816328ac33c801b017634fc05886a704da13640658319174218140b38384817719e400d842b065a1e042cb40b18cf234fc2ab86a7076a032a01fc2d3007e227c479828b0e3e1312046ca1b071a3ea2039c00904ca0ecc244907880a744fc7a88ee3017641ba01acf571dd2001c7d140338066014c01a803d00e645848c3914322ee407c07582d30a6a1abc4ab842320ee16fc101918104d23e9c2548015036e00ec0b6826f016d01ce0198053006a45848c3914322ee0f748c28677002e3bb400e8fa7000e3d6c29880b1241646041779076800f03ac02f8006807b01cc1fd83ff086a0cd2003c00902aa001c3ac403380a600d401e9161230e450c8bb916d01d6007480f803305a6195c03182051eb500f6029803522c2461c8a1917722da00f47d3405383e203a4029810b011a0074093408d83e203a4029810b0336199415981ed03de02340fe40e9806a0acc08583eb01d245848c3917722da0074170901f038e00cc0c386568357199433182550fe61b8a074c899006a45848c3917722da3e9c2af9184806b07c4074803503c50186030830902ed066e159821e81d300940f880e9230d052626884bb1f4503a621589c3006a016c2908a2b0042042c8bb819b029212041ef826d09b2172c06583190e8a18140e086a7070a14ac3e6838702e603a432b81bd22d9052600d810b00b6147410485210042036418b89710aae212c06587f1095a185431185e10d4e096c3b98149017a1d1c1d640358042226401a40bb80120eca052d0e508620eca049d0b100ff024c03f80ba80a72264159805303d901fe0f9807f03f620a4085801d002a049c01081f3014a19a48a380eb22ca3bc481182d30a6a255c211803f00e641ec44f85bf036e177c14740a58216049c0f981ab01d619a48f39055014a3c82093c2b305c2)) (q (ReplayFast.packedGroup 6 0x1f8403a875d05f226345de8388808f22f42bd83e905d9010e37e86770fae1dd428f872f00ea1f943df875d0aba015a01cc0eb028a0b6201ac00d03c100ce33791d6805f01ec003c033016600bc003803300560302017c03301fa0b449468035004200d4017803301fa010c0648038808710ac33c810b00b614743c0801b004a0824515832d09b20cd42908971133a1f4442586a1076a1f9c0658859066e0e6c3d54039806a00cc07e802f065a0094515801b013e22ec0a4803905aa1abc07180eb203900be0198505006600bc07e80350cee0d9c0c6810b0e06006c02d802501b20c5c290820912e2155c3f1884b01961d9430a839904e100d601980fd000e0272017c03301fa20ac017803301fa001c010809c805f00cc1b38007031a19dc061810b01d600cc07e809d00b628ac012852107be120410481df1196136445b82d30196089c357852715020da2003c033005600bc01886a1096e00bc00380330056429a017c03305a2001c07e928c800f001c019802b00621c8c01581d6801f061c062803f066a24e40074007806603f40748033000e00bc07e80351055010600e8187018a00fc00a8335021900fe23c8750806b00cc1b380eb01fa00740ef810b11520634169853504121abc4ab808706d100be019802b005e03f43918030805f00cc0158035026e001c01a8015006600bc0158043216a394c1cb816f0cd210c408c40358066001c01a8157007d00e67b0902500723bca01fc007003a005401f807f0f4a038c02080cc807f02ec01983670a0a20ac003801d002a011c1428401007e018c029cf5f0cd23d6a01fd0ff007d011e0758007003a037c0ef839300e500d60198035047a00bc01590b5215e011c1e48b24808f19a40524043806600ac0214035806a03a2020c0410cd23de407a8f1a80833ddc07a8f18806b00cc282803306ce018400380df002a20ac075803520f23d740238eee806b12240d08035003a407a01ac1cd0cd23d7c0c0907a800f07c4019802b000600d420080070216030c0d38029007b08e40d280c703622742003c0330056000c07e8007007a00cc015800305a203f4121403d83e200cc015800301fa001c01a8401008200f4019802b00060b4407e8007006a010402991411ea2452445888cd11c2088c8a14053806600ac00180fd05a24402020c0330056000c07e82d108020d9c2718041006600ac001836705a225641f980fd018644041c58f51118a3b8a020c76308de01a425c865e800f00cc0158003006a10040f8806d007a001c0158003014e0f74029403d8186042c16885c9007a197c014861b0c4605cc0b6834b038e03b43a6400780da00cc01580030186042c020882b053e0f740e382e11ec2001c7794041811a0c1c453927313160d6427e848b1056077c1ee80eb0ca220347b08ef30a4e0102036c1a3006600ac00183670cee1f0c38180c300d901fe8f5866923d101b633b882b01d61004036848b06b2207427e8887124a1944312852703be26947ae80071ddd01b60588168806b01fc019802b000600d4168885300da3e7489f914120de117c8a4406d806600d4429807f0056000c1688367064a19dc7ce803305a201b48a0407f806600ac001807f01fb1bf429189c314be0b0c45a407f806600ac001807f01d320ac05dc3dd0127463c334918480ff068c415803306ce19dc3e1806d80da01ce8c48669230101b6221848f11be01b4334907b129645c2036d077129645b2034c7030c8616f43f18a3880a73f5c3348fd4808f1674039403580da00d420e8069006600ac00180c305a2014c03f808d0f96122c18388cd24e6229c470898b0126011c7ee40939766252c77580091eb102368b583dd22e501fe7d283dd1f5901b601980690056000c06182d100a600cc0158003018600d403682bd053e1c0c03483670cee07c4192843500c20b4420080df00fe0ffc27e8521066a1f8c0148559008e1d9407382c721e60a2c13888a50b22496440e84ed1f4901fe20e840108c205f41ac87fb1f5101b633b843503de07b40498279042a1a5429083350fc62b3c36c87aa806b00cc015800307fa148428e83fb138601a4061810b03e20f7c24085cd09b201b401a87810d3e1a5c33086630f5e0e043e8403580da00cc015800307f60ff42908069090213641ef85cd1386042c1d08227006a0af421d8270806b00cc015800307f60d9c03683fd0a4201a41ef85cd138607bc494848109b20e84113824106b64a040e181c7097a147409680c302160b443c18053006a0b82029c053228100d60e380350296011e7c38ec71e5a001c83a403587f611840308047050e221c917803500fe1fec4498fa880ff00d404684030891011e08081f104b60fec2308061008e328464c8c29035a2d92023c04700fe00d601a916a80ff0234201856d195232ac2ff871b0bb20412036c0330056000c1fd83fd0a4201a424084d90a3a0f7c096846109fa018406182d1080207c4198860f00da43cc1a783c7073a0e7c120838503d607bc106829f01e200a4098852700fe14242068357119a0fcc47084491f6901fe0f8807f113e2294904925903ee236443f407f882215cc83a406d87860af409c406983e200cc015800300da00f42de86430d4a01a4061840100fe07bc0f68093125209e40be87ab0c4218c203fc1f1006600ac001806d083a) (q (ReplayFast.packedGroup 6 0xac40b280bf107e01d403f814a817f1c2c14a814280ff0584078844100fe193432a858d121101fe0b080f1030e01fc0b68155002a06bc209407f82c203c408f80bf02c203c409b813b056e443c08881870826007403f411f888205840b2811f0c8e076a08fc5eb00ee172c23c811f070505960b080f105620ab409d81370222061c3868391106222443a4883f024a16ec03a872b00ee052c00a8479019d05860b085fd0a3204e20b0c5fd02c20ac408885f102ae2c120b0c5fd088205540b082b1055a061c28e803f00ee03140db814302da0d1c30a807501a2287c13980b682c30adc15882ad030e0514292883f0caa01d40adc47d0295023e0478157829608fa0aac13702760adc0a9d10f022201fa0a6c14d0389047e07881870522244c4e885eb0c32047c23e89370caa053600a84128297061c045827b160905160c3870b0e02050c14a834715e20eec2c485250c86193c2f485f107b2276c0454143830e244c4e886190b9619342f485eb0bfa022c08e8049082504ee0038139822204a209bc111020d04d628c846c826744dc88741278092210a08bc49b030e2bc42fe83c306e215d409d81048203061c43382fd06420c741dd40c1a242443c08091290ac612cc0609117069a1c2c1c1883f17320c12060c0e502020a1416b830306d204cc30680c1022e322c957871911e61eca090c0c90411046608c8120821744b4174912d01ea042a090d1310cd244b208cc11902a6428208cc0f5067504460c382b303da0eec0f7832b034a0d1c4338296821719a4898410582e2050c0b540fd81fa447c246912481fb123c245912e80e303f400082ab056a0abc08282eb05e601d433d8070820b000415a82af05560384000867b043a23940388741015201d41298a7f0666040e32a8781109d03f626a800081c30aac17987070dc217bc14e40c18a6e0382050c0c1014225e400180f581fa07ca076c18715e20eec2c485250c86193c2d983d9023a1e1a074ca6b0a32074c0e540cd819a0002070c2d71221036605280a6819f1da400140a181423e62066c2ab05e6130c2f782c880570034015800281971f6488440c9864e4a12060c4671f3102ee083909a8163448c3349126814319a47cd409f8ce219b489c40998cda448a02cc0672472016204ac47900ed02460068128811b0034043c007025102060c3811b0b8a11ea03fc671000501c611381eb04fa02a2037ca31052d01b60dc904280c729f42e540458cc20eda01ac075034a0202008c011229900be35180e0801b01140068035005e02941358a5b0a360b0c10d406181c6039c7f04045806a0114017405b8a9e06cc09840578a364a1c52f826b010e1bfc178837f14b5011e28d82c30cba049407d40458586071c043403981ce1bc201ac035005a00ba01ac007006a45444478035805e297c10682c3000e011c89d8035002e405c00d804f229a03ec27e8044806b001c023913b01d600340178a5f041a0b0c01a8039202e0b4c0fc8887110a496491e828f0662107c2aa805b0042453429a8395008900e61618035001a001c012914d0832456402b86650071016e7cf81f11ea6017c17a80610d72265c44384ff03ed011e0178949006a033c4248a5f041a0b0c00680170cd600947769161083210840374035805e00b4031800702c600340178035058610643598a5f041a001c04c805b008e0f2c01080a1013d016e075800d0586106452f820d000e456c8ac859b05aa07e40a2888511f648f402d828f09fa2bc420f4035806a018e0038070806b00bc16186b300da4a1c11880070176166c01a913b1ea20254771846500c61e8446e88e71076208c03e80e5012100d6036802f05861acc05d859b14be0834046803500c601fc0a481651eaa108418f801d1e4d00d600382c30d66166c046803501d6030441189bb11f602c47b040c1a4721e82046c0eb05861acc0038f531dca0444151808d11f602c605887d68177297c106928704620034003915b1ec6452c1078ef508ca018c07588710fd23ebc00e902680db45ac89f80eb000e453c006802f14be083416186b31dd202ec8ae807f083201b205dd16b227e03ac003914f1eae108418f814d203600747d140b189fa016a053c1870ede244a052c2bd047607ba043c51b11010036006800700f61c2428d826b250e297c16182f10e621e6c3458666801b0b44006407380ea031c021c1b513a10036021800d1291010e00682d1000e44ea006c00d111e00340039150801b010c039800d010d02860338102801b008400d86e70cd6297c7768fa7004a083400680670fd2407a04fc0eb00db19ac776806d2309023600382f5046d021e0218021008601cc075808d010e006c003809f000e07c427f8ee51f3e455480b8baf01420b4c2c8907113fa4932043c007099a006c075808700360d9c00381f109fe133417a8779202d027e391807a811b0094021408780c23d4a039c073008501967be80651fb901fe010814880e7001c03986a50b3e01ea02fcf5300be3e7a039c007013101b600689ba80d306940f5406185ea45647cf82d502a90116169804503f100460088f5480af015c8a8405b81d613b2021c02f000e010c1e58a5f041a0b0c37e800700e2011c02bd15905aa15ec299814509fa24fc3cb404394be089c11682c30dfa042c33b87d70eea010c28f831b0e5e) (ReplayFast.packedGroup 6 0x41c037803d00ee17ac02180a6807b006c00181070c9e00f4021c02b0ed100f6000806f0079010601d803f823a0eea01ec5cb014d00ee00d8107004a000c03789d106e60d440158790804b00740128379002a006c0378187007627441f680c5007a00fc0a88335093500f60c3803b02da005403789d107da16d42e48001004a00f400a865501a6104c0458525099e0aec02a80b6807700540c3803b010202b4045403b836e000400d8107002a00940bf8021030e00ec0a68077007e034c292808b0e5205f408d403b8076011400a80250caa00f600d806f030e04d42ea815102b500ee0db8001003601bc0128379002a061c05385cb015a022c186814f026a175428f82bb04fa17f4028858f07e9009600a801b030e007417083d5079a08fa00dc187003600940b681b50076069415c80c9077500ee0128913030e006c0b681b5002a01bc0d783ed068a01040008b05143e4a1c04080750572028a012c01b001a0094943801f02650096012861913a2170400d8015001a01bc0c3823b06a20f1400f801d05c20b0c0994025803600540c380250c9a17a400e8412804b00ec582801b00960344012803d0002172c03b843f0572031c02181a48077006c02580d1007a005400085eb0076172c05289ad00e5012e012803d003600540c3808b0bd6043423e40258036005400081870c9e195401f80d3011600742678413004a14941dd885714bd00f600d8187009616fc01e84710ea100f601e804b803601bc0c3816d01b2011605a865e807b006c00f8015001a16cc0868077087e0b0c05f4025830e022400d82b9034a06d41a480b6803700040378187006a00f400d8089011608ec05385eb008a11f401285bf0eee053c051814103ca01742fe40458bd6191c23885ca804b061c00d808b00de00f4044823b014e17ac11c803508fa16fc0a78583004a04fc09183bb13a20a4c0984025830e006c0458035011201bc01e823b014e17ac23e8025005201fc1e2886705c20d243a04025830e006c045806f007a022411d80a70b7e053c00087b5004a19e453d83c0803700f401a800100de061c02284db010a4a1c06c85eb01460af4031804b003600940264063808a00f403780d90bd6136c01a847c80970114042928709b600f401a800100de061c07682bd0096008c00c804d80fe0f1c06e404b808a021426d804b002e0482025c045010a018c0144045806a00340a5804501ba191c32a80690046081a022c06f007a2c1411d80a7029600d400081870036005c00c877701ae0124026804b00fe04042fe81390a4a161c1528645049201143af839f0625011638780ab008a116a055c45524be12e201ec187007a0304045403d807a005c0c380ab0c8617ac3c340ab88c2036c11c803d030e1ddc0068019221e028400b88ab003600d400080a3057206940638349122627441f7859103520654329847d0232032c26c844b070a237c47180fd24da324c055910709fe1b5488540c181b608e401e801700de006408081870eee003405088ab003600d4000808500921d8c2fe8229023204e42928587018e160c48989d10b22194c3af84b30db6030206dc03d1086018e02581ea807b00d40c3806301b6193432a85a3007a1e1c2e4847c81b7018c034803d81b600f40d34121928a07aa06dc13d05720eea034c0350002061c20987870bd214941618a5f07760cac1704063806a061c2e0816d0c46197c06d4035830e0294031803502ea043432285c1122605b41a581b302420eec15c81a500ea09fc034410d830e04ec19a80770bfa04fc086413b88f2137c0454035814a08a401a834b122616d42e0843707fa057c1fd4063814a01bc053806303ce16fc0e44063818601bc05280010286029c03186470662164400681870b4611840a28af1021a0b0c011813a828b01bc052800102860d440c380a700c6191c2d184610736219c1988591001a148c3a0813b8232443c3ec844b2216440c18891128273190c2f487868237136434f40818c9a17c4209405d810a18a402e400180de061c00081d10b8a020408d8913026f05b400a84a0826b113422840018002146c28c807a824704740d8830b0775047e17f816c809f210c26d8b0480032bc42fe8327030e00044218b05011e136c0b685bb0b5e01dc279847c80032bc42fe8327030e013c000801f003a07d40bf872b00a2084a000c04f15e217f41938187023e000401181e5034a1cac43383490cc6082a08fc04f00de2bc41bc85fd002600a4092865d09360034099404f94f201bc5788379014e16bc2dd85fd030e005400b8049009e0504045807708f201fc1e3823f0223297c03d407f86a20412037c137027201fc1e183cd056206241a0818f023a01ba05fc109221d028e5788bb50775023e08e81871086049c05685d704120f1c388407f80fe04dc0888187000e046423a808e80ff04440518441023e02fc0a2807f1236050c1a083bb068e01d419587010e0e18343318af1047e2c141fb869c817f028c03f83bb030e207c41f80bf0531047e051807f0776061c386880f103e20fc05fc32100e9028e03f8af1027604dc05181352219028e1ea807f030e028c00a801d05c1028e051813702761c040a940a380fe0a64051844107aa0eec48d813b026e061c09182e1002a0284065910b2226441c801848b09c101fe2208187055a)))) (q (q (ReplayFast.packedGroup 6 0x3e8420a8001002645a4839874f0aed005602688e48023109c00990ab000a000c017801500723e84008806b22ba27d41df8f690a32459c1fe801909263b9c07d8009053e1e72008c06b002645748a6801108ca01648b1807507c100e600f802e802b004c1e58013084e42ac017898f00320052017c02f000e0244017c20700530ebc09940218c461e6200ec013220e004c006808880070084001901a802b0b9428c8083033e26843994003802a007475e8849202e290481380032006041c4c780651fba0ce40148009033e3c9a014cfdd00720a7c0414003801a00a4001401d803e010c006802f0076007481d86711fe1007600e80ff0b6e2a3c1af830e808700bc087403b87c62624006837c803b400c00e800d008500be00e83af005e00ec802800d118200c2023c00d07e100ee0e8802f003a19cc02b8030802b008401d8047002a01d4036401580920054061802f028d0126024802f06f901261d780150136000a023c0471ff619cc3389039075e4142023c00d0032403201dc0130d6e406401d8043806200a633980288077003400c90028043008400c803b0086408403a88608087008401d801d000a3af41678067003e3df2010c021001a211c01dd017075e077a010c10700c60084014d017075e026a010c01d0cde19cc01880751ff900760099018800b00a400e8021000a000401d801901d100ee0718085000a007401d814680530074002808501c600a401dca6900ad00a6006810e803b00740428047001a008c05f401d810a0074006802300520084025804280530214023800d0026008c0584021800a07440428285131e1714009800100760084332815909f2025c1ae8171026e1e1a010c0e3000a17141358285010a00ec4c7800d00260ea4463802105b6186c4db85650afe213c1f240219592231c2e2851509ea143c096849908ae1f040b680f303de07b445d8013005200640104029845a00a201dc1d10b8a151c01d8ac917560124166807709ea1f040b9816d079e0174077805a809317143ee818b025605b201dc0010b8a199427c84fb025e0494095835d023d0016002825d010a039c1428049001a419c011803a80930214002800d01c6039c0e880571266008c4c4400581ce05dc042800d01c6039c0028fdb043a239400c8a5f1fd200f43378060807b29ac28c835f11da104a002c0850116039c011800500ae0034887803d14d601e4230841d11260074050403d801a0122002c0230116021400680e7000a02cc01e889b20da23dc4c4408b810a003407180e700263f8c01190688113109c8554085820e021c040c425213501fe338910f075e1da203ac06900e70ebc094406f843a02e407c858506d901a6391805680c7023484d405d85260672028c4dd0df10136026821d0cf602a4199810314a9013e32a8780809b005c51a8333109d012e11080a0802f086433d8016807b419c073803c809319bc8334045803e0332021c00d02150106083909e807f0f541e68241135900f6168911480770184255402b801a429a012c21703d5008633d821d1326205434c401b9ed202a200bca350d31003e33480f5221d000603780171086013c007802500020eec021812713a20f3c06e801b078a00f200dc001002e0eec0938843030e010c027806f001e27441e780dd003a0fb2000c025001e005c0278b05108601bc01f85eb00ee18644e8811512da0f1c0008127007a0372000c00f00de00fc00b804f004a2c142f580770c3227444b683c7003604541b882c5066200042c8829f020e17f427e85230e5200ec0108015132a08bc34e867500560f9a01dc06f001e000400b8025160a00fc02785eb00ee18644e8801b022a0dc416285fd0a4613f41988591053e000c015c673007500960078017160a006c000806f0c9a191421f803f049211d4015804113a201142fe851f0eae00942238182808b01044e88017009610fa020c02b001e005c21f8843003601bc08a837112da0b141e3851f030601242fe402b801e005c21f803f003601bc015838f0bfa04541b8851f058900fe007806f12260dc4053402b8b1e163421f80f10002006c03780170c9a003c58288430f6a0924229838f015e0dc44b6849b073e057442c8184801f005c0278b05005617ac2e4847d001e005c0278b05005617ac2e08077003601bc01f83350bfa045c09f8150807f005c582802b0b92013c0ed402b830e05b40218017005600fc02080450bfa012e193808e808b006c08380030a46027a021c017009e2c144218af1077610fc2f8812700ee06dc0d980dd07aa0822020c02b0036041c067803f830e05b400b80ad108500ae0c3816d002e210c056802a807b0054379403ba2762a648a84025878a0f0c00d800100de0b14051401780364adc0378187004a005c082837306a210b4012801b020e01bc0c38017020a0dcc1a8802b000600ec0a8809e8077005c0c3802500de000400d8107020a0cc41b98351005600fc2308119019600ec2c887870c8600f423e403f804a006c0c38017020a0dcc0ab403d804a000400d810700de061c00b810506e60d4401583310c8e1e1c2c885c90232032c01d846102ad00ee22588e122060ec48854017804a005c01d803d0aea00fa01ec01b12ba006c00b8041007606cc012806f030e0b1403a8785029600f40ba8094807b06cc0a7801b0006) (q (ReplayFast.packedGroup 5 0xa7c013801303d614d44ab88bb1326005c20e83f70c6e182c2c888cf247a203414682c706621d0402a83a702e623b407b401d820e4564070801100f500560ec8107010e1e42009c013002a01040838098802b003488388630139004e00690ab0ce6001c8a64011820e087401181ff05ce0bdc26a82bf06022392005c0231ef900164d7810680070014001800d001619ac85483af04a1002e001800d2162001620b8091000700140018080800b000c0028069221e19a488680038016041c00880190026008c4728003000200f41234013820e004403d800b020e00140118020802301a4002400b854e041a002c013000a0b24407800b002a00340398011002a00341b28030802b001400a910f01aa042200ac013000a203c00883af056a0072002c025002200148a19103020e0054251402580220014487802a803b1da40184013802604a40088013082e00c2009c2a700260044002800d2205004e0098029004a0efc00e402990c6041a00ec011000a058a009c04500590046014801d00220074009810700460054001843c805300740098029008a008c00183bf232a004c4b74029803a041c10e8a5f004b041c10e867b009a00940f4831d015200a402786f8805b006c08340298152014434e401b843a00b402681ea80230b24407800b91b6041a002c00b008e002c00288ac80170014005803100fe021c005c00d000a00a488240058046000e005802f020e087400188e50f720efc0ff807a800700bc0088003000a00e400d86ff0125006e0178107043a07b414f88e50cf6006401a801f000a4474281804d096a3eb401d8953058e1d04365801a8077019c8b94035805e00440018005006a00e616b81070cf608740f6829f0516227c90a8895007100d6017885f020e002c00f88e522b200d401e4033807e07ac0f689470f8e28541e38a0c8017002c142802f020e0064019885f05e900e616b825e801700bc083821d0016001447281ed128e0a7c50a886d12a5002e017801300720f8c01d80430016056437f86e68017002c017404383a20f8c083806f00f500ee01d802e807300bc00580390077007c0a4400b803e002a01cc02f131e007c02f4033802a008610e83bf11ca07b450787c68023004c0088f55006602140178003050a004c00f81d10072000402b874f017a1f24010801322c23e848b49073039e4592010c877037e14fc0104039803216ac1b1811309e900ce0098033229a0ebc04e4015875e0efc00a4033805e004c019915d22c60064009802f003e3e84002885f00b2118c8b04033802600e403a8032807300e400c802e807300440178003050a004c42f8f55003e) (ReplayFast.packedGroup 3 0x47a84017820e087452f802303be041c10e81eb0462009c009801f003214d400b88f512ae20f423081a3071a0094010853101bd00962738ef0804301f4029401d820e0874088400b820e087400e800b00422c8c89d402181d6008c80b80390037009c009400b820e006410e802703d6008c00f80130462006c07580390332002c75e8461032221c480d84751e4d006e083821d0046006c59190148037041c10e801f00461cdc35b867b00360394083802700261cdc7ce8571032213f489f83ff08ea00ca00ec01d004200148a480112519008601186b7050a005c812801103bd005e0758019020e08740f680231342))) (q (ReplayFast.packedGroup 2 0x40740718038800f000c000882a800b000c0008015215e0034008910a800300540008005220a003485440058002001c8868015001e02ea000c00b003a007c00b800100e23e72000c017020e08740138013004619ec00c8005228a40547718001227e14c4351803304024a32000c53501ca0eac01b800920de) (q (ReplayFast.packedGroup 1 0x2002c8ad0001000e15480018006005400090af001a442c4d7800300020054857800d2216006c00180012282001c002917d002a42bc006910b0046) (ReplayFast.packedGroup 0 0x3001a001400188630dce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37561 : (runProg 6 (evenMask 217) (s37561,get4 s37561 0) p37561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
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
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h21 h50 h66 h67 h73 h74 h85 h116 h118
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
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
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s37561 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u48 (R u32 Z3280 32) 48),Z7319,(R u1 Z4 1)⟩,⟨(R u67 Z970 67),Z4931,Z7851,(R u67 Z970 67)⟩,⟨Z1765,Z5453,Z1765,Z1765⟩,⟨(R u48 Z2403 48),(R (R Z6451 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z287,Z3500,Z7434,Z287⟩,⟨(R u96 Z1245 96),Z5028,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z1974 u118 118),Z5683,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u113 Z2614 113),Z6644,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z512,Z3716,Z7566,Z512⟩,⟨Z1409,Z5145,Z1409,Z1409⟩,⟨Z2144,Z5966,Z2144,Z2144⟩,⟨(R u113 Z2928 113),(R Z6843 u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z694 u10 10),Z4745,(R (R (R Z7678 u21 21) u85 85) u118 118),(R Z694 u10 10)⟩,⟨(R u96 Z1560 96),Z5272,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2274 112),Z6168,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3101,Z7058,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3326,(R (R Z7339 u21 21) u85 85),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u116 Z1024 116),Z4947,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1822,Z5524,Z1822,Z1822⟩,⟨(R u112 Z2435 112),(R (R (R Z6475 u21 21) u85 85) u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z320,Z3557,Z7493,Z320⟩,⟨Z1312,Z5058,Z1312,Z1312⟩,⟨Z2014,Z5713,Z2014,Z2014⟩,⟨(R u113 Z2718 113),Z6712,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z545,Z3821,Z7598,Z545⟩,⟨(R u96 Z1445 96),Z5192,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2180 74),Z6024,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2978,Z6882,Z2978,Z2978⟩⟩,⟨⟨Z740,Z4779,Z7697,Z740⟩,⟨(R u96 Z1603 96),Z5306,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2315,Z6286,Z2315,Z2315⟩,⟨Z3147,(R (R Z7109 u21 21) u85 85),Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3385,Z7363,(R Z162 u3 3)⟩,⟨(R (R Z1145 u85 85) u118 118),Z4973,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1871,Z5551,Z1871,Z1871⟩,⟨(R u48 Z2471 48),Z6506,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z359,Z3619,Z7515,Z359⟩,⟨(R u74 Z1352 74),Z5075,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2038 48),Z5771,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6769,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R u74 Z606 74),Z3858,(R (R Z7636 u21 21) u85 85),(R u74 Z606 74)⟩,⟨Z1498,Z5216,Z1498,Z1498⟩,⟨Z2215,Z6062,Z2215,Z2215⟩,⟨(R (R Z3023 u51 51) u57 57),Z6956,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z773,Z4846,(R Z7736 u118 118),Z773⟩,⟨(R u32 Z1642 32),Z5353,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2337,(R (R Z6353 u21 21) u85 85),Z2337,Z2337⟩,⟨Z3181,(R Z7132 u118 118),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3436,(R Z7406 u118 118),(R u1 Z199 1)⟩,⟨(R Z1200 u85 85),Z4999,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1924,Z5610,Z1924,Z1924⟩,⟨(R u113 Z2511 113),Z6592,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z417 1),Z3665,Z7538,(R u1 Z417 1)⟩,⟨Z1388,Z5109,Z1388,Z1388⟩,⟨(R u112 Z2076 112),Z5836,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2834,Z6817,Z2834,Z2834⟩⟩,⟨⟨Z644,Z3875,(R (R (R Z7655 u21 21) u85 85) u118 118),Z644⟩,⟨(R u32 Z1522 32),Z5255,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2238,(R (R Z6121 u21 21) u85 85),Z2238,Z2238⟩,⟨Z3049,(R (R Z6980 u21 21) u85 85),Z3049,Z3049⟩⟩,⟨⟨(R u50 Z899 50),Z4912,Z7779,(R u50 Z899 50)⟩,⟨(R u96 Z1658 96),Z5377,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2361 48),(R (R Z6402 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3248,Z7297,Z3248,Z3248⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u112 (R u96 Z3306 96) 112),Z7325,(R u1 Z36 1)⟩,⟨(R u67 Z982 67),Z4935,(R u67 Z982 67),(R u67 Z982 67)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5466,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2407 48),(R (R Z6456 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z3506,Z7451,(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1275 u17 17),Z5033,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z1989,Z5694,Z1989,Z1989⟩,⟨(R u116 Z2662 116),(R Z6676 u118 118),(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z522,Z3733,(R (R Z7570 u21 21) u85 85),Z522⟩,⟨Z1413,Z5152,Z1413,Z1413⟩,⟨(R Z2162 u10 10),Z5978,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u113 Z2936 113),Z6849,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u74 Z703 74),Z4757,(R (R Z7682 u21 21) u85 85),(R u74 Z703 74)⟩,⟨(R u32 Z1574 32),Z5279,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2281 112),(R (R Z6245 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3115,Z7072,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z3333,Z7343,(R u67 Z139 67)⟩,⟨Z1029,Z4951,Z1029,Z1029⟩,⟨Z1846,Z5532,Z1846,Z1846⟩,⟨(R u48 Z2456 48),(R (R Z6480 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R Z325 u3 3),Z3564,(R (R Z7502 u21 21) u85 85),(R Z325 u3 3)⟩,⟨(R Z1333 u10 10),Z5062,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2018,Z5727,Z2018,Z2018⟩,⟨(R u50 Z2745 50),Z6724,(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨(R u67 Z555 67),Z3826,Z7603,(R u67 Z555 67)⟩,⟨(R u96 Z1452 96),Z5196,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2191,Z6040,Z2191,Z2191⟩,⟨Z2988,Z6932,Z2988,Z2988⟩⟩,⟨⟨Z746,Z4794,Z7702,Z746⟩,⟨(R u96 Z1607 96),Z5319,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2319,Z6296,Z2319,Z2319⟩,⟨Z3153,(R (R Z7114 u21 21) u85 85),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3394,Z7380,(R u67 Z172 67)⟩,⟨Z1165,Z4978,Z1165,Z1165⟩,⟨(R (R Z1894 u33 33) u53 53),Z5565,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u112 Z2475 112),Z6528,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z377,Z3642,Z7520,Z377⟩,⟨Z1363,Z5080,Z1363,Z1363⟩,⟨(R u48 Z2047 48),Z5788,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2816,Z6785,Z2816,Z2816⟩⟩,⟨⟨Z620,Z3862,(R (R Z7641 u21 21) u85 85),Z620⟩,⟨Z1505,Z5225,Z1505,Z1505⟩,⟨Z2223,Z6076,Z2223,Z2223⟩,⟨Z3031,Z6960,Z3031,Z3031⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4868,(R Z7743 u118 118),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1646 96),Z5358,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2341,Z6360,Z2341,Z2341⟩,⟨(R Z3205 u118 118),(R Z7147 u118 118),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3445,Z7414,(R u1 Z212 1)⟩,⟨(R u32 Z1215 32),Z5004,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1943,Z5631,Z1943,Z1943⟩,⟨(R u50 (R u49 Z2527 49) 50),Z6602,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨(R u1 Z424 1),Z3671,Z7544,(R u1 Z424 1)⟩,⟨Z1396,Z5127,Z1396,Z1396⟩,⟨(R Z2105 u33 33),Z5862,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2838,(R (R Z6821 u21 21) u85 85),Z2838,Z2838⟩⟩,⟨⟨Z660,Z3879,(R (R Z7659 u21 21) u85 85),Z660⟩,⟨(R u32 Z1532 32),Z5260,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2242,Z6128,Z2242,Z2242⟩,⟨Z3055,(R Z6987 u118 118),Z3055,Z3055⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4919,(R Z7798 u118 118),(R (R Z931 u81 81) u114 114)⟩,⟨(R u50 Z1726 50),Z5390,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u112 Z2375 112),Z6418,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3252,Z7304,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3318,Z7330,(R u1 Z42 1)⟩,⟨Z992,Z4939,Z992,Z992⟩,⟨Z1797,Z5480,Z1797,Z1797⟩,⟨(R u48 Z2411 48),(R (R Z6461 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R Z299 u66 66),Z3514,Z7465,(R Z299 u66 66)⟩,⟨Z1281,Z5042,Z1281,Z1281⟩,⟨Z1997,Z5704,Z1997,Z1997⟩,⟨(R u116 Z2672 116),(R Z6686 u118 118),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R Z533 u3 3),Z3759,(R (R Z7576 u21 21) u85 85),(R Z533 u3 3)⟩,⟨(R u32 Z1424 32),Z5164,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2167,Z5986,Z2167,Z2167⟩,⟨Z2946,Z6856,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z715 74),Z4763,(R (R Z7686 u21 21) u85 85),(R u74 Z715 74)⟩,⟨(R u32 Z1579 32),Z5289,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2295,Z6258,Z2295,Z2295⟩,⟨(R Z3128 u57 57),Z7086,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩⟩,⟨⟨⟨Z154,Z3341,Z7351,Z154⟩,⟨Z1095,Z4958,Z1095,Z1095⟩,⟨(R u116 Z1852 116),Z5540,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u48 Z2460 48),(R (R Z6484 u21 21) u85 85),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨(R u67 Z333 67),Z3589,(R (R (R Z7507 u21 21) u85 85) u118 118),(R u67 Z333 67)⟩,⟨(R u74 Z1339 74),Z5066,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2024,Z5743,Z2024,Z2024⟩,⟨Z2750,Z6734,Z2750,Z2750⟩⟩,⟨⟨(R Z561 u73 73),Z3830,Z7609,(R Z561 u73 73)⟩,⟨Z1466,Z5201,Z1466,Z1466⟩,⟨Z2202,Z6046,Z2202,Z2202⟩,⟨(R Z2996 u114 114),Z6936,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z762,Z4807,(R Z7713 u118 118),Z762⟩,⟨(R u32 Z1628 32),Z5340,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2329,Z6308,Z2329,Z2329⟩,⟨Z3157,Z7118,Z3157,Z3157⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3422,Z7392,(R u67 Z176 67)⟩,⟨Z1181,Z4985,Z1181,Z1181⟩,⟨Z1900,Z5576,Z1900,Z1900⟩,⟨(R u112 Z2479 112),Z6564,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z382,Z3649,Z7527,Z382⟩,⟨Z1372,Z5087,Z1372,Z1372⟩,⟨(R u112 Z2061 112),Z5813,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2822,Z6796,Z2822,Z2822⟩⟩,⟨⟨Z631,Z3867,(R (R Z7645 u21 21) u85 85),Z631⟩,⟨(R Z1514 u85 85),Z5236,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2229,Z6092,Z2229,Z2229⟩,⟨Z3041,(R (R Z6971 u21 21) u85 85),Z3041,Z3041⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4900,Z7764,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1650 96),Z5365,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2345,Z6366,Z2345,Z2345⟩,⟨(R Z3210 u118 118),(R Z7163 u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨Z261,Z3454,(R (R Z7424 u21 21) u85 85),Z261⟩,⟨(R u32 Z1221 32),Z5014,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1954,Z5662,Z1954,Z1954⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6622,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨(R u74 Z501 74),Z3680,Z7550,(R u74 Z501 74)⟩,⟨Z1400,Z5137,Z1400,Z1400⟩,⟨Z2110,Z5872,Z2110,Z2110⟩,⟨(R Z2865 u52 52),(R (R Z6826 u21 21) u85 85),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3884,(R (R Z7664 u21 21) u85 85),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1546 96),Z5264,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2249 48),(R Z6150 u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3077 u52 52),Z7000,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z936,Z4923,(R Z7810 u118 118),Z936⟩,⟨(R u50 Z1731 50),Z5403,(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨(R u112 Z2385 112),Z6436,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3256,Z7310,Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3322,(R (R Z7334 u21 21) u85 85),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1017,Z4943,Z1017,Z1017⟩,⟨(R u67 Z1810 67),Z5508,(R u67 Z1810 67),(R u67 Z1810 67)⟩,⟨(R u112 Z2431 112),(R (R Z6466 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z310,Z3531,(R Z7482 u118 118),Z310⟩,⟨(R (R Z1304 u73 73) u81 81),Z5053,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2006,Z5709,Z2006,Z2006⟩,⟨(R u116 (R Z2676 u114 114) 116),Z6698,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨(R Z537 u3 3),Z3763,Z7589,(R Z537 u3 3)⟩,⟨(R u32 Z1431 32),Z5184,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2171 74),Z6004,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2962,(R Z6864 u118 118),Z2962,Z2962⟩⟩,⟨⟨Z736,Z4774,Z7693,Z736⟩,⟨(R u96 Z1599 96),Z5302,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2311,(R Z6276 u118 118),Z2311,Z2311⟩,⟨Z3133,(R Z7102 u118 118),Z3133,Z3133⟩⟩⟩,⟨⟨⟨Z158,Z3359,Z7358,Z158⟩,⟨Z1133,Z4969,Z1133,Z1133⟩,⟨(R u116 Z1858 116),Z5544,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u48 Z2464 48),(R (R Z6489 u21 21) u85 85),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z353,Z3615,(R (R Z7511 u21 21) u85 85),Z353⟩,⟨(R u74 Z1347 74),Z5070,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2028,Z5748,Z2028,Z2028⟩,⟨Z2795,(R Z6743 u118 118),Z2795,Z2795⟩⟩,⟨⟨(R Z591 u10 10),Z3854,(R Z7624 u118 118),(R Z591 u10 10)⟩,⟨Z1485,Z5206,Z1485,Z1485⟩,⟨Z2208,(R (R Z6053 u21 21) u85 85),Z2208,Z2208⟩,⟨Z3005,Z6949,Z3005,Z3005⟩⟩,⟨⟨Z766,Z4818,(R Z7725 u118 118),Z766⟩,⟨(R u32 Z1633 32),Z5346,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2333,Z6322,Z2333,Z2333⟩,⟨Z3167,Z7124,Z3167,Z3167⟩⟩⟩,⟨⟨⟨Z186,Z3428,Z7401,Z186⟩,⟨(R Z1196 u85 85),Z4994,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5586,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u112 Z2483 112),Z6572,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z401,Z3658,Z7531,Z401⟩,⟨Z1377,Z5103,Z1377,Z1377⟩,⟨(R u112 Z2070 112),Z5827,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2830,(R (R Z6806 u21 21) u85 85),Z2830,Z2830⟩⟩,⟨⟨Z638,Z3871,(R (R Z7650 u21 21) u85 85),Z638⟩,⟨(R Z1518 u85 85),Z5248,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2234,Z6108,Z2234,Z2234⟩,⟨Z3045,(R (R Z6975 u21 21) u85 85),Z3045,Z3045⟩⟩,⟨⟨Z883,Z4906,Z7774,Z883⟩,⟨(R u96 Z1654 96),Z5373,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2351 48),Z6396,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3233,Z7293,Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z268,Z3462,(R (R Z7430 u21 21) u85 85),Z268⟩,⟨(R u96 Z1238 96),Z5018,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1963,Z5669,Z1963,Z1963⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z6636 u118 118),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3704,(R Z7560 u118 118),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1405,Z5141,Z1405,Z1405⟩,⟨(R (R Z2134 u73 73) u97 97),Z5954,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R Z2890 u118 118),Z6832,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z680,Z4734,(R (R Z7669 u21 21) u85 85),Z680⟩,⟨(R u96 Z1556 96),Z5268,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2260 48),Z6160,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3082,Z7019,Z3082,Z3082⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4927,(R Z7843 u118 118),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5417,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2389 112),Z6446,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3261,(R Z7315 u118 118),Z3261,Z3261⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u48 (R u32 Z3283 32) 48),(R (R Z7320 u21 21) u85 85),(R u1 Z5 1)⟩,⟨(R u67 Z972 67),Z4932,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨Z1770,Z5454,Z1770,Z1770⟩,⟨(R u48 Z2404 48),(R (R Z6452 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z288,Z3501,Z7436,Z288⟩,⟨(R u96 Z1247 96),Z5029,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z1976 u118 118),Z5684,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u113 Z2615 113),Z6646,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z513,Z3719,(R (R Z7567 u21 21) u85 85),Z513⟩,⟨Z1410,Z5146,Z1410,Z1410⟩,⟨(R Z2158 u10 10),Z5968,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u113 Z2930 113),Z6844,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z695,Z4751,(R (R (R Z7679 u21 21) u85 85) u118 118),Z695⟩,⟨(R u96 Z1561 96),Z5274,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2275 112),Z6236,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3105,(R Z7063 u118 118),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3327,(R (R Z7340 u21 21) u85 85),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u116 Z1025 116),Z4948,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1843 u52 52),Z5526,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2436 112),(R (R (R Z6476 u21 21) u85 85) u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R Z321 u3 3),Z3559,(R Z7496 u118 118),(R Z321 u3 3)⟩,⟨Z1316,Z5059,Z1316,Z1316⟩,⟨Z2015,Z5714,Z2015,Z2015⟩,⟨(R u113 Z2719 113),Z6715,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u67 Z546 67),Z3823,(R Z7600 u118 118),(R u67 Z546 67)⟩,⟨(R u96 Z1446 96),Z5193,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2182 74),Z6026,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2979,Z6887,Z2979,Z2979⟩⟩,⟨⟨Z741,Z4784,Z7698,Z741⟩,⟨(R u96 Z1604 96),Z5309,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2316,Z6288,Z2316,Z2316⟩,⟨Z3150,(R (R Z7110 u21 21) u85 85),Z3150,Z3150⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3386,(R Z7372 u118 118),(R Z163 u3 3)⟩,⟨(R Z1147 u118 118),Z4974,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1873,Z5560,Z1873,Z1873⟩,⟨(R u112 Z2472 112),(R Z6516 u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z360,Z3620,(R Z7517 u118 118),Z360⟩,⟨(R u74 Z1353 74),Z5076,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2039 48),Z5776,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6775,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z616,Z3859,(R (R (R Z7638 u21 21) u85 85) u118 118),Z616⟩,⟨Z1499,Z5217,Z1499,Z1499⟩,⟨Z2217,Z6064,Z2217,Z2217⟩,⟨(R (R Z3025 u51 51) u57 57),Z6957,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z774,Z4848,Z7737,Z774⟩,⟨(R u96 Z1643 96),Z5355,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2338,(R (R Z6354 u21 21) u85 85),Z2338,Z2338⟩,⟨Z3182,Z7133,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3437,Z7409,(R u1 Z201 1)⟩,⟨(R u32 Z1206 32),Z5000,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1930,Z5611,Z1930,Z1930⟩,⟨(R u113 Z2512 113),Z6594,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3666,Z7539,(R u1 Z420 1)⟩,⟨Z1389,Z5110,Z1389,Z1389⟩,⟨Z2083,Z5837,Z2083,Z2083⟩,⟨Z2835,(R (R Z6818 u21 21) u85 85),Z2835,Z2835⟩⟩,⟨⟨Z647,Z3876,(R (R Z7656 u21 21) u85 85),Z647⟩,⟨(R u32 Z1523 32),Z5257,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2239,(R (R Z6122 u21 21) u85 85),Z2239,Z2239⟩,⟨Z3050,(R (R Z6981 u21 21) u85 85),Z3050,Z3050⟩⟩,⟨⟨(R u50 Z903 50),Z4913,(R Z7788 u118 118),(R u50 Z903 50)⟩,⟨Z1712,Z5379,Z1712,Z1712⟩,⟨(R u48 Z2362 48),(R (R Z6404 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3249,Z7298,Z3249,Z3249⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u112 (R u96 Z3309 96) 112),(R Z7327 u118 118),(R u1 Z38 1)⟩,⟨(R Z984 u81 81),Z4936,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5467,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2408 48),(R (R Z6457 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z3509,Z7453,(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1278 u17 17) u57 57),Z5034,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨Z1990,Z5695,Z1990,Z1990⟩,⟨(R u116 Z2663 116),(R Z6678 u118 118),(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨Z524,Z3739,(R (R Z7571 u21 21) u85 85),Z524⟩,⟨(R u32 Z1414 32),Z5154,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2164,Z5980,Z2164,Z2164⟩,⟨(R u113 Z2937 113),(R Z6851 u118 118),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u74 Z704 74),Z4758,(R (R Z7683 u21 21) u85 85),(R u74 Z704 74)⟩,⟨(R u32 Z1575 32),Z5284,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2285 112),(R (R Z6246 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3121,(R Z7077 u118 118),Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z141,Z3335,(R Z7348 u118 118),Z141⟩,⟨(R u116 Z1030 116),Z4952,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 Z1847 116),Z5534,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u48 Z2457 48),(R (R Z6481 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R Z326 u3 3),Z3566,(R (R Z7503 u21 21) u85 85),(R Z326 u3 3)⟩,⟨Z1335,Z5063,Z1335,Z1335⟩,⟨Z2019,Z5730,Z2019,Z2019⟩,⟨(R u50 Z2746 50),(R Z6726 u118 118),(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨(R u67 Z556 67),Z3827,Z7604,(R u67 Z556 67)⟩,⟨(R u96 Z1456 96),Z5197,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2193,Z6042,Z2193,Z2193⟩,⟨Z2991,Z6933,Z2991,Z2991⟩⟩,⟨⟨Z747,Z4799,(R Z7707 u118 118),Z747⟩,⟨(R u96 Z1608 96),Z5327,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2326,(R (R Z6301 u21 21) u85 85),Z2326,Z2326⟩,⟨Z3154,(R (R Z7115 u21 21) u85 85),Z3154,Z3154⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3395,(R Z7388 u118 118),(R u67 Z173 67)⟩,⟨Z1167,Z4979,Z1167,Z1167⟩,⟨(R (R Z1896 u33 33) u53 53),Z5573,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u112 Z2476 112),Z6532,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z378,Z3644,Z7521,Z378⟩,⟨Z1368,Z5082,Z1368,Z1368⟩,⟨(R u48 Z2048 48),Z5792,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2817,Z6793,Z2817,Z2817⟩⟩,⟨⟨Z621,Z3863,(R (R Z7642 u21 21) u85 85),Z621⟩,⟨Z1508,Z5227,Z1508,Z1508⟩,⟨Z2226,(R Z6084 u118 118),Z2226,Z2226⟩,⟨Z3032,Z6961,Z3032,Z3032⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4870,(R Z7759 u118 118),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1647 96),Z5360,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2342,Z6362,Z2342,Z2342⟩,⟨(R Z3206 u118 118),Z7149,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨Z247,Z3446,Z7415,Z247⟩,⟨(R u32 Z1216 32),Z5006,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1946,Z5649,Z1946,Z1946⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z6612 u118 118),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩⟩,⟨⟨(R u1 Z426 1),Z3672,Z7545,(R u1 Z426 1)⟩,⟨Z1397,Z5128,Z1397,Z1397⟩,⟨(R (R Z2107 u33 33) u57 57),Z5865,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z2839,(R (R Z6822 u21 21) u85 85),Z2839,Z2839⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3880,(R (R Z7660 u21 21) u85 85),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1533 32),Z5261,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2243 48),Z6134,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3056,Z6989,Z3056,Z3056⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4920,Z7800,(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1727,Z5391,Z1727,Z1727⟩,⟨(R u112 Z2376 112),Z6422,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3253,Z7305,Z3253,Z3253⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3319,Z7331,(R u1 Z45 1)⟩,⟨(R Z1014 u52 52),Z4940,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u67 Z1798 67),Z5501,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u112 Z2428 112),(R (R Z6462 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z300,Z3527,Z7466,Z300⟩,⟨Z1284,Z5044,Z1284,Z1284⟩,⟨Z1998,Z5705,Z1998,Z1998⟩,⟨(R u116 Z2673 116),(R Z6688 u118 118),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R Z534 u3 3),Z3760,(R (R Z7577 u21 21) u85 85),(R Z534 u3 3)⟩,⟨(R u32 Z1425 32),Z5167,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2168,Z5994,Z2168,Z2168⟩,⟨(R u50 Z2957 50),(R Z6858 u118 118),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z721,Z4768,(R (R Z7687 u21 21) u85 85),Z721⟩,⟨(R u32 Z1580 32),Z5291,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2305,Z6262,Z2305,Z2305⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7090 u118 118),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z155,Z3351,Z7352,Z155⟩,⟨Z1114,Z4966,Z1114,Z1114⟩,⟨(R u116 Z1854 116),Z5541,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u48 Z2461 48),(R (R Z6485 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z335,Z3595,(R (R Z7508 u21 21) u85 85),Z335⟩,⟨(R u74 Z1341 74),Z5067,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2025,Z5744,Z2025,Z2025⟩,⟨Z2754,(R (R Z6736 u21 21) u85 85),Z2754,Z2754⟩⟩,⟨⟨Z565,Z3831,Z7611,Z565⟩,⟨Z1472,Z5202,Z1472,Z1472⟩,⟨Z2203,Z6048,Z2203,Z2203⟩,⟨(R Z2997 u114 114),Z6946,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z763,Z4814,Z7715,Z763⟩,⟨(R u32 Z1629 32),Z5342,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2330,Z6310,Z2330,Z2330⟩,⟨Z3158,Z7119,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3424,Z7395,(R u67 Z177 67)⟩,⟨Z1192,Z4991,Z1192,Z1192⟩,⟨Z1905,Z5582,Z1905,Z1905⟩,⟨(R u112 Z2480 112),Z6566,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z383,Z3651,Z7528,Z383⟩,⟨Z1374,Z5092,Z1374,Z1374⟩,⟨(R u112 Z2064 112),Z5815,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2823,(R Z6801 u118 118),Z2823,Z2823⟩⟩,⟨⟨Z632,Z3868,(R (R (R Z7647 u21 21) u85 85) u118 118),Z632⟩,⟨Z1515,Z5237,Z1515,Z1515⟩,⟨Z2230,Z6094,Z2230,Z2230⟩,⟨Z3042,(R (R Z6972 u21 21) u85 85),Z3042,Z3042⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4903,Z7769,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1651 96),Z5366,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2348,Z6374,Z2348,Z2348⟩,⟨Z3211,(R Z7164 u118 118),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z262,Z3455,(R (R Z7425 u21 21) u85 85),Z262⟩,⟨(R u96 Z1229 96),Z5015,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1955,Z5665,Z1955,Z1955⟩,⟨(R u50 (R u49 Z2532 49) 50),Z6624,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩⟩,⟨⟨(R u74 Z504 74),Z3699,Z7551,(R u74 Z504 74)⟩,⟨Z1401,Z5138,Z1401,Z1401⟩,⟨(R Z2130 u97 97),Z5883,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z2866 u52 52),(R (R Z6827 u21 21) u85 85),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3885,(R (R Z7665 u21 21) u85 85),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1547 96),Z5265,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2254 48),(R Z6152 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3078 u52 52),(R Z7004 u118 118),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z941,Z4924,Z7812,Z941⟩,⟨(R u50 Z1732 50),Z5405,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R u112 Z2386 112),Z6440,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3257,Z7311,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3323,(R (R Z7335 u21 21) u85 85),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1018,Z4944,Z1018,Z1018⟩,⟨(R Z1812 u97 97),Z5511,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2432 112),(R (R Z6468 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z314,Z3533,(R (R Z7489 u21 21) u85 85),Z314⟩,⟨(R (R Z1305 u73 73) u81 81),Z5055,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2007,Z5710,Z2007,Z2007⟩,⟨(R u116 (R Z2677 u114 114) 116),Z6704,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨(R Z538 u3 3),Z3764,Z7595,(R Z538 u3 3)⟩,⟨(R u32 Z1432 32),Z5185,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2172 74),(R Z6012 u118 118),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u50 Z2964 50),Z6866,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z737,Z4775,Z7694,Z737⟩,⟨(R u96 Z1600 96),Z5303,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2312,Z6280,Z2312,Z2312⟩,⟨Z3139,Z7104,Z3139,Z3139⟩⟩⟩,⟨⟨⟨Z159,Z3372,Z7359,Z159⟩,⟨Z1138,Z4970,Z1138,Z1138⟩,⟨Z1859,Z5545,Z1859,Z1859⟩,⟨(R u48 Z2466 48),(R (R Z6492 u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z354,Z3616,Z7512,Z354⟩,⟨(R u74 Z1349 74),Z5071,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2029,Z5749,Z2029,Z2029⟩,⟨Z2796,Z6765,Z2796,Z2796⟩⟩,⟨⟨(R u74 Z593 74),Z3855,(R (R Z7633 u21 21) u85 85),(R u74 Z593 74)⟩,⟨(R Z1488 u21 21),Z5211,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2209,(R (R Z6054 u21 21) u85 85),Z2209,Z2209⟩,⟨Z3006,Z6950,Z3006,Z3006⟩⟩,⟨⟨Z770,Z4820,Z7727,Z770⟩,⟨(R u32 Z1634 32),Z5347,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2334,Z6324,Z2334,Z2334⟩,⟨Z3175,Z7125,Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z187,Z3430,Z7402,Z187⟩,⟨(R Z1197 u85 85),Z4995,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5588,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u112 Z2484 112),Z6574,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z403,Z3660,(R Z7534 u118 118),Z403⟩,⟨Z1379,Z5104,Z1379,Z1379⟩,⟨(R u112 Z2071 112),Z5831,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2831,Z6807,Z2831,Z2831⟩⟩,⟨⟨Z639,Z3872,(R (R Z7651 u21 21) u85 85),Z639⟩,⟨Z1519,Z5249,Z1519,Z1519⟩,⟨Z2235,Z6114,Z2235,Z2235⟩,⟨Z3046,(R (R (R Z6977 u21 21) u85 85) u118 118),Z3046,Z3046⟩⟩,⟨⟨Z895,Z4907,Z7775,Z895⟩,⟨(R u96 Z1655 96),Z5374,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2352 48),Z6398,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3234,Z7294,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z269,Z3463,(R (R Z7431 u21 21) u85 85),Z269⟩,⟨(R u96 Z1241 96),Z5019,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1968,Z5671,Z1968,Z1968⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6638,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3706,Z7562,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1406,Z5142,Z1406,Z1406⟩,⟨(R (R Z2135 u73 73) u97 97),Z5956,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u113 Z2921 113),Z6835,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z681,Z4736,(R (R Z7670 u21 21) u85 85),Z681⟩,⟨(R u96 Z1557 96),Z5269,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2261 48),Z6162,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u116 Z3086 116),(R Z7030 u118 118),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4928,(R Z7844 u118 118),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5422,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2390 112),Z6448,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3262,Z7316,Z3262,Z3262⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u48 (R u32 Z3284 32) 48),Z7322,(R u1 Z12 1)⟩,⟨(R u67 Z979 67),Z4933,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5459,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2405 48),(R (R Z6453 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z289,Z3503,(R Z7439 u118 118),Z289⟩,⟨Z1254,Z5030,Z1254,Z1254⟩,⟨Z1977,Z5686,Z1977,Z1977⟩,⟨(R u113 Z2616 113),Z6648,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z518,Z3721,(R (R Z7568 u21 21) u85 85),Z518⟩,⟨Z1411,Z5147,Z1411,Z1411⟩,⟨(R Z2159 u10 10),Z5970,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u113 Z2933 113),Z6845,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z697 u10 10),Z4752,(R (R (R Z7680 u21 21) u85 85) u118 118),(R Z697 u10 10)⟩,⟨Z1572,Z5275,Z1572,Z1572⟩,⟨(R u112 Z2279 112),Z6242,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3108,Z7065,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3328,(R (R Z7341 u21 21) u85 85),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1027,Z4949,Z1027,Z1027⟩,⟨(R Z1844 u52 52),Z5529,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2437 112),(R (R Z6477 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R Z322 u3 3),Z3560,Z7498,(R Z322 u3 3)⟩,⟨(R Z1328 u10 10),Z5060,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2016,Z5715,Z2016,Z2016⟩,⟨(R u113 Z2724 113),(R (R Z6719 u21 21) u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u67 Z547 67),Z3824,Z7601,(R u67 Z547 67)⟩,⟨(R u96 Z1450 96),Z5194,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2183,Z6030,Z2183,Z2183⟩,⟨Z2984,(R (R Z6889 u21 21) u85 85),Z2984,Z2984⟩⟩,⟨⟨Z742,Z4785,(R Z7700 u118 118),Z742⟩,⟨(R u96 Z1605 96),Z5312,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2317,Z6290,Z2317,Z2317⟩,⟨Z3151,(R (R Z7111 u21 21) u85 85),Z3151,Z3151⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3388,Z7374,(R Z164 u3 3)⟩,⟨Z1148,Z4976,Z1148,Z1148⟩,⟨Z1886,Z5563,Z1886,Z1886⟩,⟨(R u112 Z2473 112),Z6524,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z366,Z3632,Z7518,Z366⟩,⟨Z1355,Z5077,Z1355,Z1355⟩,⟨(R u48 Z2044 48),Z5785,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6777,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z618,Z3860,(R (R Z7639 u21 21) u85 85),Z618⟩,⟨Z1502,Z5223,Z1502,Z1502⟩,⟨Z2218,Z6066,Z2218,Z2218⟩,⟨Z3028,Z6958,Z3028,Z3028⟩⟩,⟨⟨Z775,Z4854,Z7738,Z775⟩,⟨(R u96 Z1644 96),Z5356,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2339,(R (R Z6355 u21 21) u85 85),Z2339,Z2339⟩,⟨Z3184,Z7134,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3439,(R (R Z7411 u21 21) u85 85),(R u1 Z205 1)⟩,⟨(R u32 Z1209 32),Z5001,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1931,Z5612,Z1931,Z1931⟩,⟨(R u113 Z2515 113),Z6598,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3668,(R Z7541 u118 118),(R u1 Z421 1)⟩,⟨Z1390,Z5116,Z1390,Z1390⟩,⟨Z2084,Z5849,Z2084,Z2084⟩,⟨Z2836,(R (R Z6819 u21 21) u85 85),Z2836,Z2836⟩⟩,⟨⟨Z648,Z3877,(R (R Z7657 u21 21) u85 85),Z648⟩,⟨(R u32 Z1530 32),Z5258,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2240,(R (R Z6124 u21 21) u85 85),Z2240,Z2240⟩,⟨Z3051,Z6982,Z3051,Z3051⟩⟩,⟨⟨Z920,Z4915,(R Z7789 u118 118),Z920⟩,⟨Z1723,Z5380,Z1723,Z1723⟩,⟨(R u48 Z2363 48),Z6410,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3250,Z7299,Z3250,Z3250⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u112 (R u96 Z3310 96) 112),Z7328,(R u1 Z39 1)⟩,⟨Z989,Z4937,Z989,Z989⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5470,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2409 48),(R (R Z6458 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z3510,Z7461,(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z1279 u17 17) u57 57),Z5035,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z1993,Z5696,Z1993,Z1993⟩,⟨(R u116 Z2664 116),(R Z6680 u118 118),(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z525,Z3756,(R (R (R Z7573 u21 21) u85 85) u118 118),Z525⟩,⟨(R u32 Z1419 32),Z5156,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2165,(R (R Z5981 u21 21) u85 85),Z2165,Z2165⟩,⟨(R u113 Z2939 113),Z6853,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z706,Z4760,(R (R Z7684 u21 21) u85 85),Z706⟩,⟨(R u32 Z1576 32),Z5286,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2286 112),(R (R Z6248 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7083 u21 21) u85 85),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z152,Z3337,Z7349,Z152⟩,⟨(R u116 Z1031 116),Z4956,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1848,Z5536,Z1848,Z1848⟩,⟨(R u48 Z2458 48),(R (R Z6482 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u67 Z331 67),Z3572,(R (R Z7504 u21 21) u85 85),(R u67 Z331 67)⟩,⟨(R u74 Z1336 74),Z5064,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2020,Z5733,Z2020,Z2020⟩,⟨Z2748,Z6728,Z2748,Z2748⟩⟩,⟨⟨Z557,Z3828,(R Z7607 u118 118),Z557⟩,⟨(R u96 Z1457 96),Z5198,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2198,Z6043,Z2198,Z2198⟩,⟨(R Z2993 u114 114),(R (R Z6934 u21 21) u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z749,Z4803,Z7708,Z749⟩,⟨Z1624,Z5328,Z1624,Z1624⟩,⟨Z2327,(R (R Z6302 u21 21) u85 85),Z2327,Z2327⟩,⟨Z3155,(R (R Z7116 u21 21) u85 85),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3397,(R Z7390 u118 118),(R u67 Z174 67)⟩,⟨(R Z1170 u21 21),Z4981,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5574,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u112 Z2477 112),(R Z6552 u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z379,Z3645,Z7522,Z379⟩,⟨Z1370,Z5083,Z1370,Z1370⟩,⟨(R u48 Z2050 48),Z5794,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2818,(R (R Z6794 u21 21) u85 85),Z2818,Z2818⟩⟩,⟨⟨Z622,Z3864,(R (R Z7643 u21 21) u85 85),Z622⟩,⟨Z1511,Z5230,Z1511,Z1511⟩,⟨Z2227,Z6086,Z2227,Z2227⟩,⟨Z3035,(R Z6966 u118 118),Z3035,Z3035⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4875,(R Z7760 u118 118),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1648 96),Z5362,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2343,Z6363,Z2343,Z2343⟩,⟨Z3207,(R Z7153 u118 118),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z249,Z3451,Z7419,Z249⟩,⟨(R u32 Z1218 32),Z5007,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1950,Z5653,Z1950,Z1950⟩,⟨(R u50 (R u49 Z2529 49) 50),Z6616,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨(R u74 Z497 74),Z3675,(R Z7547 u118 118),(R u74 Z497 74)⟩,⟨Z1398,Z5132,Z1398,Z1398⟩,⟨(R (R Z2108 u33 33) u57 57),Z5870,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z2840,(R (R (R Z6824 u21 21) u85 85) u118 118),Z2840,Z2840⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3881,(R (R (R Z7662 u21 21) u85 85) u118 118),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1534 32),Z5262,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2247 48),Z6140,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3073 u52 52),Z6990,(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4921,(R Z7808 u118 118),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u50 Z1728 50),Z5394,(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨(R u112 Z2377 112),(R Z6432 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3254,(R (R Z7308 u21 21) u85 85),Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3320,(R (R Z7332 u21 21) u85 85),(R u67 (R u65 Z115 65) 67)⟩,⟨(R Z1015 u52 52),Z4941,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u67 Z1800 67),Z5502,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u112 Z2429 112),(R (R Z6464 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z308,Z3528,(R Z7469 u118 118),Z308⟩,⟨Z1287,Z5046,Z1287,Z1287⟩,⟨Z1999,Z5706,Z1999,Z1999⟩,⟨(R u116 Z2674 116),Z6692,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z535,Z3761,Z7578,Z535⟩,⟨(R u32 Z1426 32),Z5178,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2169 74),Z5996,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2958,Z6859,Z2958,Z2958⟩⟩,⟨⟨Z724,Z4769,Z7688,Z724⟩,⟨(R u32 Z1581 32),Z5293,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2308,Z6264,Z2308,Z2308⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7095 u21 21) u85 85),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z156,Z3352,Z7353,Z156⟩,⟨(R Z1116 u21 21),Z4967,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u116 Z1856 116),Z5542,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u48 Z2462 48),(R (R Z6486 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R u67 Z344 67),Z3613,(R (R Z7509 u21 21) u85 85),(R u67 Z344 67)⟩,⟨Z1342,Z5068,Z1342,Z1342⟩,⟨Z2026,Z5745,Z2026,Z2026⟩,⟨(R Z2758 u53 53),Z6738,(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨(R Z588 u10 10),Z3832,Z7616,(R Z588 u10 10)⟩,⟨Z1476,Z5203,Z1476,Z1476⟩,⟨Z2204,Z6050,Z2204,Z2204⟩,⟨(R Z2998 u114 114),(R (R Z6947 u21 21) u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z764,Z4816,(R Z7723 u118 118),Z764⟩,⟨(R u32 Z1630 32),Z5344,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2331,Z6312,Z2331,Z2331⟩,⟨Z3163,Z7120,Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z184,Z3425,Z7396,Z184⟩,⟨Z1194,Z4992,Z1194,Z1194⟩,⟨Z1911,Z5583,Z1911,Z1911⟩,⟨(R u112 Z2481 112),Z6568,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z385,Z3654,Z7529,Z385⟩,⟨Z1375,Z5094,Z1375,Z1375⟩,⟨(R u112 Z2065 112),Z5816,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2828,Z6804,Z2828,Z2828⟩⟩,⟨⟨Z633,Z3869,(R (R Z7648 u21 21) u85 85),Z633⟩,⟨(R Z1516 u85 85),Z5242,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2231,Z6096,Z2231,Z2231⟩,⟨Z3043,(R (R Z6973 u21 21) u85 85),Z3043,Z3043⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4904,(R Z7771 u118 118),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1652 96),Z5367,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2349 48),(R Z6384 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3222,(R Z7165 u118 118),Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z263,Z3456,(R (R Z7427 u21 21) u85 85),Z263⟩,⟨(R u96 Z1232 96),Z5016,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1957,Z5666,Z1957,Z1957⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6626,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3701,(R Z7557 u118 118),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1402,Z5139,Z1402,Z1402⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z5934 u118 118),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u116 Z2872 116),(R (R Z6828 u21 21) u85 85),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z671,Z3886,(R (R Z7666 u21 21) u85 85),Z671⟩,⟨(R u96 Z1548 96),Z5266,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2255 48),Z6156,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u116 Z3080 116),Z7013,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4925,Z7827,(R (R Z957 u3 3) u17 17)⟩,⟨(R Z1734 u33 33),Z5414,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2387 112),Z6442,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3258,Z7312,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3324,(R (R Z7336 u21 21) u85 85),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u116 Z1019 116),Z4945,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1818,Z5513,Z1818,Z1818⟩,⟨(R u112 Z2433 112),(R (R (R Z6473 u21 21) u85 85) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z315,Z3536,Z7491,Z315⟩,⟨(R (R Z1306 u73 73) u81 81),Z5056,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2009,Z5711,Z2009,Z2009⟩,⟨(R u116 (R Z2678 u114 114) 116),Z6708,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨(R u67 Z543 67),Z3810,Z7596,(R u67 Z543 67)⟩,⟨(R u96 Z1440 96),Z5186,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2177 74),Z6020,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2965,(R Z6875 u118 118),Z2965,Z2965⟩⟩,⟨⟨Z738,Z4776,Z7695,Z738⟩,⟨(R u96 Z1601 96),Z5304,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2313,Z6282,Z2313,Z2313⟩,⟨Z3140,(R (R Z7107 u21 21) u85 85),Z3140,Z3140⟩⟩⟩,⟨⟨⟨Z160,Z3375,Z7360,Z160⟩,⟨(R Z1142 u85 85),Z4971,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u116 Z1860 116),Z5546,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u48 Z2467 48),Z6496,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z356,Z3617,Z7513,Z356⟩,⟨(R u74 Z1350 74),Z5072,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2030,Z5757,Z2030,Z2030⟩,⟨Z2797,(R (R Z6767 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨(R u74 Z594 74),Z3856,(R (R Z7634 u21 21) u85 85),(R u74 Z594 74)⟩,⟨Z1489,Z5212,Z1489,Z1489⟩,⟨Z2210,(R (R Z6056 u21 21) u85 85),Z2210,Z2210⟩,⟨Z3009,Z6952,Z3009,Z3009⟩⟩,⟨⟨Z771,Z4822,Z7731,Z771⟩,⟨(R u32 Z1635 32),Z5349,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2335,Z6340,Z2335,Z2335⟩,⟨Z3176,Z7128,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3433,Z7403,(R Z193 u66 66)⟩,⟨(R Z1198 u85 85),Z4996,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5597,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u112 Z2485 112),(R Z6584 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z404,Z3661,Z7536,Z404⟩,⟨Z1380,Z5106,Z1380,Z1380⟩,⟨(R u112 Z2073 112),Z5833,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2832,Z6808,Z2832,Z2832⟩⟩,⟨⟨Z640,Z3873,(R (R Z7652 u21 21) u85 85),Z640⟩,⟨(R u32 Z1520 32),Z5252,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2236,Z6116,Z2236,Z2236⟩,⟨Z3047,(R (R Z6978 u21 21) u85 85),Z3047,Z3047⟩⟩,⟨⟨Z897,Z4910,(R Z7777 u118 118),Z897⟩,⟨(R u96 Z1656 96),Z5375,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2359 48),Z6400,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3235,(R (R Z7295 u21 21) u85 85),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z270,Z3465,(R (R Z7432 u21 21) u85 85),Z270⟩,⟨(R u96 Z1242 96),Z5020,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z1971 u118 118),Z5679,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u113 Z2612 113),Z6640,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3708,Z7564,(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1407,Z5143,Z1407,Z1407⟩,⟨Z2136,Z5958,Z2136,Z2136⟩,⟨(R u113 Z2924 113),Z6839,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z692 u10 10),Z4742,(R (R Z7671 u21 21) u85 85),(R Z692 u10 10)⟩,⟨(R u96 Z1558 96),Z5270,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2269 112),Z6164,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u116 Z3087 116),(R (R Z7056 u21 21) u85 85),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z967,Z4929,(R Z7845 u118 118),Z967⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5423,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨Z2401,(R (R Z6449 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3264,Z7317,Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),(R u112 (R u96 Z3300 96) 112),Z7323,(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33)⟩,⟨(R u67 Z981 67),Z4934,(R u67 Z981 67),(R u67 Z981 67)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5464,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2406 48),(R (R Z6454 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z293,Z3505,Z7445,Z293⟩,⟨Z1255,Z5031,Z1255,Z1255⟩,⟨Z1987,Z5692,Z1987,Z1987⟩,⟨(R u116 Z2660 116),Z6652,(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨Z519,Z3724,(R (R Z7569 u21 21) u85 85),Z519⟩,⟨Z1412,Z5151,Z1412,Z1412⟩,⟨(R Z2161 u10 10),Z5974,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u113 Z2934 113),Z6847,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u74 Z702 74),Z4754,(R (R (R Z7681 u21 21) u85 85) u118 118),(R u74 Z702 74)⟩,⟨(R u32 Z1573 32),Z5277,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2280 112),Z6244,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3109,(R (R Z7070 u21 21) u85 85),Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3331,(R (R Z7342 u21 21) u85 85),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u116 Z1028 116),Z4950,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1845,Z5531,Z1845,Z1845⟩,⟨Z2453,(R (R Z6478 u21 21) u85 85),Z2453,Z2453⟩⟩,⟨⟨(R Z323 u3 3),Z3561,(R (R Z7501 u21 21) u85 85),(R Z323 u3 3)⟩,⟨(R Z1330 u10 10),Z5061,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2017,Z5723,Z2017,Z2017⟩,⟨(R (R Z2731 u85 85) u118 118),Z6720,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨Z548,Z3825,Z7602,Z548⟩,⟨(R u96 Z1451 96),Z5195,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2189,Z6032,Z2189,Z2189⟩,⟨Z2985,(R (R Z6920 u21 21) u85 85),Z2985,Z2985⟩⟩,⟨⟨Z743,Z4793,Z7701,Z743⟩,⟨(R u96 Z1606 96),Z5317,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2318,Z6294,Z2318,Z2318⟩,⟨Z3152,(R (R (R Z7113 u21 21) u85 85) u118 118),Z3152,Z3152⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3393,(R Z7378 u118 118),(R Z166 u3 3)⟩,⟨Z1154,Z4977,Z1154,Z1154⟩,⟨(R Z1893 u33 33),Z5564,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u112 Z2474 112),Z6526,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z372,Z3633,Z7519,Z372⟩,⟨Z1360,Z5078,Z1360,Z1360⟩,⟨(R u48 Z2045 48),Z5787,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2815,(R (R Z6781 u21 21) u85 85),Z2815,Z2815⟩⟩,⟨⟨Z619,Z3861,(R (R Z7640 u21 21) u85 85),Z619⟩,⟨Z1504,Z5224,Z1504,Z1504⟩,⟨Z2219,Z6074,Z2219,Z2219⟩,⟨Z3029,(R (R Z6959 u21 21) u85 85),Z3029,Z3029⟩⟩,⟨⟨Z777,Z4860,Z7739,Z777⟩,⟨(R u96 Z1645 96),Z5357,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2340,(R (R Z6356 u21 21) u85 85),Z2340,Z2340⟩,⟨Z3191,(R Z7140 u118 118),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3443,Z7413,(R u1 Z207 1)⟩,⟨(R u32 Z1210 32),Z5002,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1934,Z5624,Z1934,Z1934⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z6600,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩⟩,⟨⟨(R u1 Z423 1),Z3670,Z7543,(R u1 Z423 1)⟩,⟨Z1395,Z5122,Z1395,Z1395⟩,⟨(R (R Z2104 u33 33) u57 57),Z5859,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2837,(R (R Z6820 u21 21) u85 85),Z2837,Z2837⟩⟩,⟨⟨Z654,Z3878,(R (R Z7658 u21 21) u85 85),Z654⟩,⟨(R u32 Z1531 32),Z5259,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2241,Z6126,Z2241,Z2241⟩,⟨Z3052,Z6984,Z3052,Z3052⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4916,Z7795,(R (R Z930 u66 66) u81 81)⟩,⟨Z1725,Z5389,Z1725,Z1725⟩,⟨(R u48 Z2364 48),Z6414,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3251,(R Z7302 u118 118),Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3317,Z7329,(R u1 Z41 1)⟩,⟨Z990,Z4938,Z990,Z990⟩,⟨Z1796,Z5473,Z1796,Z1796⟩,⟨(R u48 Z2410 48),(R (R Z6460 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z3512,(R Z7463 u118 118),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R Z1280 u17 17) u57 57),Z5036,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨Z1996,Z5697,Z1996,Z1996⟩,⟨(R u116 Z2671 116),(R Z6684 u118 118),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z531,Z3758,(R (R Z7575 u21 21) u85 85),Z531⟩,⟨(R u32 Z1420 32),Z5157,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2166 74),(R (R Z5982 u21 21) u85 85),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2942,Z6855,Z2942,Z2942⟩⟩,⟨⟨(R u74 Z714 74),Z4762,(R (R Z7685 u21 21) u85 85),(R u74 Z714 74)⟩,⟨(R u32 Z1578 32),Z5287,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2287 112),Z6252,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7085,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z153,Z3339,Z7350,Z153⟩,⟨Z1036,Z4957,Z1036,Z1036⟩,⟨(R u116 Z1850 116),Z5537,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u48 Z2459 48),(R (R Z6483 u21 21) u85 85),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u67 Z332 67),Z3578,(R (R Z7505 u21 21) u85 85),(R u67 Z332 67)⟩,⟨Z1338,Z5065,Z1338,Z1338⟩,⟨Z2021,Z5738,Z2021,Z2021⟩,⟨Z2749,Z6730,Z2749,Z2749⟩⟩,⟨⟨(R u67 Z558 67),Z3829,Z7608,(R u67 Z558 67)⟩,⟨(R u96 Z1458 96),Z5199,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2200,Z6044,Z2200,Z2200⟩,⟨(R Z2994 u114 114),Z6935,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z761,Z4805,Z7709,Z761⟩,⟨(R u32 Z1627 32),Z5330,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2328,(R (R Z6304 u21 21) u85 85),Z2328,Z2328⟩,⟨Z3156,(R (R Z7117 u21 21) u85 85),Z3156,Z3156⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3399,(R Z7391 u118 118),(R u67 Z175 67)⟩,⟨(R Z1172 u21 21),Z4983,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1899,Z5575,Z1899,Z1899⟩,⟨(R u112 Z2478 112),Z6560,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z380,Z3647,Z7524,Z380⟩,⟨Z1371,Z5085,Z1371,Z1371⟩,⟨(R u112 Z2058 112),Z5801,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2821,Z6795,Z2821,Z2821⟩⟩,⟨⟨Z628,Z3866,(R (R Z7644 u21 21) u85 85),Z628⟩,⟨(R Z1513 u85 85),Z5231,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2228,Z6088,Z2228,Z2228⟩,⟨Z3037,Z6969,Z3037,Z3037⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4877,(R Z7761 u118 118),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1649 96),Z5363,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2344,Z6364,Z2344,Z2344⟩,⟨(R Z3208 u118 118),Z7155,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨Z258,Z3452,(R (R Z7423 u21 21) u85 85),Z258⟩,⟨(R u32 Z1219 32),Z5013,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1951,Z5658,Z1951,Z1951⟩,⟨(R u50 (R u49 Z2530 49) 50),Z6620,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩⟩,⟨⟨(R u74 Z498 74),Z3677,Z7549,(R u74 Z498 74)⟩,⟨Z1399,Z5133,Z1399,Z1399⟩,⟨(R (R Z2109 u33 33) u57 57),Z5871,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨(R Z2862 u52 52),(R (R Z6825 u21 21) u85 85),(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨(R Z667 u73 73),Z3883,(R (R Z7663 u21 21) u85 85),(R Z667 u73 73)⟩,⟨(R u32 Z1535 32),Z5263,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2248 48),Z6142,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3075,Z6999,Z3075,Z3075⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4922,(R Z7809 u118 118),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u50 Z1729 50),Z5397,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u112 Z2378 112),Z6434,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3255,Z7309,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3321,(R (R Z7333 u21 21) u85 85),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1016,Z4942,Z1016,Z1016⟩,⟨(R u67 Z1809 67),Z5505,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u112 Z2430 112),(R (R Z6465 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z309,Z3530,(R Z7480 u118 118),Z309⟩,⟨(R (R Z1301 u73 73) u81 81),Z5049,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2004,Z5707,Z2004,Z2004⟩,⟨(R u116 (R Z2675 u114 114) 116),Z6696,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨(R Z536 u3 3),Z3762,Z7579,(R Z536 u3 3)⟩,⟨(R u32 Z1430 32),Z5183,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2170,Z6002,Z2170,Z2170⟩,⟨Z2959,Z6860,Z2959,Z2959⟩⟩,⟨⟨Z735,Z4773,(R Z7692 u118 118),Z735⟩,⟨(R u32 Z1582 32),Z5298,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2310,(R Z6274 u118 118),Z2310,Z2310⟩,⟨Z3132,Z7097,Z3132,Z3132⟩⟩⟩,⟨⟨⟨Z157,Z3357,(R Z7357 u118 118),Z157⟩,⟨Z1121,Z4968,Z1121,Z1121⟩,⟨Z1857,Z5543,Z1857,Z1857⟩,⟨(R u48 Z2463 48),(R (R Z6488 u21 21) u85 85),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R Z350 u69 69),Z3614,(R (R Z7510 u21 21) u85 85),(R Z350 u69 69)⟩,⟨(R u74 Z1343 74),Z5069,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2027,Z5746,Z2027,Z2027⟩,⟨Z2787,Z6739,Z2787,Z2787⟩⟩,⟨⟨Z590,Z3852,Z7617,Z590⟩,⟨Z1482,Z5205,Z1482,Z1482⟩,⟨Z2205,Z6052,Z2205,Z2205⟩,⟨Z2999,Z6948,Z2999,Z2999⟩⟩,⟨⟨Z765,Z4817,(R Z7724 u118 118),Z765⟩,⟨(R u32 Z1632 32),Z5345,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2332,Z6314,Z2332,Z2332⟩,⟨Z3166,(R Z7123 u118 118),Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z185,Z3427,(R (R Z7399 u21 21) u85 85),Z185⟩,⟨(R Z1195 u85 85),Z4993,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z1918 u97 97),Z5585,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u112 Z2482 112),Z6570,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z392,Z3656,Z7530,Z392⟩,⟨Z1376,Z5097,Z1376,Z1376⟩,⟨(R u112 Z2067 112),Z5825,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2829,Z6805,Z2829,Z2829⟩⟩,⟨⟨Z634,Z3870,(R (R Z7649 u21 21) u85 85),Z634⟩,⟨(R Z1517 u85 85),Z5247,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2232,Z6100,Z2232,Z2232⟩,⟨Z3044,(R (R Z6974 u21 21) u85 85),Z3044,Z3044⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4905,Z7773,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1653 96),Z5368,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2350 48),Z6392,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3228,Z7170,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z267,Z3460,(R (R (R Z7429 u21 21) u85 85) u118 118),Z267⟩,⟨(R u96 Z1236 96),Z5017,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1959,Z5667,Z1959,Z1959⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z6634 u118 118),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3703,(R Z7559 u118 118),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1404,Z5140,Z1404,Z1404⟩,⟨(R (R Z2133 u73 73) u97 97),Z5951,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u116 Z2873 116),Z6829,(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z679,Z4733,(R (R (R Z7668 u21 21) u85 85) u118 118),Z679⟩,⟨(R u96 Z1549 96),Z5267,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2259 48),Z6158,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3081,(R Z7017 u118 118),Z3081,Z3081⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4926,Z7828,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1749,Z5416,Z1749,Z1749⟩,⟨(R u112 Z2388 112),Z6444,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3260,Z7313,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3325,(R (R (R Z7338 u21 21) u85 85) u118 118),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u116 Z1022 116),Z4946,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1820,Z5521,Z1820,Z1820⟩,⟨(R u112 Z2434 112),(R (R (R Z6474 u21 21) u85 85) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z316,Z3555,Z7492,Z316⟩,⟨Z1307,Z5057,Z1307,Z1307⟩,⟨Z2010,Z5712,Z2010,Z2010⟩,⟨(R u116 (R Z2680 u114 114) 116),Z6710,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z544,Z3820,Z7597,Z544⟩,⟨(R u96 Z1444 96),Z5189,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2178 74),Z6022,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u50 Z2966 50),(R Z6877 u118 118),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z739,Z4778,Z7696,Z739⟩,⟨(R u96 Z1602 96),Z5305,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2314,Z6284,Z2314,Z2314⟩,⟨Z3141,(R (R Z7108 u21 21) u85 85),Z3141,Z3141⟩⟩⟩,⟨⟨⟨Z161,Z3384,Z7361,Z161⟩,⟨(R (R Z1143 u85 85) u118 118),Z4972,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1866,Z5548,Z1866,Z1866⟩,⟨(R u48 Z2469 48),Z6502,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z357,Z3618,Z7514,Z357⟩,⟨Z1351,Z5074,Z1351,Z1351⟩,⟨(R u48 Z2032 48),Z5759,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2807,Z6768,Z2807,Z2807⟩⟩,⟨⟨(R u74 Z595 74),Z3857,(R (R Z7635 u21 21) u85 85),(R u74 Z595 74)⟩,⟨(R Z1490 u21 21),Z5213,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2212,Z6058,Z2212,Z2212⟩,⟨Z3018,(R Z6954 u118 118),Z3018,Z3018⟩⟩,⟨⟨Z772,Z4843,Z7733,Z772⟩,⟨(R u32 Z1636 32),Z5351,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2336,Z6344,Z2336,Z2336⟩,⟨Z3177,Z7129,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3434,Z7404,(R u1 Z195 1)⟩,⟨Z1199,Z4997,Z1199,Z1199⟩,⟨(R (R Z1923 u69 69) u97 97),Z5603,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u112 Z2487 112),Z6588,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z405,Z3663,Z7537,Z405⟩,⟨Z1383,Z5107,Z1383,Z1383⟩,⟨(R u112 Z2074 112),Z5834,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2833,Z6816,Z2833,Z2833⟩⟩,⟨⟨Z642,Z3874,(R (R Z7653 u21 21) u85 85),Z642⟩,⟨(R u32 Z1521 32),Z5253,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2237,Z6120,Z2237,Z2237⟩,⟨Z3048,(R (R Z6979 u21 21) u85 85),Z3048,Z3048⟩⟩,⟨⟨(R u50 Z898 50),Z4911,Z7778,(R u50 Z898 50)⟩,⟨(R u96 Z1657 96),Z5376,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2360 48),(R (R Z6401 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3236,Z7296,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z272,Z3498,(R (R Z7433 u21 21) u85 85),Z272⟩,⟨(R u96 Z1244 96),Z5021,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1972,Z5681,Z1972,Z1972⟩,⟨(R u113 Z2613 113),Z6642,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3710,Z7565,(R u74 (R Z511 u66 66) 74)⟩,⟨Z1408,Z5144,Z1408,Z1408⟩,⟨Z2141,Z5960,Z2141,Z2141⟩,⟨(R u113 Z2927 113),Z6840,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z693 u10 10),Z4743,(R (R Z7672 u21 21) u85 85),(R Z693 u10 10)⟩,⟨(R u96 Z1559 96),Z5271,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2273 112),Z6166,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u116 Z3092 116),Z7057,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u67 Z968 67),Z4930,(R Z7846 u118 118),(R u67 Z968 67)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5425,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2402 48),(R (R Z6450 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7318,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37561 ok37561)
