import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s30440 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3539277) (lf 1106053) (lf 1106053)) (node (lf 1026919682362613892) (lf 8043735281518988918842) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8412670170696942895236) (lf 9076536751577721241612) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 8560235096289913225252) (lf 1892581) (lf 1892581))) (node (node (lf 95118293082253) (lf 7379400270195359711248) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292621) (lf 945844442366623764) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 7453178238191565750286) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057873069) (lf 1062942978333311018) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117110136316053) (lf 8855337958876459368472) (lf 117110136316053) (lf 117110136316053)) (node (lf 1523894) (lf 1044946175029739594) (lf 1523894) (lf 1523894)) (node (lf 120410953392339) (lf 7748398204264028389396) (lf 120410953392339) (lf 120410953392339)) (lf 8121147447)) (node (node (lf 1286173) (lf 6862972508620426952734) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 9076707886164538376200) (lf 4094074909) (lf 4094074909)) (node (lf 121510733439179) (lf 7453232287984164061210) (lf 121510733439179) (lf 121510733439179)) (lf 3326229))) (node (node (node (lf 10134560903) (lf 3309929) (lf 10134560903) (lf 10134560903)) (node (lf 1035923583082487942) (lf 725162012505718792) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486466157489704943750) (lf 8707628891700623392780) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257863) (lf 765703203903062054) (lf 15638257863) (lf 15638257863))) (node (node (lf 43433863553039) (lf 7379472327789397770256) (lf 43433863553039) (lf 43433863553039)) (node (lf 8707709976289488486540) (lf 882794047985975322) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707800064226900869260) (lf 7748398200965493506062) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007368015970476) (lf 1044942873474957380) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1252047979033116695) (lf 7822131141761518780444) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416639143) (lf 7231763262812585050120) (lf 12416639143) (lf 12416639143)) (node (lf 990910679573217476) (lf 8560235087493820203028) (lf 990910679573217476) (lf 990910679573217476)) (lf 113643749955257345633878072)) (node (node (lf 6936696433977169445004) (lf 8043618172535514284062) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4228341807) (lf 7453124193896525578252) (lf 4228341807) (lf 4228341807)) (node (lf 6241869901) (lf 7748515301152875118618) (lf 6241869901) (lf 6241869901)) (lf 3178789))) (node (node (node (lf 1188989886728896521) (lf 3449251) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 128104447402121) (lf 725164211797442572) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035269) (lf 9076689873965052117004) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404841) (lf 945847188998209574) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 927837190414786694) (lf 8043744265628499492880) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 131403384971431) (lf 765703206922960934) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912858267791) (lf 7748542316153569624078) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943823) (lf 8707809069770579001418) (lf 16040943823) (lf 16040943823))) (node (node (lf 48929945346069) (lf 7379508363183486566428) (lf 48929945346069) (lf 48929945346069)) (node (lf 8120639513) (lf 7453178234893030866952) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631495) (lf 7305658333195195957270) (lf 122609976631495) (lf 122609976631495)) (lf 14020102025498824769596)) (node (node (lf 122606218076303) (lf 7379481348182792060968) (lf 122606218076303) (lf 122606218076303)) (node (lf 516145) (lf 9076464693983683182604) (lf 516145) (lf 516145)) (node (lf 16980353181) (lf 8560235090792355086362) (lf 16980353181) (lf 16980353181)) (lf 3309867))) (node (node (node (lf 221199) (lf 954870334929666092) (lf 221199) (lf 221199)) (node (lf 3959791659) (lf 765700456868823054) (lf 3959791659) (lf 3959791659)) (node (lf 120410416455883) (lf 9076870017950147264524) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040960235) (lf 8707755008982864412714) (lf 16040960235) (lf 16040960235))) (node (node (lf 114910844559497) (lf 6641584554839210524696) (lf 114910844559497) (lf 114910844559497)) (node (lf 11879702701) (lf 93469293838378) (lf 11879702701) (lf 11879702701)) (node (lf 5436448785) (lf 6272586620770541846548) (lf 5436448785) (lf 5436448785)) (node (lf 132507057660081) (lf 1062977063193772136) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 32437673631771) (lf 8043681221830785957916) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548475) (lf 7453250292487068925960) (lf 1548475) (lf 1548475)) (node (lf 5973286937) (lf 909809595886157846) (lf 5973286937) (lf 5973286937)) (lf 3449251)) (node (node (lf 1351717) (lf 7379508373079091216430) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 7453178237092054122508) (lf 1614019) (lf 1614019)) (node (lf 778321) (lf 7231889378995314442276) (lf 778321) (lf 778321)) (lf 3178821)))) (node (node (node (node (lf 9463472261) (lf 3277139) (lf 9463472261) (lf 9463472261)) (node (lf 1324087980348211239) (lf 8855365006862502707272) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 179225630408775) (lf 7453232280287582666764) (lf 179225630408775) (lf 179225630408775)) (node (lf 1892547) (lf 9076743930354720194596) (lf 1892547) (lf 1892547))) (node (node (lf 112711552966797) (lf 6862900443329807499280) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460059277) (lf 747686058896179222) (lf 103915460059277) (lf 103915460059277)) (node (lf 130305886871749) (lf 693632415725469710) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091621) (lf 7453376426261984362564) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 810733705035423876) (lf 7822347312344609701912) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12416622741) (lf 6051162634893771505672) (lf 12416622741) (lf 12416622741)) (node (lf 1744981) (lf 9076563777573532024852) (lf 1744981) (lf 1744981)) (lf 16712130743)) (node (node (lf 33537051025421) (lf 6862999530218191224862) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107741) (lf 1044909888126124040) (lf 8389107741) (lf 8389107741)) (node (lf 14832853147) (lf 9076545766473557393434) (lf 14832853147) (lf 14832853147)) (lf 3293463))) (node (node (node (lf 11208351879) (lf 3244399) (lf 11208351879) (lf 11208351879)) (node (lf 22542605918217) (lf 765700456466169864) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 7305793435686459179020) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 882796794214907942) (lf 16040911015) (lf 16040911015))) (node (node (lf 43433863667727) (lf 7379508356586416799760) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637770743847) (lf 1044923634571608090) (lf 34637770743847) (lf 34637770743847)) (node (lf 1695823) (lf 9076563774274997141518) (lf 1695823) (lf 1695823)) (node (lf 62129856700463) (lf 7748542346939895201862) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118209782161559) (lf 9297870667660967264284) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819292327) (lf 9076437670186895654920) (lf 12819292327) (lf 12819292327)) (node (lf 990909030104334484) (lf 1044916485195890708) (lf 990909030104334484) (lf 990909030104334484)) (lf 136905708208312)) (node (node (lf 8117414157133615890572) (lf 7600959365160463040542) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819325111) (lf 8781289767206029213708) (lf 12819325111) (lf 12819325111)) (node (lf 6241820701) (lf 7453376403172240179226) (lf 6241820701) (lf 6241820701)) (lf 3309861))) (node (node (node (lf 110510650499205) (lf 3219847) (lf 110510650499205) (lf 110510650499205)) (node (lf 128105521160357) (lf 882794047046451212) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595131529) (lf 909804098328018956) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899561) (lf 1107976775718043686) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 82208726765350394861289480) (lf 6862891440528599253016) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 105015105872015) (lf 945847192018108454) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439694991) (lf 8560235084195285319694) (lf 122609439694991) (lf 122609439694991)) (node (lf 131407143362735) (lf 1044946172009840714) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 84122774184073) (lf 8043600157037493141532) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622839) (lf 693629117190586376) (lf 16711622839) (lf 16711622839)) (node (lf 118211661586583) (lf 7305676347593705472022) (lf 118211661586583) (lf 118211661586583)) (lf 16980484285)) (node (node (lf 8191210140627843104918) (lf 7379535391378320605224) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96718788214909369626001440) (lf 6272568601973985820684) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6375989279) (lf 9076743924857162055706) (lf 6375989279) (lf 6375989279)) (lf 3522861))) (node (node (node (lf 614427) (lf 963886881576763476) (lf 614427) (lf 614427)) (node (lf 102266259734699) (lf 945844441963970574) (lf 102266259734699) (lf 102266259734699)) (node (lf 8634058124478226456770) (lf 7748299121773691174926) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1958123) (lf 7748542331546732412970) (lf 1958123) (lf 1958123))) (node (node (lf 7674638256168252850312) (lf 7600815246673852039192) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11879686313) (lf 945863684692525124) (lf 11879686313) (lf 11879686313)) (node (lf 14027448521) (lf 8707556838504631844884) (lf 14027448521) (lf 14027448521)) (lf 974965)) (node (node (lf 3959676955) (lf 7896161312436369653788) (lf 3959676955) (lf 3959676955)) (node (lf 12819325083) (lf 765686711228645384) (lf 12819325083) (lf 12819325083)) (node (lf 16711885015) (lf 8781596017478249103382) (lf 16711885015) (lf 16711885015)) (lf 3178761)) (node (node (lf 160531650773029) (lf 9150485876150976970798) (lf 160531650773029) (lf 160531650773029)) (node (lf 1613893) (lf 8781343810401557757964) (lf 1613893) (lf 1613893)) (node (lf 106390194915959185433296928) (lf 8560054952304818077732) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3293509)))) (node (node (node (node (lf 10000375941) (lf 3440993) (lf 10000375941) (lf 10000375941)) (node (lf 100617059377319) (lf 9298113888429124780108) (lf 100617059377319) (lf 100617059377319)) (node (lf 127007486189767) (lf 8781397853597086302220) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638241477) (lf 1107975676206415908) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828892453732493) (lf 8043492064049366286352) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 130304007577741) (lf 909815645481811990) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 738668411999256590) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057627309) (lf 8781560013969997512772) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 954862087519248516) (lf 6346391615862070296604) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101716973625493) (lf 7305541231908302716936) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 882786898610257940) (lf 64327135043605) (lf 64327135043605)) (lf 16577781943)) (node (node (lf 85837127663781805736230924) (lf 6863008537417445982238) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685058221) (lf 5460875833932270125068) (lf 12685058221) (lf 12685058221)) (node (lf 14967070923) (lf 7748398207562563272730) (lf 14967070923) (lf 14967070923)) (lf 3473689))) (node (node (node (lf 13356032135) (lf 3441009) (lf 13356032135) (lf 13356032135)) (node (lf 89464347826477860678565896) (lf 945844441561317384) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119310502125765) (lf 8707745985290935238668) (lf 119310502125765) (lf 119310502125765)) (node (lf 9076870068535266164902) (lf 9076689888258703278118) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96217938927759) (lf 7379535378184181071888) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026049777679) (lf 1107974029354909722) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556239) (lf 8560172033800502018062) (lf 61028197556239) (lf 61028197556239)) (node (lf 201218077605934) (lf 8707809067571555745862) (lf 201218077605934) (lf 201218077605934))) (node (node (lf 118209782145159) (lf 6862963500321660567580) (lf 118209782145159) (lf 118209782145159)) (node (lf 16577388711) (lf 9076464691784659927048) (lf 16577388711) (lf 16577388711)) (node (lf 47834326425623) (lf 7453178242589612261398) (lf 47834326425623) (lf 47834326425623)) (lf 16980336827)) (node (node (lf 52228882915351) (lf 8043699237328807100446) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819292335) (lf 6051198665889813790732) (lf 12819292335) (lf 12819292335)) (node (lf 14832853205) (lf 8781541976481743814682) (lf 14832853205) (lf 14832853205)) (lf 3227943))) (node (node (node (lf 7379454313395251101828) (lf 3473789) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034123428) (lf 1044923633632083980) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7969930299079227113608) (lf 945832895347048460) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789159081) (lf 8560172049193664806954) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 79724190736521) (lf 6198817661073102192664) (lf 79724190736521) (lf 79724190736521)) (node (lf 8781442908838841073806) (lf 882798996258062378) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405532684431) (lf 8781695092272004923406) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946281) (lf 9076870052035007725642) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 119307280490633) (lf 7822257242551085383708) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416524441) (lf 9076536749378697986056) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061571270) (lf 765694407810039830) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1958111)) (node (node (lf 270367) (lf 7896107275837910876200) (lf 270367) (lf 270367)) (node (lf 1564833) (lf 8707538819708075819020) (lf 1564833) (lf 1564833)) (node (lf 14967070879) (lf 8781713113267584204826) (lf 14967070879) (lf 14967070879)) (lf 3350935))) (node (node (node (lf 5167521805) (lf 6862873421732043227152) (lf 5167521805) (lf 5167521805)) (node (lf 1417261) (lf 725162013311025172) (lf 1417261) (lf 1417261)) (node (lf 1053962173398212802) (lf 6272568603073497448462) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1925291) (lf 9076707904856236048426) (lf 1925291) (lf 1925291))) (node (node (lf 46731190542357) (lf 7600842268271616311320) (lf 46731190542357) (lf 46731190542357)) (node (lf 16174686377) (lf 1107993271278157892) (lf 16174686377) (lf 16174686377)) (node (lf 16174948557) (lf 7748371182666264117268) (lf 16174948557) (lf 16174948557)) (lf 8121131093)) (node (node (lf 102815008792731) (lf 9298140883638609985564) (lf 102815008792731) (lf 102815008792731)) (node (lf 1532075) (lf 7453376393276635529224) (lf 1532075) (lf 1532075)) (node (lf 14564368537) (lf 1062931983217033238) (lf 14564368537) (lf 14564368537)) (lf 3440913)) (node (node (lf 125905692598437) (lf 7822320306140008218676) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747322053) (lf 6272631652368769122316) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826977) (lf 9076563786369625047076) (lf 1826977) (lf 1826977)) (lf 3227975)))) (node (node (node (node (lf 13221666949) (lf 3539297) (lf 13221666949) (lf 13221666949)) (node (lf 100617059360903) (lf 10805583988) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466157489772093634) (lf 7305676342096147333132) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15369543845) (lf 7748398214159633039398) (lf 15369543845) (lf 15369543845))) (node (node (lf 3154255887) (lf 7527028265980833103888) (lf 3154255887) (lf 3154255887)) (node (lf 130304812884109) (lf 1107974029086474262) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886822541) (lf 747675611254013966) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127393965) (lf 8707809066472044118084) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47832447000599) (lf 6862900449926877265948) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307581975) (lf 8707493781512778776584) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510330785941) (lf 7748542319452104507412) (lf 121510330785941) (lf 121510330785941)) (lf 2039929)) (node (node (lf 121506572230797) (lf 7527109338470707314718) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091053) (lf 6124958620587021942796) (lf 16980091053) (lf 16980091053)) (node (lf 14698569883) (lf 765696606833295386) (lf 14698569883) (lf 14698569883)) (lf 3440925))) (node (node (node (lf 40133852274697) (lf 3539313) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104447402149) (lf 1107974028146950152) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614601) (lf 8560181039900245147660) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621361844068098120) (lf 9076707902657212792870) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 113810124955783) (lf 7822320286348798918672) (lf 113810124955783) (lf 113810124955783)) (node (lf 97318524477583) (lf 909817295487451172) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300615) (lf 9076680867865308987406) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192058031) (lf 1044943972986585158) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 963870386017198214) (lf 6862972507520915324956) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 3825655833) (lf 8559964864919107715080) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415315) (lf 6272631657866327261206) (lf 135804250415315) (lf 135804250415315)) (lf 138554170359994)) (node (node (lf 86440483642843358226989070) (lf 8043744273325080887326) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1564847) (lf 7453151215494289850380) (lf 1564847) (lf 1564847)) (node (lf 14832804045) (lf 8707773014585280905242) (lf 14832804045) (lf 14832804045)) (lf 3424553))) (node (node (node (lf 122893) (lf 878288799225069596) (lf 122893) (lf 122893)) (node (lf 8560118009301034107016) (lf 725162012908371982) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443753096) (lf 1044912087149379596) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8855486620552901755048) (lf 9076680883258471776298) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 114908697059465) (lf 7600770210677578252312) (lf 114908697059465) (lf 114908697059465)) (node (lf 3288719377) (lf 945849391041364010) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092566125297806) (lf 1062927585170522126) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192107241) (lf 9076843034835289964626) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7969822190145161576584) (lf 9297996768450533867548) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 34638576050203) (lf 8781397851398063046664) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798002144061472918) (lf 882787998121885718) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1056889)) (node (node (lf 1319071) (lf 7822203208151649861676) (lf 1319071) (lf 1319071)) (node (lf 1515697) (lf 6125012663782550487052) (lf 1515697) (lf 1515697)) (node (lf 1827023) (lf 9076870025646728658970) (lf 1827023) (lf 1827023)) (lf 3473729))) (node (node (node (lf 42334217707533) (lf 7895891089861657165840) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403915789) (lf 765700457271476244) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710733) (lf 9076473702282449567758) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930605) (lf 945849388021465130) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1243039680132481045) (lf 8043618169236979400728) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12483739828) (lf 1071965573770756166) (lf 12483739828) (lf 12483739828)) (node (lf 16174948497) (lf 747678909788897300) (lf 16174948497) (lf 16174948497)) (lf 68727597867061)) (node (node (lf 119857371906203) (lf 7822176178857304195102) (lf 119857371906203) (lf 119857371906203)) (node (lf 4094124077) (lf 8560199052099731406856) (lf 4094124077) (lf 4094124077)) (node (lf 9150562459341049888920) (lf 7748371185964799000602) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3178773)) (node (node (lf 125906229436549) (lf 8043681238323460374586) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182341) (lf 7748371178268217606156) (lf 125908377182341) (lf 125908377182341)) (node (lf 1777873) (lf 7748524313849688014884) (lf 1777873) (lf 1777873)) (lf 3424585))))) (node (node (node (node (node (lf 1597573) (lf 3359055) (lf 1597573) (lf 1597573)) (node (lf 1026919682631049348) (lf 8855419042361449857082) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8412670172895966150788) (lf 6272640659568023879692) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 8707809048879858073636) (lf 1925349) (lf 1925349))) (node (node (lf 95118293049477) (lf 7822122127965194256400) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577771) (lf 1071945231933227028) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323595) (lf 7748326143371455447054) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127639757) (lf 9076861027243566923818) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 99516339626117) (lf 9150485864056349065240) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482805) (lf 5239505895649074839560) (lf 1482805) (lf 1482805)) (node (lf 117661972979906) (lf 8560054943508725055508) (lf 117661972979906) (lf 117661972979906)) (lf 66528440148023)) (node (node (lf 15944730714125) (lf 7379481342685233922078) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107765) (lf 8707809033486695284744) (lf 8389107765) (lf 8389107765)) (node (lf 14832853203) (lf 7748380193164053757978) (lf 14832853203) (lf 14832853203)) (lf 3162391))) (node (node (node (lf 11208302727) (lf 3342697) (lf 11208302727) (lf 11208302727)) (node (lf 1035927981128999046) (lf 725164211529007112) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1646665) (lf 8781415867995595816972) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 9076563787469136674854) (lf 15638257831) (lf 15638257831))) (node (node (lf 3154370575) (lf 7379481334988652527632) (lf 3154370575) (lf 3154370575)) (node (lf 8707709974640019669132) (lf 891801247240732698) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 8560054940210190172174) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298226494919463764140) (lf 1062957271984472132) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 100615985504407) (lf 7895918118056491204636) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639127) (lf 7453124191697502322696) (lf 12416639127) (lf 12416639127)) (node (lf 8117540287063797563540) (lf 8707809040083765051412) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 136905775456473)) (node (node (lf 8117288054694580748428) (lf 8855274911780210950174) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4228341791) (lf 7748272099076415275020) (lf 4228341791) (lf 4228341791)) (node (lf 8389369947) (lf 8560172040397571784730) (lf 8389369947) (lf 8389369947)) (lf 3195173))) (node (node (node (lf 1188989886728962057) (lf 3506553) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 97318121808009) (lf 738678858970333196) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455598217) (lf 7748542315054057996300) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608430249) (lf 9076743931454231822374) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 927837191354318991) (lf 5829873772398985314328) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 105015105904783) (lf 882796797234806822) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609439695047) (lf 8560199055398266290190) (lf 122609439695047) (lf 122609439695047)) (node (lf 16040943791) (lf 8781596046065551425610) (lf 16040943791) (lf 16040943791))) (node (node (lf 84628054252200188107210772) (lf 6863008536317934354460) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416639157) (lf 7748326140072920563720) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068499) (lf 7748380190965030502422) (lf 135804653068499) (lf 135804653068499)) (lf 14020102025498287898684)) (node (node (lf 122606218043535) (lf 7822203205952626606120) (lf 122606218043535) (lf 122606218043535)) (node (lf 499769) (lf 5682272791614206427148) (lf 499769) (lf 499769)) (node (lf 6376087639) (lf 8707809043382299934746) (lf 6376087639) (lf 6376087639)) (lf 3391789))) (node (node (node (lf 352271) (lf 954870335063883822) (lf 352271) (lf 352271)) (node (lf 1342104577880981547) (lf 882794047180668942) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 129206509478091) (lf 1107962482066882572) (lf 129206509478091) (lf 129206509478091)) (node (lf 1941739) (lf 8781541985277836836906) (lf 1941739) (lf 1941739))) (node (node (lf 6493974569610265067656) (lf 6862945483724127797272) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11879702697) (lf 1107978977626996778) (lf 11879702697) (lf 11879702697)) (node (lf 5436416017) (lf 7453178241490100633620) (lf 5436416017) (lf 5436416017)) (node (lf 1085498367919390896) (lf 1071984262448529512) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 50029859676187) (lf 9150485866255372320796) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107371) (lf 7748398197666958622728) (lf 12685107371) (lf 12685107371)) (node (lf 8120901657) (lf 9076707893861119770646) (lf 8120901657) (lf 8120901657)) (lf 3482023)) (node (node (lf 29140078370853) (lf 7822257252446690033710) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630403) (lf 7748326142271943819276) (lf 1630403) (lf 1630403)) (node (lf 761945) (lf 7305676355290286866468) (lf 761945) (lf 761945)) (lf 3195205)))) (node (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 161631296618535) (lf 9150512912042392404040) (lf 161631296618535) (lf 161631296618535)) (node (lf 179226167279687) (lf 7748380185467472363532) (lf 179226167279687) (lf 179226167279687)) (node (lf 1925315) (lf 1044925281288912932) (lf 1925315) (lf 1925315))) (node (node (lf 774704907479523460) (lf 7379409277394614468624) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 130303739125901) (lf 765700457405693974) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 9076491716680959082510) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823917) (lf 7748524331441874059332) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 954848893111279748) (lf 7896161310237346398232) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12685058213) (lf 6124949611188743929864) (lf 12685058213) (lf 12685058213)) (node (lf 64327135158341) (lf 7453367392674450538516) (lf 64327135158341) (lf 64327135158341)) (lf 136905775440055)) (node (node (lf 51129237069837) (lf 7379508364282998194206) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107381) (lf 9076842994153359736840) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066955) (lf 7231889373497756303386) (lf 122610245066955) (lf 122610245066955)) (lf 3326231))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241189) (lf 882794046778015752) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 7453367388276404027404) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 9076680881059448520742) (lf 16577781959) (lf 16577781959))) (node (node (lf 87420906365063) (lf 7822230214356251344912) (lf 87420906365063) (lf 87420906365063)) (node (lf 25841409253391) (lf 1062938033081122842) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197556295) (lf 7305793436785970806798) (lf 61028197556295) (lf 61028197556295)) (node (lf 201218144985166) (lf 8560199086184591867974) (lf 201218144985166) (lf 201218144985166))) (node (node (lf 100615985488007) (lf 6862945485923151052828) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819292311) (lf 6272559592575707807752) (lf 12819292311) (lf 12819292311)) (node (lf 990910679573102740) (lf 1062930883705405460) (lf 990910679573102740) (lf 990910679573102740)) (lf 1121531562716496056)) (node (node (lf 1302559) (lf 7896107270340352737310) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 639588120685297676) (lf 12819325103) (lf 12819325103)) (node (lf 8389369933) (lf 7748524308352129875994) (lf 8389369933) (lf 8389369933)) (lf 3326245))) (node (node (node (lf 110512261177481) (lf 3391869) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447385737) (lf 891801246301208588) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035209) (lf 9076707888363561631756) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108474212521) (lf 7305793452179133595690) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 82209907429036952849072140) (lf 7379400274593406222360) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 131403384938639) (lf 1044926383820439590) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532717199) (lf 8707809036785230168078) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040714415) (lf 9076843030437243453514) (lf 16040714415) (lf 16040714415))) (node (node (lf 119307280507029) (lf 7379535384781250838556) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416622761) (lf 9076491713382424199176) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164759) (lf 7453250300183650320406) (lf 135804116164759) (lf 135804116164759)) (lf 139104060407996)) (node (node (lf 8191210140627843104910) (lf 8043618178033072422952) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564861) (lf 7231799293808627335180) (lf 1564861) (lf 1564861)) (node (lf 14967070935) (lf 8707908122574102265882) (lf 14967070935) (lf 14967070935)) (lf 3359031))) (node (node (node (lf 614443) (lf 5756068777307456864272) (lf 614443) (lf 614443)) (node (lf 128654538801323) (lf 1044923633766301710) (lf 128654538801323) (lf 128654538801323)) (node (lf 981897982156300482) (lf 8707529813608332689422) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16040943819) (lf 8560199070791429079082) (lf 16040943819) (lf 16040943819))) (node (node (lf 7674638256168252833928) (lf 7822176175558769311768) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879686289) (lf 1044942876494856260) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 8781343814799604269076) (lf 16174948559) (lf 16174948559)) (lf 958547)) (node (node (lf 6107160603) (lf 8043735265026314502172) (lf 6107160603) (lf 6107160603)) (node (lf 1564859) (lf 9076563770976462258184) (lf 1564859) (lf 1564859)) (node (lf 14564384921) (lf 945838392905187350) (lf 14564384921) (lf 14564384921)) (lf 3211529)) (node (node (lf 160532187643941) (lf 7896161322331974303790) (lf 160532187643941) (lf 160532187643941)) (node (lf 178125984563269) (lf 693631316213841932) (lf 178125984563269) (lf 178125984563269)) (node (lf 1827037) (lf 8707628904894762926116) (lf 1827037) (lf 1827037)) (lf 3342661)))) (node (node (node (node (lf 11074117765) (lf 3473761) (lf 11074117765) (lf 11074117765)) (node (lf 127005338443943) (lf 88519813898248) (lf 127005338443943) (lf 127005338443943)) (node (lf 118210990497927) (lf 747674511742386188) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241445) (lf 7231889380094826070054) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828892453707908) (lf 8855148803294062952464) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103915460010125) (lf 945844442500841494) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 6272640660667535507470) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590605) (lf 909834884653596740) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1237015) (lf 6420178592157042720796) (lf 1237015) (lf 1237015)) (node (lf 846777897163456660) (lf 7453115184498247565320) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 119311307530437) (lf 9076680871163843870740) (lf 119311307530437) (lf 119311307530437)) (lf 16577650871)) (node (node (lf 86322065875085) (lf 7379517371482252951582) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685058205) (lf 5534662810227242549260) (lf 12685058205) (lf 12685058205)) (node (lf 14967070875) (lf 8560054946807259938842) (lf 14967070875) (lf 14967070875)) (lf 3490073))) (node (node (node (lf 7305658333200028598407) (lf 3457393) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318121824421) (lf 1044923633363648520) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147973) (lf 882782500563746828) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 7748542329347709157414) (lf 1908841) (lf 1908841))) (node (node (lf 113810124972175) (lf 8043618164838932889616) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318524510375) (lf 765702107411333156) (lf 97318524510375) (lf 97318524510375)) (node (lf 61028197523471) (lf 8707745986390446866446) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175194347) (lf 8781596043866528170054) (lf 16175194347) (lf 16175194347))) (node (node (lf 819742003801809030) (lf 7379472334386467536924) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 16577388695) (lf 6272568599774962565128) (lf 16577388695) (lf 16577388695)) (node (lf 65426781003799) (lf 7748326147769501958166) (lf 65426781003799) (lf 65426781003799)) (lf 1925339)) (node (node (lf 34636696870927) (lf 8043708244528061857822) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819292319) (lf 6124985642184786214924) (lf 12819292319) (lf 12819292319)) (node (lf 14832853197) (lf 891797396399898650) (lf 14832853197) (lf 14832853197)) (lf 3260711))) (node (node (node (lf 7379454317793297612932) (lf 3506557) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8560081976655523119240) (lf 88520082227212) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560226109437932765320) (lf 9076743917160580661260) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835670185) (lf 8707746001783609655338) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 97316511015053) (lf 6420178589958019465240) (lf 97316511015053) (lf 97316511015053)) (node (lf 8781505959783715651726) (lf 891806195512819754) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092566125297862) (lf 1044913186661007374) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991998988336) (lf 1107996566927343690) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 6789122479188201341064) (lf 8043618171436002656284) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622825) (lf 6272640657369000624136) (lf 16711622825) (lf 16711622825)) (node (lf 8191327264458147414166) (lf 9076563778673043652630) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1958079)) (node (node (lf 270365) (lf 8043681228427855724584) (lf 270365) (lf 270365)) (node (lf 1548473) (lf 675616917704327180) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 1062934182240288794) (lf 14967038159) (lf 14967038159)) (lf 3375425))) (node (node (node (lf 5167620109) (lf 7379382255796850196496) (lf 5167620109) (lf 5167620109)) (node (lf 24741897609229) (lf 725164212334313492) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 7748308128972945932302) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 8560235099588448108586) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801155093) (lf 7822203197156533583896) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686353) (lf 909835987185123398) (lf 16174686353) (lf 16174686353)) (node (lf 14027432081) (lf 9076536755975767752724) (lf 14027432081) (lf 14027432081)) (lf 8121131061)) (node (node (lf 120409073885339) (lf 6420223629252828135454) (lf 120409073885339) (lf 120409073885339)) (node (lf 1532059) (lf 7748524298456525225992) (lf 1532059) (lf 1532059)) (node (lf 16711885001) (lf 1107967979625021462) (lf 16711885001) (lf 16711885001)) (lf 3457297)) (node (node (lf 99517145063557) (lf 7822338320538517733428) (lf 99517145063557) (lf 99517145063557)) (node (lf 125907840344261) (lf 7231862344203410636812) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810649) (lf 7748515306650433257508) (lf 1810649) (lf 1810649)) (lf 3260743)))) (node (node (node (node (lf 13221798021) (lf 3178857) (lf 13221798021) (lf 13221798021)) (node (lf 127005875364007) (lf 725156514947497992) (lf 127005875364007) (lf 127005875364007)) (node (lf 7896134315035445444742) (lf 7453250294686092181516) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1062977070777794724) (lf 8560054953404329705510) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 5301739535) (lf 7600815242275805528080) (lf 5301739535) (lf 5301739535)) (node (lf 6936768500368374268044) (lf 738678859909857306) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629901) (lf 9076545759876487626766) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007368016167116) (lf 8781596042767016542276) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 47832447049751) (lf 7379409283991684235292) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633159703) (lf 630578722407284744) (lf 65424633159703) (lf 65424633159703)) (node (lf 117112149942421) (lf 8560199058696801173524) (lf 117112149942421) (lf 117112149942421)) (lf 66528440393833)) (node (node (lf 103914386137229) (lf 7600896314765679738910) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091037) (lf 6272532573176966791180) (lf 16980091037) (lf 16980091037)) (node (lf 14698504347) (lf 9076563780872066908186) (lf 14698504347) (lf 14698504347)) (lf 3473693))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318121824393) (lf 725157614727577612) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668906183) (lf 8707754992490189996044) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621357445551554600) (lf 8560235097389424853030) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 113811198828687) (lf 7896107262643771342864) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403519221927) (lf 945846092506480676) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405666967755) (lf 7453376396575170412558) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194319) (lf 1062958371496099910) (lf 16175194319) (lf 16175194319))) (node (node (lf 963870386419851398) (lf 7379481341585722294300) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3825639449) (lf 6272586614173472079880) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415303) (lf 7453223278585886048278) (lf 135804250415303) (lf 135804250415303)) (lf 2072701)) (node (node (lf 87421577519247) (lf 8855419026968287068190) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564831) (lf 7748299120674179547148) (lf 1564831) (lf 1564831)) (node (lf 16980353237) (lf 8781559990880253329434) (lf 16980353237) (lf 16980353237)) (lf 3457321))) (node (node (node (lf 221197) (lf 878304192388087836) (lf 221197) (lf 221197)) (node (lf 1400875) (lf 725164211931660302) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 9076842996352382992396) (lf 1663051) (lf 1663051)) (node (lf 9150634525732254580904) (lf 7453376411968333201450) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 114910844559503) (lf 7822131139562495524888) (lf 114910844559503) (lf 114910844559503)) (node (lf 3288702993) (lf 1044928582843695146) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125265038) (lf 9076861011850404134926) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192107217) (lf 8781713144053909782610) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7969822190145161560200) (lf 7527172387765978988572) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1414164371881812010) (lf 9076545756577952743432) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 9076798001593970114710) (lf 7453376400973216923670) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1056881)) (node (node (lf 1319069) (lf 8043618180232095678508) (lf 1319069) (lf 1319069)) (node (lf 1515681) (lf 6272586616372495335436) (lf 1515681) (lf 1515681)) (node (lf 14966972575) (lf 1107970178648277018) (lf 14966972575) (lf 14966972575)) (lf 3506497))) (node (node (node (lf 42334217805837) (lf 5829873768000938803216) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421238059478307651596) (lf 882794047583322132) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551661581) (lf 6125012664882062114830) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 9076743933653255077930) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1243039680132513813) (lf 7822320290746845429784) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12483739828) (lf 108862456627270) (lf 12483739828) (lf 12483739828)) (node (lf 1728595) (lf 7231889370199221420052) (lf 1728595) (lf 1728595)) (lf 66528305913909)) (node (node (lf 981886983952629915) (lf 8043537107742221467678) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094124061) (lf 8707773004689676255240) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 738675009069023258) (lf 1794139) (lf 1794139)) (lf 3195157)) (node (node (lf 810742502202318980) (lf 8043699252721969889338) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8412670172896167502018) (lf 8560027917512914272268) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1777825) (lf 7748542328248197529636) (lf 1777825) (lf 1777825)) (lf 3195211))))) (node (node (node (node (node (lf 1597575) (lf 3162451) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 9150566947541339553850) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 7231871351402665394188) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 8781596025174830497828) (lf 1876163) (lf 1876163))) (node (node (lf 112710479093893) (lf 8043483056850111528976) (lf 112710479093893) (lf 112710479093893)) (node (lf 95119232770189) (lf 725164212468531222) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 8559982882616152113166) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127639725) (lf 1071950177588068394) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117108525670533) (lf 9298059816646293913624) (lf 117108525670533) (lf 117108525670533)) (node (lf 64324987297813) (lf 5534653800828964536328) (lf 64324987297813) (lf 64324987297813)) (node (lf 119860996235458) (lf 8781415872393642328084) (lf 119860996235458) (lf 119860996235458)) (lf 7986667575)) (node (node (lf 33537051025429) (lf 7822203200455068467230) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094009373) (lf 8781596009781667708936) (lf 4094009373) (lf 4094009373)) (node (lf 121510733439131) (lf 8781397861293667696666) (lf 121510733439131) (lf 121510733439131)) (lf 3211543))) (node (node (node (lf 13355786375) (lf 3244397) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981531652230) (lf 738678858701897736) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259987013) (lf 765688910251900940) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 7453367402570055188518) (lf 16577847527) (lf 16577847527))) (node (node (lf 5301854223) (lf 7600842263873569800208) (lf 5301854223) (lf 5301854223)) (node (lf 8707709976289488437388) (lf 909815645750247450) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 8781415869095107444750) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007367613317292) (lf 9076861041537218084932) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 100615582834823) (lf 8043492070646436053020) (lf 100615582834823) (lf 100615582834823)) (node (lf 16577405111) (lf 7748272096877392019464) (lf 16577405111) (lf 16577405111)) (node (lf 990910679573217428) (lf 945837293393559572) (lf 990910679573217428) (lf 990910679573217428)) (lf 136905708339416)) (node (node (lf 8117414157133615939732) (lf 9150422816960100646942) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4228309023) (lf 8559928838321111941132) (lf 4228309023) (lf 4228309023)) (node (lf 6241869853) (lf 882790197145141274) (lf 6241869853) (lf 6241869853)) (lf 3227941))) (node (node (node (lf 92918464454791) (lf 3539321) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104984289445) (lf 747686058225090572) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668906181) (lf 8560199054298754662412) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789388489) (lf 1044926380800540710) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 927837191354310790) (lf 6198808653873847435288) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 131404458746027) (lf 891803996489564198) (lf 131404458746027) (lf 131404458746027)) (node (lf 131405532717255) (lf 909805197839646734) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 945866980207509578) (lf 16040911055) (lf 16040911055))) (node (node (lf 84628054252200188107210760) (lf 7379517370382741323804) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416639145) (lf 8559982879317617229832) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631447) (lf 9076545764274534137878) (lf 122609976631447) (lf 122609976631447)) (lf 114852675792886373586534460)) (node (node (lf 7010483411371519295630) (lf 7379508369780556333096) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 499761) (lf 6051207673089068548108) (lf 499761) (lf 499761)) (node (lf 6376087631) (lf 8781596019677272358938) (lf 6376087631) (lf 6376087631)) (lf 3457325))) (node (node (node (lf 614415) (lf 954870335869190202) (lf 614415) (lf 614415)) (node (lf 102816082665643) (lf 891801246435426318) (lf 102816082665643) (lf 102816082665643)) (node (lf 129207314784459) (lf 5682263785514463297550) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726091) (lf 891806192492920874) (lf 15906726091) (lf 15906726091))) (node (node (lf 7674566190327676371080) (lf 7379454317788934766616) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11879702673) (lf 891820489163980868) (lf 11879702673) (lf 11879702673)) (node (lf 7583965201) (lf 7748326146669990330388) (lf 7583965201) (lf 7583965201)) (lf 1085498367650955440)) (node (node (lf 6107144219) (lf 7822338307344378200092) (lf 6107144219) (lf 6107144219)) (node (lf 12685107355) (lf 8560054936911655288840) (lf 12685107355) (lf 12685107355)) (node (lf 14564384981) (lf 8560235088593331830806) (lf 14564384981) (lf 14564384981)) (lf 3514795)) (node (node (lf 1315079681447624741) (lf 8043618181331607306286) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1663171) (lf 8559982881516640485388) (lf 1663171) (lf 1663171)) (node (lf 761937) (lf 7453250307880231714852) (lf 761937) (lf 761937)) (lf 3227973)))) (node (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (node (lf 161631833489447) (lf 8043744296414825070664) (lf 161631833489447) (lf 161631833489447)) (node (lf 179226167328839) (lf 8560036924712169029644) (lf 179226167328839) (lf 179226167328839)) (node (lf 128658297356482) (lf 9076843009546522525732) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 918820095555379332) (lf 7600770206279531741200) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318390243469) (lf 882794047717539862) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849485) (lf 7453223274187839537166) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104396091597) (lf 891820486144081988) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 954862087519273109) (lf 8043744270026546003992) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685058197) (lf 6272523563778688778248) (lf 12685058197) (lf 12685058197)) (node (lf 46734814781461) (lf 7748515297854340235284) (lf 46734814781461) (lf 46734814781461)) (lf 136905775308983)) (node (node (lf 85835946946058649289785356) (lf 7822230222052832739358) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12685107373) (lf 1062924286635638792) (lf 12685107373) (lf 12685107373)) (node (lf 14967070931) (lf 7305676349792728727578) (lf 14967070931) (lf 14967070931)) (lf 3408153))) (node (node (node (lf 11208417415) (lf 3309935) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241161) (lf 891801246032773128) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485861384) (lf 7748515293456293724172) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781927) (lf 7453376409769309945894) (lf 16577781927) (lf 16577781927))) (node (node (lf 96216999387271) (lf 7379517363785671557136) (lf 96216999387271) (lf 96216999387271)) (node (lf 61026049810471) (lf 1071945232335880218) (lf 61026049810471) (lf 61026049810471)) (node (lf 43435743043599) (lf 7453367389375915655182) (lf 43435743043599) (lf 43435743043599)) (node (lf 201218144985134) (lf 9076707920249398837318) (lf 201218144985134) (lf 201218144985134))) (node (node (lf 118208171532423) (lf 7379454319987958022172) (lf 118208171532423) (lf 118208171532423)) (node (lf 16577454263) (lf 7453151213295266594824) (lf 16577454263) (lf 16577454263)) (node (lf 1761367) (lf 1107966880113393684) (lf 1761367) (lf 1761367)) (lf 136904768684216)) (node (node (lf 17044242358287) (lf 8043681222930297585694) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325087) (lf 9076437672385918910476) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 8560181047596826542106) (lf 6241755165) (lf 6241755165)) (lf 3162407))) (node (node (node (lf 6198790635083801870468) (lf 3416479) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289417) (lf 909815644810723340) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668906121) (lf 8560235083095773691916) (lf 128107668906121) (lf 128107668906121)) (node (lf 136905372803273) (lf 7453367404769078444074) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 82209907429036952849072136) (lf 7895909108658213191704) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7010555477762724118670) (lf 91270270582822) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131406606491847) (lf 945833994858676238) (lf 131406606491847) (lf 131406606491847)) (node (lf 8855513644349823500462) (lf 1062960570519355466) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 101715094462601) (lf 7527109337371195686940) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416622745) (lf 6272631650169745866760) (lf 12416622745) (lf 12416622745)) (node (lf 122609976533143) (lf 7748398205363540017174) (lf 122609976533143) (lf 122609976533143)) (lf 2023663)) (node (node (lf 8191210140627843072142) (lf 7600959370658021179432) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564857) (lf 7453160222693544607756) (lf 1564857) (lf 1564857)) (node (lf 14967070927) (lf 1044919783730774042) (lf 14967070927) (lf 14967070927)) (lf 3506487))) (node (node (node (lf 1155085) (lf 5829855753602429288464) (lf 1155085) (lf 1155085)) (node (lf 128655344107691) (lf 88520216444942) (lf 128655344107691) (lf 128655344107691)) (node (lf 1053955576194228418) (lf 666610817961197582) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16040943787) (lf 8707773023381373927466) (lf 16040943787) (lf 16040943787))) (node (node (lf 1220629) (lf 7895963151853741735960) (lf 1220629) (lf 1220629)) (node (lf 16174686381) (lf 1071964474259128388) (lf 16174686381) (lf 16174686381)) (node (lf 14027448465) (lf 693635714260353044) (lf 14027448465) (lf 14027448465)) (lf 974931)) (node (node (lf 50031738740763) (lf 8855419025868775440412) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325083) (lf 7453367386077380771848) (lf 12819325083) (lf 12819325083)) (node (lf 14564368585) (lf 9076743922658138800150) (lf 14564368585) (lf 14564368585)) (lf 3293449)) (node (node (lf 160532187676709) (lf 8855419035764380090414) (lf 160532187676709) (lf 160532187676709)) (node (lf 178126521434181) (lf 9076491715581447454732) (lf 178126521434181) (lf 178126521434181)) (node (lf 1827033) (lf 8781415881189735350308) (lf 1827033) (lf 1827033)) (lf 3162439)))) (node (node (node (node (lf 13221601413) (lf 3490145) (lf 13221601413) (lf 13221601413)) (node (lf 100616656707719) (lf 88520082333708) (lf 100616656707719) (lf 100616656707719)) (node (lf 127008023109831) (lf 9076545758776975998988) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676933) (lf 7305676356389798494246) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 6420223621556246741008) (lf 1171471) (lf 1171471)) (node (lf 130304812884133) (lf 1071945232067444758) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323533) (lf 7453232281387094294542) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590573) (lf 9076707919149887209540) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 30238650343447) (lf 6641539521041959993372) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499191) (lf 7748263089678137262088) (lf 1499191) (lf 1499191)) (node (lf 119311307530389) (lf 7453376399873705295892) (lf 119311307530389) (lf 119311307530389)) (lf 135805189939383)) (node (node (lf 103914386186389) (lf 8043600158137004769310) (lf 103914386186389) (lf 103914386186389)) (node (lf 16980091061) (lf 5682236762817187397644) (lf 16980091061) (lf 16980091061)) (node (lf 14698569931) (lf 8707628899397204787226) (lf 14698569931) (lf 14698569931)) (lf 3522841))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 101716168335525) (lf 1071945231127920648) (lf 101716168335525) (lf 101716168335525)) (node (lf 110514274869385) (lf 9076680866765797359628) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 8707773021182350671910) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113811198713999) (lf 7527172381168909221904) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318524510351) (lf 882795697723179044) (lf 97318524510351) (lf 97318524510351)) (node (lf 61029271330831) (lf 8781532962685419290638) (lf 61029271330831) (lf 61029271330831)) (node (lf 132507192090799) (lf 945864781184254022) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 963857191877664902) (lf 8043555121041219354652) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 135801968320663) (lf 7453160220494521352200) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 8707556839604143472662) (lf 65426780905495) (lf 65426780905495)) (lf 1925307)) (node (node (lf 52228882915343) (lf 7896161313535881281566) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564855) (lf 6272559594774731063308) (lf 1564855) (lf 1564855)) (node (lf 16980353243) (lf 7748542322750639390746) (lf 16980353243) (lf 16980353243)) (lf 3309863))) (node (node (node (lf 7379454317793767399558) (lf 3539325) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8560118005452542083208) (lf 1107974028415385612) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262138234951729288) (lf 8707908114877520871436) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150666052579048063176) (lf 8781532978078582079530) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 114908697059469) (lf 6862900447727854010392) (lf 114908697059469) (lf 114908697059469)) (node (lf 8781505959783715618958) (lf 909820594022334506) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8191291231262545068174) (lf 9076842997451894620174) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279995991730552880) (lf 8781695129655400267858) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7969714099905612644488) (lf 8855274910680699322396) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16711622809) (lf 7453232278088559411208) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571222) (lf 7453367393773962166294) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 135255903944894)) (node (node (lf 270361) (lf 9150566937645734903848) (lf 270361) (lf 270361)) (node (lf 1548465) (lf 9076473701182937939980) (lf 1548465) (lf 1548465)) (node (lf 1827031) (lf 9076861018447473901594) (lf 1827031) (lf 1827031)) (lf 3408193))) (node (node (node (lf 24740957921293) (lf 7600743184681767469072) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403964965) (lf 738678859507204116) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710789) (lf 8707538820807587446798) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 8707809052178392956970) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 7379508360984463310872) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855234388183685070992) (lf 945864784204152902) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948553) (lf 7231871355800711905300) (lf 16174948553) (lf 16174948553)) (lf 7852433461)) (node (node (lf 120409073901723) (lf 6862945487022662680606) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550758555) (lf 891787500795248648) (lf 12550758555) (lf 12550758555)) (node (lf 14564270233) (lf 6272631660065350516762) (lf 14564270233) (lf 14564270233)) (lf 3490065)) (node (node (lf 99517413499013) (lf 8043618185729653817398) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 7305649320498383061004) (lf 117111747289221) (lf 117111747289221)) (node (lf 1810641) (lf 882795694703280164) (lf 1810641) (lf 1810641)) (lf 3293511)))) (node (node (node (node (lf 7231862348606289805445) (lf 3211625) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 819750800968704134) (lf 725157614459142152) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8486430125394151096454) (lf 7748398199865981878284) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 8707628905994274553894) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603766799) (lf 7822176171160722800656) (lf 25840603766799) (lf 25840603766799)) (node (lf 8707709976289488486564) (lf 747686059164614682) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132676) (lf 7231889366900686536718) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368016167084) (lf 945863681672626244) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1252030385236410391) (lf 7526983236581629083676) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 11437260579666835849238) (lf 9076428662987640897544) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 119311307415701) (lf 909808496374530068) (lf 119311307415701) (lf 119311307415701)) (lf 113643749955258445950812216)) (node (node (lf 121506572181645) (lf 7822257243650597011486) (lf 121506572181645) (lf 121506572181645)) (node (lf 9298010295745849426076) (lf 7231763265011608305676) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8191345281055680184474) (lf 7305793443383040573466) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3490077))) (node (node (node (lf 40134926082057) (lf 3408249) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289447) (lf 725160913262510092) (lf 128104984289447) (lf 128104984289447)) (node (lf 119310502125705) (lf 8781541968785162420236) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621361843598065704) (lf 8707809049979369701414) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 783713206245908614) (lf 8043681215233716191248) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 131403519221903) (lf 1044925284308811812) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858300559) (lf 7748524301755060109326) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194287) (lf 1107994367904088134) (lf 16175194287) (lf 16175194287))) (node (node (lf 1253401) (lf 8043564128240474112028) (lf 1253401) (lf 1253401)) (node (lf 3825541145) (lf 7231817306008113594376) (lf 3825541145) (lf 3825541145)) (node (lf 119311441649815) (lf 9076536757075279380502) (lf 119311441649815) (lf 119311441649815)) (lf 68727329366109)) (node (node (lf 122606218076311) (lf 9150566932148176764958) (lf 122606218076311) (lf 122606218076311)) (node (lf 516157) (lf 8707529812508821061644) (lf 516157) (lf 516157)) (node (lf 14832803997) (lf 909811794909413402) (lf 14832803997) (lf 14832803997)) (lf 3506473))) (node (node (node (lf 352269) (lf 878304192522305566) (lf 352269) (lf 352269)) (node (lf 32438747504683) (lf 738678859104550926) (lf 32438747504683) (lf 32438747504683)) (node (lf 6107537483) (lf 1062926485658894348) (lf 6107537483) (lf 6107537483)) (node (lf 9150666052579047833768) (lf 7748524317148222898218) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 97316510998665) (lf 8043492068447412797464) (lf 97316510998665) (lf 97316510998665)) (node (lf 3288670225) (lf 1062942981353209898) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092016033906830) (lf 1107963581578510350) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107185) (lf 1062964968565866578) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269787) (lf 7822320292945868685340) (lf 1269787) (lf 1269787)) (node (lf 12685107371) (lf 7231889363602151653384) (lf 12685107371) (lf 12685107371)) (node (lf 5973401625) (lf 7748542320551616135190) (lf 5973401625) (lf 5973401625)) (lf 3219847)) (node (node (lf 1319065) (lf 7527172396562072010796) (lf 1319065) (lf 1319065)) (node (lf 1450145) (lf 7231817308207136849932) (lf 1450145) (lf 1450145)) (node (lf 1826975) (lf 7453232293481722200100) (lf 1826975) (lf 1826975)) (lf 3522881))) (node (node (node (lf 95117487743109) (lf 6198808649475800924176) (lf 95117487743109) (lf 95117487743109)) (node (lf 90673421238059478307602444) (lf 891801246838079508) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947084) (lf 6272586617472006963214) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1639371844329504812) (lf 1044928579823796266) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 99516339658901) (lf 7896107267041817853976) (lf 99516339658901) (lf 99516339658901)) (node (lf 1491124) (lf 1107994370789785670) (lf 1491124) (lf 1491124)) (node (lf 5839167571) (lf 7305676346494193844244) (lf 5839167571) (lf 5839167571)) (lf 68727329169461)) (node (node (lf 119859250954395) (lf 6862963501421172195358) (lf 119859250954395) (lf 119859250954395)) (node (lf 8389107771) (lf 8781559980984648679432) (lf 8389107771) (lf 8389107771)) (node (lf 52232909905947) (lf 6272640667264605274138) (lf 52232909905947) (lf 52232909905947)) (lf 3277077)) (node (node (lf 1026919682631073957) (lf 8043708259921224646714) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 7822338331541218279556) (lf 8707601870102859120652) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1712289) (lf 909817292467552292) (lf 1712289) (lf 1712289)) (lf 3457357))))) (node (node (node (node (node (lf 13020217476) (lf 3195219) (lf 13020217476) (lf 13020217476)) (node (lf 1324087980348211239) (lf 9298140900131284402234) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1468220762757857351) (lf 7305658327697637818380) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1925351) (lf 945846089486581796) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835717) (lf 6198817656675055681552) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125925) (lf 738678859641421846) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793849541) (lf 8707556835206096961550) (lf 121509793849541) (lf 121509793849541)) (node (lf 130307900154029) (lf 1107978974741299242) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117110136348821) (lf 7822338305145354944536) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622757) (lf 5682227753418909384712) (lf 12416622757) (lf 12416622757)) (node (lf 119861130453186) (lf 765693308298412052) (lf 119861130453186) (lf 119861130453186)) (lf 16712130775)) (node (node (lf 51129237069845) (lf 8043564129339985739806) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389107757) (lf 945830696323792904) (lf 8389107757) (lf 8389107757)) (node (lf 14832853195) (lf 747682208323780634) (lf 14832853195) (lf 14832853195)) (lf 3277079))) (node (node (node (lf 10134610055) (lf 3211631) (lf 10134610055) (lf 10134610055)) (node (lf 1384489) (lf 747686057956655112) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 9076563773175485513740) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 7748515307749944885286) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301985295) (lf 7822203192758487072784) (lf 5301985295) (lf 5301985295)) (node (lf 1433647) (lf 945844442769276954) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 765690009763528718) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 1107993268392460356) (lf 1957999) (lf 1957999))) (node (node (lf 118207768879239) (lf 8855148809891132719132) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669463) (lf 639585921662042120) (lf 135802102669463) (lf 135802102669463)) (node (lf 972894631594852500) (lf 9076743921558627172372) (lf 972894631594852500) (lf 972894631594852500)) (lf 136905708339384)) (node (node (lf 8117414157133615939724) (lf 9297996769550045495326) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228243487) (lf 8707502790911056789516) (lf 4228243487) (lf 4228243487)) (node (lf 8389369941) (lf 9076680874462378754074) (lf 8389369941) (lf 8389369941)) (lf 3260709))) (node (node (node (lf 92918464454789) (lf 3187075) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716168319113) (lf 765700456734605324) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502109321) (lf 8707773006888699510796) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835899593) (lf 1062940779310055462) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1187857) (lf 6715317487938654404632) (lf 1187857) (lf 1187857)) (node (lf 131403384971407) (lf 909818394999078950) (lf 131403384971407) (lf 131403384971407)) (node (lf 113813078204559) (lf 9076707889463073259534) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911023) (lf 9076743951245441122378) (lf 16040911023) (lf 16040911023))) (node (node (lf 84628054252200188107194376) (lf 7896026204447548293148) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416639129) (lf 8707556831907562078216) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164807) (lf 7231889371298733047830) (lf 135804116164807) (lf 135804116164807)) (lf 16980484317)) (node (node (lf 8191075032088930599054) (lf 7379517376979811090472) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 466993) (lf 6124994649384040972300) (lf 466993) (lf 466993)) (node (lf 6376087583) (lf 945840591928442906) (lf 6376087583) (lf 6376087583)) (lf 3506477))) (node (node (node (lf 352283) (lf 981891933633462330) (lf 352283) (lf 352283)) (node (lf 129205167055019) (lf 909815644944941070) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314800843) (lf 7305577264003856629774) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726059) (lf 9076689890457726533674) (lf 15906726059) (lf 15906726059))) (node (node (lf 7674638256168252850316) (lf 7527028270378879615000) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16174686383) (lf 909834887673495620) (lf 16174686383) (lf 16174686383)) (node (lf 14027448525) (lf 8559982885914686996500) (lf 14027448525) (lf 14027448525)) (lf 1085497268139327664)) (node (node (lf 50031738724379) (lf 8043699236229295472668) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325099) (lf 8781415865796572561416) (lf 12819325099) (lf 12819325099)) (node (lf 14564384969) (lf 8707809041183276679190) (lf 14564384969) (lf 14564384969)) (lf 3547567)) (node (node (lf 1315079681447624741) (lf 7600959373956556062766) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1728707) (lf 8707556834106585333772) (lf 1728707) (lf 1728707)) (node (lf 1056857) (lf 7748398213060121411620) (lf 1056857) (lf 1056857)) (lf 3260741)))) (node (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (node (lf 161631833538599) (lf 8855392030659290234956) (lf 161631833538599) (lf 161631833538599)) (node (lf 118211393167559) (lf 8707610877302113878028) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906709733) (lf 1062939679798427684) (lf 15906709733) (lf 15906709733))) (node (node (lf 918828891648401540) (lf 7895918111459421437968) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304007577765) (lf 891801246972297238) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871693) (lf 7748371179367729233934) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091565) (lf 7748542345840383574084) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 954862087250813060) (lf 6198817663272125448220) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12148056213) (lf 7231754255613330292744) (lf 12148056213) (lf 12148056213)) (node (lf 64327135158293) (lf 8707745989688981749780) (lf 64327135158293) (lf 64327135158293)) (lf 16577781975)) (node (node (lf 85837127537679366701088780) (lf 8043591150937750011934) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12685107357) (lf 9076870015751124008968) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066907) (lf 7453250302382673575962) (lf 122610245066907) (lf 122610245066907)) (lf 3424537))) (node (node (node (lf 13355901063) (lf 3408241) (lf 13355901063) (lf 13355901063)) (node (lf 57727112224777) (lf 909815644542287880) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614661) (lf 8560172032700990390284) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 7748524314949199642662) (lf 15503777959) (lf 15503777959))) (node (node (lf 113809185431687) (lf 7896026197850478526480) (lf 113809185431687) (lf 113809185431687)) (node (lf 61026049810447) (lf 88521021751322) (lf 61026049810447) (lf 61026049810447)) (node (lf 52232104534031) (lf 7748515294555805351950) (lf 52232104534031) (lf 52232104534031)) (node (lf 1648379043718479918) (lf 8560235114981610897478) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 118209782210711) (lf 7822176177757792567324) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282290327) (lf 666607519426314248) (lf 12282290327) (lf 12282290327)) (node (lf 65426781003847) (lf 6272586621870053474326) (lf 65426781003847) (lf 65426781003847)) (lf 2072763)) (node (node (lf 34636696870935) (lf 9150485867354883948574) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564859) (lf 5682263784414951669772) (lf 1564859) (lf 1564859)) (node (lf 8389369885) (lf 8707755000186771390490) (lf 8389369885) (lf 8389369885)) (lf 3211559))) (node (node (node (lf 7379382255801213173892) (lf 3441021) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6789194545579406164104) (lf 945844441829752844) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443769540) (lf 8707809035685718540300) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803241) (lf 7748515309948968140842) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 82209907429036952849055752) (lf 8043483061248158040088) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8781505959783715651750) (lf 1107976778603741222) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609439662223) (lf 9076743918260092289038) (lf 122609439662223) (lf 122609439662223)) (node (lf 1974385) (lf 1071967769774112842) (lf 1974385) (lf 1974385))) (node (node (lf 101715094446217) (lf 7600896313666168111132) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622837) (lf 7748371176069194350600) (lf 16711622837) (lf 16711622837)) (node (lf 135804116066455) (lf 8560054944608236683286) (lf 135804116066455) (lf 135804116066455)) (lf 2023615)) (node (node (lf 1318945) (lf 7822320299542938452008) (lf 1318945) (lf 1318945)) (node (lf 1564849) (lf 7748308127873434304524) (lf 1564849) (lf 1564849)) (node (lf 1827035) (lf 9076843004048964386842) (lf 1827035) (lf 1827035)) (lf 3359035))) (node (node (node (lf 1946296333) (lf 6420151563962208682000) (lf 1946296333) (lf 1946296333)) (node (lf 128655344124075) (lf 1107974028549603342) (lf 128655344124075) (lf 128655344124075)) (node (lf 1053962173263995074) (lf 5682272792713718054926) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1925323) (lf 909820591002435626) (lf 1925323) (lf 1925323))) (node (node (lf 29139004497941) (lf 7379481339386699038744) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879653521) (lf 107762944999492) (lf 11879653521) (lf 11879653521)) (node (lf 14027432137) (lf 6272631656766815633428) (lf 14027432137) (lf 14027432137)) (lf 8389599349)) (node (node (lf 6107389979) (lf 9150566931048665137180) (lf 6107389979) (lf 6107389979)) (node (lf 12550758555) (lf 7748515291257270468616) (lf 12550758555) (lf 12550758555)) (node (lf 16711885013) (lf 1044917584707518486) (lf 16711885013) (lf 16711885013)) (lf 3326217)) (node (node (lf 99517413531813) (lf 8043618184630142189620) (lf 99517413531813) (lf 99517413531813)) (node (lf 178126521466949) (lf 6125057699778824273932) (lf 178126521466949) (lf 178126521466949)) (node (lf 1827025) (lf 765702104391434276) (lf 1827025) (lf 1827025)) (lf 3211591)))) (node (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (node (lf 127005875314855) (lf 88520216551438) (lf 127005875314855) (lf 127005875314855)) (node (lf 118211393151111) (lf 7231889365801174908940) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906676901) (lf 7453250308979743342630) (lf 15906676901) (lf 15906676901))) (node (node (lf 2080514063) (lf 7379454313390888255504) (lf 2080514063) (lf 2080514063)) (node (lf 130303739076749) (lf 88520753315862) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 7748380186566983991310) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307497500845) (lf 8560235113882099269700) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47830836387863) (lf 6715326497336932417564) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772698647) (lf 8559919828922833928200) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330785989) (lf 9076689878363098628116) (lf 121510330785989) (lf 121510330785989)) (lf 1117028512710705334)) (node (node (lf 103914386186381) (lf 7379535385880762466334) (lf 103914386186381) (lf 103914386186381)) (node (lf 12684992669) (lf 6051171644292049518604) (lf 12684992669) (lf 12684992669)) (node (lf 120410684874907) (lf 8781415875692177211418) (lf 120410684874907) (lf 120410684874907)) (lf 3391773))) (node (node (node (lf 22541666230281) (lf 3506545) (lf 22541666230281) (lf 22541666230281)) (node (lf 92919941079177) (lf 88519813791752) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035271) (lf 7748524300655548481548) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642281) (lf 909818391979180070) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 96217938911367) (lf 7600959357463881646096) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221931) (lf 891802896977936420) (lf 131403519221931) (lf 131403519221931)) (node (lf 100949364644900102929432590) (lf 882783600075374606) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 9076743949046417866822) (lf 16175194343) (lf 16175194343))) (node (node (lf 963870386419859607) (lf 9297933718055750565916) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 9076653869361651826838) (lf 7748308125674411048968) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 9076491721079005593622) (lf 119311441748167) (lf 119311441748167)) (lf 1794235)) (node (node (lf 52231030431771) (lf 8043735266125826129950) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819226783) (lf 7231790286609372577804) (lf 12819226783) (lf 12819226783)) (node (lf 14832853149) (lf 8560199061995336056858) (lf 14832853149) (lf 14832853149)) (lf 3326247))) (node (node (node (lf 7379454317793767399556) (lf 3383707) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8560118009301034123400) (lf 725160913396727822) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769480) (lf 8781695091172493295628) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052579048063144) (lf 882798993238163498) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 97316511015049) (lf 7379409281792660979736) (lf 97316511015049) (lf 97316511015049)) (node (lf 8781505959233624260750) (lf 909820591874850858) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781587041621250719886) (lf 8781713106670514438158) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 111225898279994892218925104) (lf 1044950570056351826) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 7969822190145161576596) (lf 9150422815860589019164) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1531963) (lf 7748380183268449107976) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 7748515298953851863062) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1056893)) (node (node (lf 270353) (lf 9298140890235679752232) (lf 270353) (lf 270353)) (node (lf 1548449) (lf 6051225687487578062860) (lf 1548449) (lf 1548449)) (node (lf 14967038111) (lf 1071941381495046170) (lf 14967038111) (lf 14967038111)) (lf 3440961))) (node (node (node (lf 42333143965709) (lf 7822104113566684741648) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403964941) (lf 747686058761961492) (lf 59926403964941) (lf 59926403964941)) (node (lf 42336231399437) (lf 675618017215954958) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 8781596028473365381162) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1243039678521868309) (lf 7379517368183718068248) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12550856885) (lf 1044943976006484038) (lf 12550856885) (lf 12550856885)) (node (lf 14027399313) (lf 7748380189865518874644) (lf 14027399313) (lf 14027399313)) (lf 68727597867093)) (node (node (lf 102265185861787) (lf 7379454321087469649950) (lf 102265185861787) (lf 102265185861787)) (node (lf 4094124085) (lf 7748542312855034740744) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 7453223280784909303834) (lf 16711884953) (lf 16711884953)) (lf 3522833)) (node (node (lf 125906229502117) (lf 7896107283534492270646) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840311429) (lf 7453223273088327909388) (lf 125907840311429) (lf 125907840311429)) (node (lf 1810593) (lf 9076680879959936892964) (lf 1810593) (lf 1810593)) (lf 3342663)))) (node (node (node (node (lf 9597689991) (lf 3228009) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981531660455) (lf 725160912994074632) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8486466154191170060422) (lf 8560054939110678544396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 8781415882289246978086) (lf 16577798375) (lf 16577798375))) (node (node (lf 43432789811215) (lf 8043537100045640073232) (lf 43432789811215) (lf 43432789811215)) (node (lf 8707655931444491223180) (lf 765700457674129434) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117504253868195217548) (lf 7453250295785603809294) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855504637150434525356) (lf 9076743947946906239044) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1252047979033067543) (lf 7600770212876601507868) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 11437512784544570728470) (lf 5682236760618164142088) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 121510330671253) (lf 9076707892761608142868) (lf 121510330671253) (lf 121510330671253)) (lf 113643749955258445145505848)) (node (node (lf 121508719730837) (lf 7896044219945569435678) (lf 121508719730837) (lf 121508719730837)) (node (lf 4228341815) (lf 7305550241306580729868) (lf 4228341815) (lf 4228341815)) (node (lf 6241869909) (lf 7453367395972985421850) (lf 6241869909) (lf 6241869909)) (lf 3490079))) (node (node (node (lf 1188972293469110281) (lf 3424633) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 101716168335497) (lf 725162012774154252) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595147913) (lf 891789699818504204) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 8781596026274342125606) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 927828394321764486) (lf 9150485859658302554128) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 96218744414351) (lf 1071946882073083940) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405666967751) (lf 891790799330131982) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507191861423) (lf 8560235117180634153034) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 13745439023113) (lf 6862999529118679597084) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120639529) (lf 7305604282303086018568) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415255) (lf 6272640665065582018582) (lf 135804250415255) (lf 135804250415255)) (lf 14020102025498824900668)) (node (node (lf 105014032031887) (lf 9298140884738121613342) (lf 105014032031887) (lf 105014032031887)) (node (lf 516153) (lf 666609718449569804) (lf 516153) (lf 516153)) (node (lf 14832738461) (lf 9076707896060143026202) (lf 14832738461) (lf 14832738461)) (lf 3244331))) (node (node (node (lf 614413) (lf 981891931754414110) (lf 614413) (lf 614413)) (node (lf 3154485291) (lf 747686058359308302) (lf 3154485291) (lf 3154485291)) (node (lf 1486237360290627659) (lf 9076861010750892507148) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9150666052578913616040) (lf 8560181056392919564330) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 114908697043081) (lf 6420223625954293252120) (lf 114908697043081) (lf 114908697043081)) (node (lf 7583703057) (lf 93466273333281) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 7453160227091591118868) (lf 5436465169) (lf 5436465169)) (node (lf 132507192074417) (lf 1071972167820623954) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2080612379) (lf 7896107269240841109532) (lf 2080612379) (lf 2080612379)) (node (lf 12685107355) (lf 7305676339897124077576) (lf 12685107355) (lf 12685107355)) (node (lf 5973385241) (lf 8560199059796312801302) (lf 5973385241) (lf 5973385241)) (lf 3350935)) (node (node (lf 1319057) (lf 7896161321232462676012) (lf 1319057) (lf 1319057)) (node (lf 855787295642878112) (lf 7305604284502109274124) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 778333) (lf 7748380198661611896868) (lf 778333) (lf 778333)) (lf 3547567))) (node (node (node (lf 112709673787525) (lf 6862891436130552741904) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390292645) (lf 909815645347594260) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114897932) (lf 7305604285601620901902) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873101) (lf 9076843012845057409066) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117108525703317) (lf 8043681219631762702360) (lf 117108525703317) (lf 117108525703317)) (node (lf 1523892) (lf 945866983227408458) (lf 1523892) (lf 1523892)) (node (lf 1522266157846528083) (lf 7453250299084138692628) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 2023543)) (node (node (lf 119859250970779) (lf 8043555122140730982430) (lf 119859250970779) (lf 119859250970779)) (node (lf 4094074925) (lf 909801899304763400) (lf 4094074925) (lf 4094074925)) (node (lf 52232909840411) (lf 7231871359099246788634) (lf 52232909840411) (lf 52232909840411)) (lf 3293461)) (node (node (lf 1026915284316102788) (lf 7896161328929044070458) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8412634141899923931268) (lf 738667312487628812) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 999920078052524192) (lf 9076707901557701165092) (lf 999920078052524192) (lf 999920078052524192)) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p30440 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf94234447187ca11c20adc1dd02b505560ee815482af07740ab446b87ca11aa237c3e508dd071e0ec81c6839707640e5445583be11527d9c3e11f653ede0ee900081130e5c044483f80423eda3dcc8410f711f761e485e9107e1f723e9c7d3079141261e487df0fb9411e0dd80bea08b189c26890438056108226ec0d1011d135e0dd817e85af13742f784d685a30b441e782d6a0830f9c003503f9dde1e8a81ec36f04dd40ee333828b04d940e67d3840aa06f0afc014822483cf08ac0f35035884a40ce7d48408a0633e9c1f5502f841a40b618a82fc9fa70f947e9502b80163c0a814c22d0419409e2cb8470a04b08b43db49e98046001a4d7c37104d922fe4d789e9013a22fa3f8c8290fe1408e783820e905320ec41450219dd21f8a80ec0272039407e0058312a03b06ec09d48279092209a786cf0d041d406e00981fea0331824300801507fd405e21283eaa02b08dc0ff4057813e02844c3405580ae000402a501383a603c419e8146a02300e416d80751f85041608283970351403e2e78754829f053c087445589f20bcc074445388a617e422a500d89de16cc2ff46d58eb61b52805c4f701cd06a60ed81a8a01309947bd500785d60a82802c3df060e0a6a801c3890e853ece00786111f65400609483471fe13ffe30a83fe9ffb185420144a38bd617bc2514ffb8ace174c7fcc4e90bfd3fde01380bc9efb005c7be4ff583ae01dc2d681909fe7074c1c28075032120461a085630bd220440a14ff18ad6055a7f7c01f01ae090c02847b78f6e08327f6c2bf04dd3fae19782fc9fd30064003478d8f1a0fb27f3c011021d0cfe19f82309fcb004c0034fe38c3a195a7f0c48b01193f7e41b8775902e1dd27eec2df09ca032a7edc50102f13f662a481349faf0f8c007843507fd1e7640b879c9fab188422c4fd38ce618327e8c3f1094d3bae1f18eea9e2f3c5c36b4fcf8a02148a7e6c6131f97187c30644018c3210027e4c1d50b5e03bc7df47bb906a1eea352c1d50d491e3e420878e8faf1f5c1e44fc78c2618327e2c009000d3f0e0ea8147019e215e3c788410ee11f2e42b87ca8f27205c3c94125824a001a7e0c1291e5d3efe1c4819087071be41c14fbd8bd220463c7884110211dce00880068ec71d8c3b94fbb8016001a7dcc01908053e1e00c8f868d4b051c35281909f6f052409c4fb59f320fb27d9c44907fd21361f787779f3207aa3b3c7670eed20ce01480068f2f0fac3c6cf9903d11a963cb884d0f191a863b188328cbf1a9430186a08cbb197c300865c9f6301140034fa587d23e927d7c24b03fd3eb601780069f57102c7d4c3ed1f4f1f843f64fa581da14aa7d1c2df09ca1b5a1c1c3830e893e861c485af0e421d1441e884b909a212a7cfc3ef1f3b1fac3d581ec9f373c3c1064f998f521fa640587e88f2b1d9c3ca4f9786de0c027cac37306013e4e1b981769f23189c2104f0b8f5a1da642387688f6f1edc785840a9f1f15242104f8d805e10827c5c64f0e5924de17481ef049d0e1e1c3837d06f224da1c3c931070e2562210c3e308413de62778f789ebf3d7c0c84f89869a0bf2349c6930c193e1e30884029f0b064c1894f7783b616dc7bb4f8383b60e3c1d483de9f030d341a382fc9eff18641004f7d8c260802469c0a1013e234a7bdc2e105413de61f884509eef17342ff4f758ada14927b1c3e109d217347b88f630bfe11842b684029ee713d4373464b94920f7a321c6430c9618327b8c5b10b66100a7b7ca7507bd236646c809d11e11f563ea83c89edb0ec41804f6b8da21aba7b1c4e91ec617fa4f3c9e70142027c4c149e7935202744f34f6987c210027b3c3b3075a0c027b2c1ef04b13d8e21884d49ec31bac5fc483f8ece20623b0c761107d3d7e2f48797109a203a3e1c84d0f853d761a5834505f92056335860c8113076c2df8089034d1d963b288150bd11ffe40b87fe8f0b21243c24f5b8be611627acc61108013d5e317860c9eab0dac19483009ea70c2c10146538ca61cb27a8c6630d3d290e52183de9e9f0e3417f4f4d8cde12727a5c6710c193d26311860c9e8f183c3064f4587220ba41ef4f438c2e186424e415383ba054a7a0c3f108b13cfe331860c95832b041ef4f3d8cd23caa79dc6eb1a0d3ce66ff86e91bf93cde2b88f2e9e6b0c3c0844f3394f20f7a798c6290c1905660ee857502b13cbe0ee8158838b07641d681c49e5b19a47944f2b8c4e1832794c6250c193c9e30c860c9e4b0c3c17e4f2387ca19cc2384f1f8ce23c7a790c3e30a8e141a3e7c8570f9d3c4e1f38f129e3f0dc41374f1d8cd2183220cc3e308313c6e42687969e331d6c36a8f17879220cc41a87d89e2b0a5c1014f138a361412401c28501151ece42b88028f0f1ecc41587869e0f3c1c20447f590161fd2788c01f017d3c3e3d087ac8ebf1d7c3db4f0d8f6e1034785c75f0fed3c2600681fe9e0f1fd440587b4900f003c77947ef8fde212440347ab8ebe1eaa782c3e5002a122c2014779908e1de2781c021000d202641588089e030ac41074eff884a102277ec015000d3bee0c180fa8f43211c3d04ef981a2007c06047af8056001a3aec75d0f5e08223f0c8470fc13bde18d820c9deb009c0034ef3803e001a778c47507dd3bbe42487ee8f7f20ec3df4eed8c163bae2a485069dd321243d74ee789561032772c21104a1) (ReplayFast.packedGroup 6 0x457e317841ca2bb181c30086a30d3a13c4372515b8016185428d8fb91ed2140c28284470b9640323c5c121081a1e2c3fb51598aca455e2e985fea2ab1cdc180515380023bbc3b58ee90816010c106852d027a0c5409c51518b2a11ba8a7c3ad0ba205d40e447039dd23bbc2058703041945361cb81a48e170d2483d872d0e16449a8a5c70d20f545262b4872aa28f15942808554a28b0e447a751438a96140a329c3530ca543162d7884b0e8524ce24490c480f724cc03b807b114124ce49980791101450617980eaa27f08b431e882304191ae62b38575027118fe89f91410c1a18fc35c86e4a2831a0435a86e2a27f1a2c32286e6a27b002c00481a8a277004408451398aee1cb289bc6090c0a195a89ac5950a0941ce24c9072a26709ac1d5826ca26316f4282512f8b6616e4282512d8126023417580e8a2570444085834d1e5d44a636c869ea24f198c7a34283850609aa892c473095211b2891d111137d25660b189588eef1ddc1f64a11846e088a4bfc4c708e1207e33c8a108c731b4431c8f6b1052207a466c923022a2332463c917022e231a4b3c967136205844fd497d8b3205e2488c91112fe059c4be512181a2013a88fc67106ea09b288ec5af0321446e3b1879aa233006c0ff50f387c243ca88bc53506361eda88ac7e907d9444e338903ca223281c0b08970a21f0694048510d8a4a0ff226ec00909b9442e28583eca213064c049510784521eda882c59708dd440e009801106254406245846ca1ff181400350fd853a022a504c6d10956282280dc285203543ee00c83fea1f3007c0dc5015801a405287bc22b041543d61978132a1e7006c00350f1860a07aa877c28b093d43b62548f0c90471d7c41150eb862a0c0c17e50e98cc21832873c48f05353e767ce83eaa1cb08ac10650e38562082a870c025083d3eee0128fbaa1bf0f8c0128fc49e7f185c79f50dd83ea0bfa86dc40921b31dbc3fb50d7805206e286ac3e10c2a3cfa869c237219d4346332848f08d9433e0118220a19b1bcc0f55031884a40c2865cfa7081140c68188408a193185c30650c786260bfa862c66508d9430e36587548347068c0d38393021d43062de838f034d42fe00d83fea17b0e5c15050bb8062089285cc56d0aca106285bca630bfd42d62cc8504a1670b9407550b18ad6056a857d07d076a42a6854874aa15b0c3c17f50ab8a12140a854c5eb0ea9429e30990a58c3a1832851c427187142862cc8506a13f0724062509d87220b841ef509b8c4e1072527ca4f07bd426655383dea12f13c43734cf98a1633e284ac30b06d9424e2b88156a1230bb437150898c464222847c42716894236297840aa11713ac20e508984720882843c34b04ad3bc62888ef0a10b14b420f5083806200ac64b4f5988923d62840c5491f1e107c274841f0a0e10ec83a507f8a0a140c29b9074a0fb1ce41da900e80a70024029507b86921ca283cc08d072e0a7283bc5190a0941d62c1858d0bfd41ce00a83fea0e31ce43a583cb0ea941be3d09058a0db034c045506b832e05da834c3731069419e27586e2a0cb1b4431d5063847a08820ccc17903b606642ff50618636083a82fc00f086a3da282ec42f0839416e31084330839416611481e89eb3003c7ac505789ce0ffa82ac6210866107a829c6590caa41461a9904f8ad21ca2826c3e10c221832825c00b00a5404e214840aa02310ac59f436d86c20bfa1b2c36506d9170627980e886db0db41ef439b8b820e6c0d4483d907a212c3a0500b8c520aec802c2330441125e24b8402a0070ecc0e64fbf84ea3e827d6c42708153e8611781e89ebf0b2c1104f45854e1b3c3664efd865e0c0246cc32f1f29234e1f080069093186420148478c32006c201484186e60bfa41dc01b040520d60c9817c90570f8c7d648258da62076350880c90370e4480241d383a63d7a408c4e3202107560ea8810902f1d5c7d0480b91a623622afc55f2025053e005814e8fbf1d5c80143838eb20e0a3e8c1d31f7d1c861a58f448e3f1d6439041d78eb21c7a0c6c1d30319063e0e9818e8323074c0c840c983ae032238ec7590e391cfe3ab873e819f075c06740cb83ae032a36bc75b0dad051e0ea8146828707540a1414583aa05123a0c7570e811d163ab87448e871d5c3a146d38eb61b4a3e4c7df0f911e7e40b879e8f171f443c547818fa21e023b7c7d10edd1e2640587888eff202c3bf476d90161db23fec8350ff91f1641a87c48ff321043fc477d90561df240cc83b1049204e424881c8ed721243b5480f908e206a2f4c8190bd1203640985e88fb7203c2f447d9901a17a21e4c7db079107463ec83c883730f8477e410583a206e2066c1d70199020e0418104a013077c8054fe1802a3f827f8c1dd1fe1100600d84009fff0f847ff5001871a40227f7c00d1fdd3ff61f08ffc9fbb075c7ee4fa38eb63e8a7dcc3e11f713e3e0178f8e9f0f0f847c34f7187c23dc27bcc56d1ef124de1a589369007004c4014f5987c23d62075c1df01d503960ef80e481c7077c07140e983be03a20d2c1db03490ffe1f083fe81cf077c07341a383b6068a0d0c1db0341069e0ed81a688db0f9423641cd83b207320e4c1d903910ff61f083fc88070f84201450387ce140a1fdc3e107f5107e1f1841e88370f8c20d441d87c61072282c3e70a09141e1f3850688d3)) (q (ReplayFast.packedGroup 6 0xc540998a3f13e2076c01a801d243e3bbc3b580430232488c51d806300c2291c8b88a40a44700040ef81d9017e45ac2548a47080e01ac52584c71499487e0ed81dd0f461f8c91148e583b207744bb811511c927c60398a4900020f6c0ef81d907ae0f741e881dd148a27c402a8a1b243e28f400b8a430452225c4bb88e5244248941038315022a04cc51f522583b607743da87ad0fd21e84911c3ed03d61424181810ca44300040ef81d92441487e0ee8073149217ec2fb80ed2446487a7e7c5fb0bee3f3a47fc1dd03b2235c0ed817911fe058c520522393e2077c0ee80551436291403980ed244600042fd81d90bee03c409f8a3f026a14b49128037139e1edc2918549149548962fd81df0bee22e629588b8938f077c0ee89c711ee00dc456522381da01cc52480010bf607642fb81dd062a04cc51f813f243f14ac529851111f527c652283db07ae487451e89f1062a0bf40f9831293e3089c00081df03b207744f8887311ae487c910c2a7013a02f451d521f80e629241ed83d707ba0f4490f8a1b001a290c10487b50f5a1fa43d083ed01ea07aa90fc0431e16081a4f8c22700e6292400085fb07b607641eb85f707ba0f440ee80f101de1ddc521800d03e6286c4f8813f0a4228fc09a852d0a921edc525521d87b60f7400b800b049d486e01a807314920f6c0ef81db07ba077444088cb006e24b435a82a724320c54108824f148a005c0f98207147a25043da80f3222948660ee81db1196076448d80010266251408a8a3e8d6b076c0ec891b03be220400080bd0d6901ce00083db03be07640ed83dd03ba006c0078015003228f450d80731102246c465813f006e28fc4968133049e08447fb86b5a43624ea039c00f002a286c1e883dd07b60f5c00d8a4300e6089c11486b5148901ce00780151436006451e9219027e01ca90dc09d147501ce0008015147e003c1f490f500e548660078015003600042fd85f107b6077c0ec81db07ba077443988e511ae093c87a8a3f012e057c51d8a41017e02f48b581790422291c47b806b0236293447e921788ce165c23091f10aa51ad600a83d107ba0f6c1eb801b148600641028003000217f490b822f14a2188c30886590442183435a86630dc5192e000864aa42f28f40ee88e50c9704fc8ba407380020f6c0ec81db07ae0f741e881dd00e6006c00a80191486093c51e8a1b148a08a4496897711ca057c09f80ef148228fc4e2817705ee04ca039c0010bf60f6c0ec81db07ae17dc1ee83d103ba192c5618a2b0026004455a824f14f608a4496897711ca057c09f80f115422a344e781791f9e04d2038c1df03b601c40398880a42b10ac2128a2ca39f13b48e7521386960d0c11152118a22483e215871b07da47cc31e4f1580263c527bec30f1ef948361af83dea41706ec26b920982ee16dc0d4488f887e009420e4879911e045443c520785fa0a8e1c58300853f0a7c1ea82a2a40b183c852520387b20f4c1a1820103f6185c1504eff89663bfa900c00505de0b8c060513785c60b9c89b485785be139436a455b8682158c0a288570199155e2ad85ed0aad47fe2b38550a3fb0d14171821104ad47ee1a0871ca3f317740e6413b804204ea0e5d1fb060207141d681cb0a8a47e28fdc3b3025e072c8fcc5d10a0d40662459018a3ef15b42b2841e852b0a5414783de85270a3414983dea3eb0ed42ea87130ea947ce3f48820a3e3131c23651ef8cd21b328f6d1af21161b928f5cf7321161b9a8f4c62f0062457c210856708b1479e1739163235e457a7afc0290c523d7a8f2c6230cb1478e316860ca3c319ac265846ca3bf1e043f551dd89ee03a28edc4ed0b9a136a8ecc013091e0a5c04751d784460ec41a1909ca3ab0a1413651d3800207cc1104f5b89de3d6c25351d1844218040ff51c3850a09ac13691332385473e17280b501cd47362b9856f0801472e33983b1075209ba7fcc3b921852126236801b0c32212423790bf0ada17342d88ff8a31b172c8c651c380260a1480d91b52386080a8e4c2a704d5470e1c591c2a38f19b413551c58c4e1b328e1c2e307bd47062df81a8a37f1f8c1f651bd8b7a06a28ddc203069607fa8dcc00d048e08028dbc42b07d546d6142801320360d2c10151b3804e46c628385050aca15628afc03122bd46be27a86e4a35b003411b91a4a35700a431482cb044946a63b78040a34f16e42ff51a583fe0e4410051a38a9e04e28d0c2390c4607fc0008222a33f00c421044a5a02a08dc3008222894312942fa84a0a33b15a4396476f8ede1faa8cdc42707d5430e2ec90c2a333008c11f821ca17718bc85d5197827e010a8cac42507d9464e2ca8506a32309bc1c6826aa31f0904867518d8ace40321b1c36304d9462e2d9849ea3130a2c81d8091011e0e3c0b980110349461e24384310bfd4616317803104de08848c1c26b07520d148bd518184de45ec135412f876604bc8bfc5d7039945f6339826ca2f70ba41c683dea2f314441f65177805245aa8b7c1df03ba008c8b75175948a43d451f516f801a45ba87ac1d903ba43d28b9c1d903b645c61b78176a2df08dc026516d83be07648b54f35802e076c0ee8f34a2d70afc05e506f8452082c83787aca2d307640ee8eef1dd210341068119023623428b3c019021545960ed81dd0215458e27586bf05ce1b928b0c7f51041) (ReplayFast.packedGroup 6 0x1f5a0c6c1df03b2222c0ed888102f222f40b18a7281e7078c0048011002601cc00083db07ae0f741e880f3143e29ec7b7831d006e1ad40c785e50b4a16a43bb878d07020b6c325809702be032c88d818c8c97287c01b83db07ba07644bb864b1359063e00081e30026004400480f3063a1ad40ec81db0f3e063c0bc89ad02ca29ca3cfc00103c6004c008800901e60c7435a81d903b6063c0bc815f14e51ad650f803707b607640ed83dd03ba246c496824f0d6a08440998945022a29c235ac1db03b2246c0ef80bd0d6a24ea0c7c1e3002200240798a1f063a00dc1ed801307ba01cc00081d9031e25dc325c24f0bf617c41ed81df03b20f5c1ee83d103ba1e7c1088133132629c408c89ab0c96295c05f916b1e66019c0358a73242e29fa325c1df03b2076c030806300ca026c5398a7914fe26a432581768f3f077c0ec80bd1306026452b418f94f60f5c1ed83dd07a23dbc0ef81d903b617f42fb809702be295c539818f017e02f40bb879b0f8a1ff43cf879704e20e1416d809108c2127453f867500d609ea3cfc3db03be076c1eb83dd07a211cc270809104ca3ccc14e806b0cea11f218ec1d903b6077446588d702be0c7235ac09d14ad0c760ec81db03c600440798a7302f216640ed81d903c600440798a7302ee05e40ee88cb00e629ec2fd85f71502148c47d85a90a16063c3ce88530639192e132846101210c76398890501eb0e243a040f381e601cc0f18013002207740ed88cb0bf617dc18e80f50a5623ea18ec3db07ae077418988f4840f17ec2f8862d0c5e1562082c5fb0be2077c0ec85fd0bee0a9c04e810481e7078c0048011002601cc00081d903ba03cc515813f006e2a3409a8133062a43d42968a2b027e2a342fd83db03b617dc1ee8ac3049e1edc4968ae501e2152429189ce820b02f485b40f38002078c0098009040e077c0ec81db03ba041401b80f301e203bc1f687e30fd63ba43d581ed04e2024418e8a2102660c540a0864b041e289a18ec1e303be076c00080130012081c07980ef01e20fb43f587ab03da09c40488105006e0c74513864b83be07640ed864b143a02fc8b58a2900ce01ac5118a2f08c205e2325c1d903b6192a18ec0f30002078c0098009040e03bc07883ed0fd61eac0f683850fc63ba408282dd006e0cf40ec81db02820c74325c06100c6288c8b88a28863b284c0e780c90eea0f2418c820e8283077c0ec82a7013202f450e40f38002078c00980110012041416e8037067a081c03983db03b2076c1e8891b063a03cc510864b022e0504513833712be08ac37f870d012e258c06481d70ec21dc2079c31d0bf607640ed85f703ba04d429686b505ee2504079895d07da148c3f185491dde102c51646b583b2076c48d8177129605a4511464b83b6076448d85fb0be2077c510811712be025c50e80bf22d628a4033806b144628bc90b8178863b076c0ec891b03ba04cc4a281151441041610383db03b2076c1ee81dd244e246c496824f04b20814311864b042204cc4a2811506720e9418e87cd0f3e025c52c90371516019c082464b83b6076448d81df017a24ec04e8a1d027e43d452c420787b6077c0ec81db07ba0774512813f006e2a1c0998207123624b41278211017a192c49d420783ba0764512813f150e04cc01b83db03be0f740778207138a262c1278211017a2784325c09d14b9081e0ee81d902660f6c0ed83dd21ea0bdc1278177139225dc0b08a9a83c7077c0ec81e31116076c48d89f111ca264c47b8fcf12ee08444c18001017a026451d41e383b2076c0f1835702ee05a452041e383c623dc0ef81db040e220445888e501de2284456420783c623dc0398a4907b60f5c1ee83d124423f3c3258a4513e2486490d83151436081c00687ad243e290a325c8f71f9e078c0398a4907b6077c1eb83dd07a207743258a1b22de015452192270d6a084490c464b840a078c32588f683c7271c47b8001147a002c50d921b13e223fc10281e322ea045c91141e3947a002c50d921b11ca077c45688b103c6228617b88a883c7002c50d921b13e201cc52480170002076c0ee8303021a14240f191a907d9078e1e883dd07b60f5c52181df044e08bc52886230442078c45082650535271e47b80731492077c0ed81dd0fda1f848df82271f9e01544408a1b13e2239447f8205138e22c43258a3d07da142417b810ca37f3bbc3f688f700e6292400083db07ae0f741e891bf147a487c521800d1436486c09f8a3f21ea27c290fc7e10f420fb407981eaa37f0f6c1eb83dd07a2005c90f8a429f9f077c0ee8227006e015450d48f783ba076c47b88ca91ff07640ed835702c205dc52048f793e223940ee88f703be21cc0ec88d7244223bc10d8205000217ec2f883d121ea45d41988a5511fe1564861915e91ff077447e841f0a6a292a472c9f1000217ec2f881df03b2077418a8133147e239411380550446286c316862f14aa1564525853510f200dc47e48e5800207740ec8315026628fc47289f100e6292447f8237002e07cc50d8a3d027e010c47a876b01ea46fa47fc00103ba076418a8133147e27c40398a4907b6077c1eb83dd07a2290c9128a1b001628f4913887311ae23fc08d88fd1f9e23ec07a81eb0f463bbc911c097244628ea913c0f101de1dda912c07314920f441ee83db07ae290c00081dd03b2))) (q (q (ReplayFast.packedGroup 6 0x17451448bb95a60174525406f83be076c0ee88bb11fa257c4e8806f1f9d232e2fd831d09f6026446b85f103be076405f80270aa60f7444c8465115e0f6c01482570bfa115c4658ae5158628ac54685310852278611689d09197026444c846511ae11b4239831d242a0fac3f287bf0dd6232c4e4ca5300ba2b82465c1df03b2076c0bb835701860a9c22f827104c62b82079c465115e232c56d806701e5232e04c81df03b202fc23288af00522b2c44c8a3311ae2bdc236847303b645cc55488f51fc2200c22f8aeb157a09c4465409988ca22bc04c8a6b00c203ce2cd8aa88133077c0ed80991fc203cc449ca3b00b62782079c09903be076c7f088928133272418e80f300b20c7404c89f18dd6294a04cc1df03b64344401809881e71bac536409980c2026404dc59b15410266232846d0bee17f42538473115e0c740ed81dd01320fac1f784230856142428680f3143e004408540998132018423288af0bfa0f7437387e31dd2209c8b98a9b155643dc04d8a9d13e22ab2449c05900c2166c520409b83be07643688f6b014a026c44949f18c520b0436640f383be077400480f3009d27264e48a6100ce27862cd8a5a9393018403189c78b362a7a232c1df03b60f5c1ee86650ce6119433589c5111a02440468013053927160ef81d907ba0f4406180bf00520b3a446c88d148e018c51d407180e201ca4a0ca3f00ba2a2a457c31d03be076c4a088af1fc21bb44be49a99e3e2a7a4bec97d14de01840318ab122e62b8a4c5c52d0269260e0998137005e15424becaf109f617ec2f883db03be07642fe83d103ba235c44c80bf0aa2114457e8a390052009c4a28427066e2a644fb89ab022a23f2457c31d03be07644be88d7017e00a401386ed14aa016c2cd88ae92fb0c744be80590dda29524bec31d12c71bb4537495d804e02fa4a2c52f0a622a624a0c46d07ca0c7427d85fb07b6076c1eb85f703ba187c826860d11621484309860f128225140f1845f04ca021c08590c6928b0c743758a6d22e601845574941863a0f5c1ee829d08be1bac570806314d924ee2fd85f10bfa17dc85b806315a124165468797150d223602e805914c121e60ef81d903b6077443c409983be076405180a70132223247fc423044e196a43cc8cd00de21e2458c5fd0bee4134306860f094d22660ef81d91e210c7644c831d07b60f5c1ee83d11162016c2ca8a4e916322c418e407183be076c03888b500de256a47bc5fb03be17f40ee804d00aa003c22748f580b629145258a510bf60f6c0ec81db0bfa0f7450d825708ae08b4214892d02be25da457ca9d15462ac42fd85f107b6077c0ed83d1066e1564542831b115d235e0ef81d90056131c05f48af8a6a22bc037894681e700942fd81df0bfa077422780f300a922b6211804e9133235c18e889914d2018445648d78b2a0c7244cc31d1132165446b48e794562ad48378ac291cb3c3c0f448d783be076c7f0806d0ce617ec2fe8ae911ae02348f8800908a22bd43e68a3091af077c0ed8fe115d2200c55d81e3057e2b2422f827107ca07642398461010e02fc779802b14622bd4465c427117b08a43cb4899863a226403388b18b2a22b62cd8aa691532a8c2138a2291330c742ca8ad888bf077c0ec81db011602440008461017d0c7618e845f0ff71fec439c06b00ca29823fdcad50d6b018c533445f863a117c53380610ff5117e034806522e6296a18ec1df03b2076c22f86b5063a19b416380bd0002023445881df03b202f4015801f005200041378ff722e621ca18ec45f0d6a17c40ef81d903b617f418e84d3017e000404688b111510c7622f86b503be076401580bd22da0c7402f8069115a0f6c0ef81d903b617dc1ee81dd10060244046918904e20994004801502ee288c1278aa1153a2a6c555822908ea226447380390f2d117e22f86b48f9b109c03946b583b222840ed86b503b2076c03587cc88bf077c0ec845f017e02f42f885fd22da0b1c269831d116217f42fb81b9093a0dc481d48b9944208a454348b180d2017c456d17314810c7618e88a9949a016c3fdd17315490c761ed81df03b60f740ee8803063a0024026804f087e09423cfc1d903ba3f6218ec1df03b6200c55c8671158e0a9c517822904161eb43d0837103be076c401826d04e20c7222fc47303be076c2bd80010052007c01580270f3e2284454867104da09bc13882a7058e117c5528ac7145e016c526880320de2ae222fc3db03be076c1ee805f00d22a145208a9d14462a8c55688030956093c54d845f045245a43fd48a991420f6c0ef81d903b60f74439805f00d22a145208a9d14462a8c045880304ca093c54d80c3045212a48b487fb08bd21ce45081df03b2076c552805b149a022c401827104ca030c25488729143228456a806715492286034888180d62a7a439c3db07ba093c5638a2f15e62a4455c888106391e7e3cf917310e5220611491690f4521ce0ec81db0f9b25f456c479f83b2076c03586b592fa2bfa325cad3084e28a218ecac7145e416455c41e383be07640ed80bd01860004230808c831b17ec2f885fd0bee42dc2868a6881e70f6c1ee825900460942039c5fb03be076c2fb81dd00e6078c00880f3110221cc0c680f1117106360ec80f303b6078c008818d063a29cc39b8176863b077c0ec888b03b6057c440418f8f1e) (ReplayFast.packedGroup 6 0x6924a2c5b7229925061af82fe92770d7417f415b869a04042b8815a925f0afc110490b8b6e069a029c0e700a603a2482c67308d923d61a7872c91e7122423748ed9f22463484d48eb883e13a421044079f52101a473c46f09ce11c2465c30b05fd22ee00783fc9173204c3d148af886a4382453c36f2159227616182b507bd125e00a849691270bfc1a1830090f3122c23548478bda17bc2108fd508351fce2188f688fdf139c897850722b21412233c66b08e110061f0840088bf0dac1968300863b1df43d3418d80123bca0a0c9330b9a11ba082c61f209901be2fb81db03b217c418e84fb00de026e7c9859c80e3077c0ed83d70bfa17dc1ee849d0122063414e406f863a13ec2fd81df03b617dc2bd806f08c204140a087ef08be016444980710af60c740378461020a05042fb81db03be17ec27d87ef10f2117a038c31d028217dc2fd84fb00e20064292407180de15ec18e81050bee076c0ef85fb09f611840a087ef08be017402d84050bfa148c04d800b08a2119c03847ef9fc20234008852288bf1424254845f147e14c43f7445f89521fbc0ec81dd0a5a14bc09b833314a9050618e81df03b6117c7f089f100de118422f884703be076c7f08105063a016c02e87f3000200640078141113a271c2fd84fb080a17c42a983db03be07641ee81dd22ee093c8b98a9b153a29cc5118a85045214c409f88ec913b101427d85fb0be207640ee813502660ccc2a847f380de118422f884703be076c7f08105080a17ec2fe8ffd07fa100c211861108ae050402e840509520f6c0ef81d907ba007c47b8409044e09443f691770f422acc56e846584f207a222fc10500de118418e857b08ca1fcc43c84650af60c740378461020a117c3f9805d00b6077c0ec8001017a0a9c4e381df03b245dc8b98a9b153a0dc48be82ff060209c41818315111b07b4404cf0f041d026e02d809a88cb0414202806f08c217ec2f881df03b617f42fb8141011a0024228807108ca24ec85b8061111911962028427143a018403184648fe712a40ef81d903b607743f9852d0a6220240468a3f004e04d2404c4050bf607642fe81dd000204d451f8a8d00121144510842700e11fce3f988090dd62bba404c4050bf617f44f88011001211440388427143e14343f7c40d0fde13fa3f9c1df03b60234524840d0fe620248b288a688bf0414037846109520f9418e857b031a050422f88791492227420687f310123cd4453c4ff0a1a28f244ec5311dea28fa43cc3e51dea0414037805d00b61014254831d09f617ec2f881df03b2154c2cd8a9f150a45dc2988879153a3c3415389a888bf063420285fb0bfa0034228807108be016c02e846715a222368b98aa088cf1014232c8a922e6192a22fca49084e286a0c6c1df03b6004c0464105820a06340a081df03b2235c8bb88ba831b0414037846108ce0f940ef81db07ae0f740368091011a0004009818d11ae45b422f829d15ee183c7a4418d83be076c7f0831d09f617ec2fb806f08c2023400885230012000408285f103ba22345328a57031a2874262846521ea42ec52c8331027e29bc2aa853312152236037810500c2018c44684c5154645cc569488d80c60184037846103b6077c046800900260004048846707ca17c41ed83d70bfa0f7426d862f08ca088412c89a922e63d1c14e446580de11840ed81df011a0044009809107b60f5c1ee83d105a60994863410580de118423383db07ae0f741e8846523e2041452f806100c62a748b98ac0820b01bc230846723e2131418e8105028302648b9888c820b0f741e882d509f617ec1ed81df03b617dc7f08091011a09c40008013002200241278523115e041452b8a75143e08a482c8f0f21c504160ef81dd020a297455a8a25056214344e188f3006e229a082c1df020a050444e88a704520ac450e414189f6077c0c6850d056228ac1148894820b13ec0ec8105031a14341588097145608a44b9410583b2076c0ee8141045224bc4758979138622e491381048283076450e8141012e261245cc1dd11d6270c01c8140915f13ec2fd85f70a46077c0ee8aed157e2a0c51a82290a1a227447580390f1911960378461063a119456284fb0bf60f6c0ef81db0bfa17dc1ee81dd00da3f840468ae500260044004824f156e29f42918a2d08a208a42868073113a00e447544659496016c2cd8aa288bf18cc2fd81df03b617f45258fe1011a113c5728009242a01ca04cc09901e701640308a40813328ec02d8a5a80df02640ef81d9017e009c01480c3054e226446b846508da11cc18e81db01e6232c4a0806f1fc2200c22f827111ce48541f587e31dde102c2988a8911722412037c94101e617ec18e84fb0132235c2f881df03b202fc013855307ba226423288af07b600a412b85fd08ae23d44a28a23150a10a4298806e928b03cc8b988ca928303cc465809903be076405f80291132235c232846d08e622bc562894111ea45cc551494191ae28b40ef81db1fc2200c22f8ae5156e09c490a88bc919717ec18e84fb0132235c2f881df03b202fc013855307ba226423288af07b600a412b85fd08ae076c4e289411fc2232c4af874d12fa25142998a8e92bf0f6c1eb83dd07a2257c0338a2915822b4432589e092bf2a845118a9d115227824a0c5fb09f617c42a98941117614c403784291436)) (q (ReplayFast.packedGroup 6 0x8c436086c51346293c15286d50e7e18dc4cb89750e7600d412c8f2708b11cee3ca87670e7919de02b81d9063e170c2bf857d0b8a267c4cd86770d82193a37ec1d9081e13144cb86351601193e1eb85f70c9d19de2f883d70bee0f443aa86770cf317c42fe84d30a8e2bfa33bc66f0c9f1d2c39c42a58c660c7c52781d91346015c46480f512ae158c1a081db123216940ef88890d4e18743e7885712b220dc41783890eea1e7442587d30fbe1bdc37c86770cf226744c48999054a2442118c5fd07ba1aec37140f58b92076418f805704621bf407a85c30c9d17260ec831f07ae17dc3ab85c88dfb076418f805711921574327c35b133d0cee0ec81df1112076c48c85fd0bee01b403b8fd1133108c60ec81df111217f41ee84e509c6268c4cb864d0dcd03d602b81d903b60c7c48c85a503be222446481cf0bfa0f743b287db0bd2214c3de8f1b0ece1e5407a89a30dce193c3268975132e0b7419e873e81eb015c0ec81db063e24642d281df111223242fd83db07ae17f42fb86cf05be03d43a5872d0e522564319861f0fbe19dc33c8999122208c44ce82a513120cec7e4873f00da3f444cb42a583b2076c48c838903be22241ed83d7054a01b488e80cf01da00dc18981ef12e90a961eb85fd0bee0f7415284a70c2607bc1f88658846307640ef888903b624641eb83dd01e21bf43e8898900da0a940f081ef12ea00dc19e823081eb07640ed891907ae17dc07a85c98e96269a18fc16b00af076402b89a10f22280c18f83a70b56279218fc1db00ae254c0ec89a10f22280c3e79111071216bc0ee88f9063e28142b183410e7617f41ee86e303be22cc0ec89a1039e16ac35d89e513fa0b642e484df0fb91f4e41e871e8f23077402b88f9063e281439d81db12a6077c45981d91342073c1eb85f703aa1e423ddc7bb09ca0b7c3ee83c9030e062c3ba87931fba06b40a147bb85be1eea0eac2df0ac60d041c481d50f7706dc0da81b107921dd43c98a3a83ab0e242d784e505be158c1a087dd0bd206cc0d787671fba060c0ea431f8e76015c0ee88f9063e1ee619c87d28e77015c0ec89a103b60f5c2fb87570f210c7e02b88850f760c7c0ee88f903b6254c0ef88b303b226842fd83db039e0f5c2fb83dd07921f543eb87750e0e212c3dc89f90e76272c01b874b0e5a4444319864d0b5e1f7c1188a0303c2139433c80cf13b601b4152473b80ae22143dd831f0e7522160ec89a1074a1f4e3a089f48f77076c02b895303b226841eb85f707121e463a591108e77077447c81db12a6077c45985fb039e0f24383865313f11c1e3c987750ac21cfa18fc1df11660b7416f89cb0c9e280a02bc1d913e20c7c0b080570aba158c4dc89bd06b717ec1ed87070e510cfe0ec839f0e82265202bc1d9063e05840ef889106f627c41ed81cf07ae0d6c4bd803705ba0cf402b89bb0eb613940c7839f132a1d044de86370e763f0c06780ed01de1dc44c787b9067e0784189473b867a0b7401b81d903b60f5c1ee806d00ea060c4888147054a1e440f087bb067d063e19e82dd006e0f240c787750e75015e0ef81d91122073c2fe83dd0dc61aec2d589b30186261c26f80570742285c4f0435b83b20c7c0b089f106b60ce41a08995137a1d062fd870920f50d6e18f816103b20d6c1d0839f130e265410887cf0e821b0c39c474187ba0f443a047cf87ae17dc3a54741859e19c439c45ab8bfa0f742d5435b863e05840ef81d9112217f41ee835b05b20b7c4c389bb0b571af4371435b863e05842d581df03b222441bd89f10bf6073c3eb83c90f1e1dd439f89ad06b6194c4de435b863e05840ec89f103be22440e785ab06f61f5c3c783c90eea1cfc4d6888513761f4c3e7904910aa0f5c2fb874b063e0dec0b081d903b60f5c1ee8a13137e1f7c3a086f90cf2263c48881ef053a096c1ad48858bfa0f7432886e68e7f00e4271873d828e1cee0c180ce8b5707643ad87591376193c4de45a78cde183218fc1db07ae17dc18f874b12e1063e01b82dd031e051a1d1c03508ad0c7e0ec81db124a0e8c0ef888513e217f41be831f12de169c31985ab05b60b6416f8935127a25b435e90908b57158c1a08757039e412442286ef0e3d169e1a085630eae076c0ef88850be2073c2fe83dd07a21b9c4b682df09ca412442285a703ae3c6437f86a70ea9169e42a81db07ba17f4373896d0e7607642fb863512c2169c39f87430dee16ac4b5896707e23d3439c45a783b60f742fe86e712da18d44b08855108a076433b89670b4e1bbc3a045a78ac617ec2f881db0bfa17dc1e8873d0b4e47ec4b586ff07e21d5424e844f098a119a3e5c3010e26141a18fc73b0be20f4418f87550cd21ce218fc37d0eae07640ed89250746077c44289f1039e17f41ee86ff0e12252408a83390e9a1b8c4b682df0fa61f2c18f4a4f83be076444482df1345255e0ec81db134a058c4ab495983b2076c4ac4a4383be076444484e509be268c35d899a919307640ed81dd1192058c46a4a3b9fba060c0a14a1b92de05844de4a1382c216bc4df49f183b2076c0ee88dd02c2233a327c5fd07ba193c37349e1819a27463b181d092b325644d349c789160054880846f23e23d8c1ff49c386020bfc1da89a986860cda4c2c59521863c8a4bec3dd07ae076c0ef90fc92e70ee436382d512bf18b43aa45b78b6e) (q (ReplayFast.packedGroup 6 0x1b0c078816111220dec4f880570cea17ec0e781db0bfa074482487d507921f143fe86a110aa3c6c3c98707135a06140c7814303121f7450985ad030e16a44b38147136e1a3401a83f10f9e116431987d283131b0c078816103b226b41bd80570cea177c0c586d30f9e06240ef81d90d8603c40b0889106f627c402b867503b61a3c3468911136201d413e8ff3244e11fa0c5c5df012a076436180f102c2217c0ef889100ae19d42f885fd0d4e12d44d984d909b6116c33284110e721a4c4d8807708f9050e0e780f106f61f540c2904910aa07443b181df03b21b0c0b0889100ae19d40ed81430196177c03a80771222259c34c81898e861cf20c2c1df03b21b0c078816111220dec02b867503b6138427289670f9e1a34862873c828707443ee87630316032a078c1dd11f2062438e85630eb2050c0c281df116607644d088670d86015c0e780f114060b7c27287bb036606bc1d383a50ab6279437b8663006a00dc01c89cb13f2190c8fe40f183b2268443380570be217f41ee83d101e20e9c4f286bd0dca06463aa861f224d03c60ee88f903121c742b18759028603c40c281df1166015c33a81cf03b617f41ee81910c661b940d8904903aa21544ed807514a60244346873d0b5e1d120d8c1df11660b6435e89e483231d6433a88170e3e281c422868f20920b6c4ed4189828603c40c281df1166077447c80570cea17ec1ed81cf110a286439686330fa6280c7c5864d1396015401b8a368287077447c83410f721c72078c1dd11f2219c02b85fb01e20ce41a086f70e161c72078c05707ae17dc33181df116606244ed807505b606140ee88f903b2268443386c30cea17ec2f883db039e0f440a180ed030e03c40778a0113de14ac29283130c2a1e440f083010e3a141c306827d0eb2158c38a87c30eaa1f5435386c70d6e06dc1d385c913d9050e0ef88b30312276c16d818503ba23e40e781430bce178c2b18ff30e3a1e7444283c88287015c33181df116606244ed807505b6077447c88670d8617ec0ec81db0bfa20444fc81430bca16b42d48fc312ce280401a803707e2272c32184588287077c45981dd11f206244ed881113f201d416d818503b2268436185fb039e3fcc35287990f3a00dc3c789cb0286194c0d7871d0eb20f220c4c18503be22cc0ee88f903b2268436180570bf60f6c1eb81890e7a1d5c2d781d5078e0b7416f89cb14063e2c348871d13f61be42b184e100ee27bc0f7831301da06440e9879903621e3c0a141d583121cf42d781df116607644d080570cea17c42fe81d514061a444fd84e100ee081c3b187fd019611f404a809d013e116c4f289fd0d7e1362103c1df1166015c0c4873d03aa280c34889fb00ee1a043458757030a077447c88670bf60f6c0e783d70bfa17dc1ee879b1fea3f2407680f113de0c4c500828703de07d414b852b0a4a291c4e583ff040e0cf431f8a4503a20aa44f241d58eae06140ef88b303ba23e40ec89a10d86015c33a85fb07b6073c0ea871d0e5a22143198fa3107241241c0c3390e821bda0c4c18503be22cc0ee88f900ae1a3c34286990d2a280c4fd82df09ca01dc2d681890f36064407680f114020e0407789ee870317dc2fd852503be22cc0ee88f910ce015c1ed83d706260a1c0f789cb0c1a1e4410380370f96193c38e89c30226156a0c4c1df1166139416f80570cea17c42fe87630ffa1a847ee847d0da60254258845b0d4e13644fe41858d86015c1e183c5070a06241c081850712276c4f78a070d1e280c3eb81df116613940ee88f900ae19d42fd80cf1f861dd42b188370e3a1b5c31988f48faf276c02b868513de077c45981dd11f2219c1ed83dd006a00dc01c89cb13f207bc32182588fa70b7c2728f168fa3139440e8fa28f9f07640ed896d02c226ea3dec6611e511c76361871d14091e462fd850722960c0239ec6c303b2076c891471d83b2076c50d46f78d8607640ed89f51322058c4a146938cc61a4a36ac61d20991b0e0ec81db02f62abc1ed83d707ba0f4437486eb15621f2c84c46c18cc24812233c4cb08cd0b4e1ee83d1059a18a4169467785be1b4a327c1d913420f741e88095013e02744fe89e50d920b4a2e4c2df09ca2092103c3e706021834283832f040d16ae332848f08dd0cee2fe85f707ca0f8424e431f83b6077c7f085fb0bfa077446b801f22420134125844e854b018c52d423188a201ca07ac6ed1561015e0ec81db02f6015c327866f0ce22204552405781ea05bc02b40f583be076418f888901ea139426f89a30462266a07ac057119203d44ab8563068217240ec81db063e24642d285f1039e0f5c2fb83d10cee1d9442182a50eaa1bfc38e874b0dde2562152c5c900ae232407a89570ac607640ed831f123216940e786770bd21e543b3876510860d040ef88890bfa0f74360899b054a1b9c2d586330f9e260438f895905b2028437b873f0196267419d8996854b076418f86c113361a9c2e48057119203d44ab856303b624642d281cf0cee17a43ca87670fb21ecc3b288370682077c444885d0bf60f6c2fe83dd1346293c15286d50e7e1cec31b8997006a25d412c845908ae18642028627096e02844c086c30c191b0635385c900ae232407a89570ac607640ed831f123216940e786770bd21e543b38765106e0d040ef888910ba17ec1ed85fd07ba) (ReplayFast.packedGroup 6 0x73c0a285e909c2139448e8691124d05160ec81db028903c603b86c3019203340b381d903ba076c0b688c30682077c43d875900ae073c0a1891101e205162d185a112521a6448e40f18d86076c0ec80c9019a05b40e780770eb2059c0ef887b03ba230c1a081431222158c42c80570cea17c41ed83dd07a203c449480cf101a1a84342868f0d2a249c16f85c90fa205ac3ee86a70c66243c1bb8755122a07bc306862d04a1050e1bc82db209103c603b86c3019203340b381d903ba076c0b688c30682158c0ef887b0eb2015c33a81cf06fa1d0c824885305be0b6c3b2892712221384348891c819f076c0ef81d910f61384272891d0d1a249a066c1df03b60324361814302c621fc464805701e2168c2d0859f12b225344a88683019a00dc0a2892a819b015c36180c901e2168c4ac814302c6076c2d0894d0b3e25440ef887f019e255442d8077119219d40668095013a027c49c8169129d05160ed894d10b6077c43f8039028a190c4a540cd83be076c43f84e505be0d042b185fb0bee03343b887750f1e20dc0a38fa301da18d429583f1129505160ef81db10fe17ec2fe803500723d044a540f183be076c06486c30286058c43f80cf12aa139416f885b0b8e01dc46483410ac61d6402b86750bf60f6c0e785fd07ba06243e885e9125618cc31a87671296198c0a2803501e105160c280cc819f076c06486c30286058c2e380771192158c3ac80570cea073c0c58145125605bc2f4880d0eca1d9c3ca87fd10a6064449880cf030e25320c8c18b03be076c43f88c90682158c33a83db07ae0f743478959070624fc0f7831301da051c01a803904b219444a540cf83be076c43f85fb0bfa0b6c03c80cf08fe00d401c83e91296194422c4187831619d40ed86910d1a0e1c3a1895882df0324361814302c6076c0a2892b03be21fc26f84e3129e252c3288186828b015c36180c900ee23241a085630eb2058c0ed81df10fe073c46485c703160624270894d0d1a25643488387006e0b7433a816f0e8606bc427878f0289062e0ed85a30b422564346894c831300dc16e81850bd21d9c066416f83be076c43f8675039e1794270894d0d221a341c38959209221543a1414383b2050c4ba81df111201dc06486c300ae05bc27084e51332268c33f868d0e7105be46481d903be222401b82dd03b624642d2885d0682158c3ac86750be2073c1e8873b107217a42e2899b02d6268c0c386bb032105ae31b8fa28287076442e81df1112015c2fe83dd0286293c16c898102de1af43724143819207640ed89190b4a21740ef888900ee1b0c46483410ac61d6402b8675039e050c0b5863302de1f444d1416b83b221740ed891903be22242fd81cf0bfa0f740b589a30dca061c3538a430d7a266c3ec85e913021ecc3b387950e76028425b873f006a101422b899682d719d42f883db039e0f741e884e50b9217a4353873b0eaa00d4331825704b218b4864414383b2217436180c9119201dc02b86750be20f442f0857f0afa17142e1899b133e05ac0c389a303121d5433c870f0cc6050c39c418983b2076c48c81df11120d042b185fb0bfa1a9c37e8677106e20e4383873b0746265a0c3c5fd07ba1aec372416b83b2178442e86750c6605ac36b89a302df1904893416b8c66076442e88c90682158c2f883d110621d840eb86ff0d821d5203bc0c90d86015c33a85fb07b6077c0ec81dd02d6058c0b3888911aa269403b86530e5a3e2c4cb86331346293c7d1883707021c1a03bc0c90d8605ac0b181d902ce25d436180c902d6059c0ee81d902c623540ef8889006e0b744d2885d00ae19d42fd83db03b61ca4396861f02de061c067806d00ea01dc48889990d0e22c20c3c1d903be22241ed85fb0e5a05bc31981dd11aa00dc16e833d0bee1dc43ba878f0ff220dc2af86d7133a268c32689970ac210b47d2814682df139427189a30c9a265a0b5c6c3019205bc0ec81db02d624620b7c0c902de1b0a0c2c1ad036a3ef40a241698be217f41ee86cb12e613640a1c6930cc611ba078c45704ae096431790c88193076c06489530d8607640b4892481931b0c02b867503be076407889f102c222440c2818702860efc19f871d0ac6062439e8a130fbe213c428878f0ec6062c0a3818300c203220c5c6c301e205840ec81df112227c40c2818702860efc02b86750312284c39e87df10a61c1c4d688510d420e844c3839f132a00d401b897b23fa18cc3288fa30f9d062636180f113e205840c2818702860cfc38e856303b2076c1d08987073e26541ac81df11220dec02b86750be2073c2fe81890f9e13940c589110d321a544d880770b5a06c441b87750ffe1d94065847d095e025422d89b30d9613620d8c1df03b22244272885f0be20f741e886d70cee18dc353897b031f1d5410887111e960b3a0c5c4e500ea09ec3e387c30eea20bc06786d7006a00dc31991fd12f506260ec885f03be22442f881db0bfa0f741e8868d0d121af434789b101221b943aa80770c3e3d2c523418783be076436180f102c2224402b81db0eb61d5c3e789bf0d1a1a3c4d8809100ee28520c2c1df03b21b0c07881611122015c0ed82db05be24443e786810d1e1ce20a1c1d90d8603c40b089f1028615742b189b906b61c720a1c1d90d8603c40b089f102860ce41a089950e821c720a1c1df03b2))))) (q (q (q (ReplayFast.packedGroup 6 0x3b243078ecc8d7f1afc77d47cf8f9e185c30c8c308f9f2fcc30a8bfc8f97183c62c47c98bb607223e3ce730c22393a3e2cdcd0c1e374a3e1ced70c1e3b723ddcd7b0c3236923dcc22b11ca43da3d9c1ad02411e4628687908f3f14342858d2a8f3b0bb4373479b8a1a142c5df4799979618545e8479588f6405a3c9c50b23291e462858d068f1f166c2384757884e1d5a3bac4250fee1fac2049125202d1dc6751860f1d411a2634484088ecf0bbc12c4765866228423b1c0d101150c46123831103f51d8618181ea8eb704f407c47598c06180415f90370552460c7f64757a196466a12cc221044a0d1412c4745881245848324743885608bc3cb467d809e013421182270f2d167e2cf867c8e83147422388ba863b0c74878473f9d72183c75d473da19a18f239dc42722f11c7e213850d0ced1c763758d7a8e2b1bac6fe470f884e1022385c5111db91c1e21490db0d251bf63758cec8df31bac68e46f78dd62cba36bc6eb1ab11b4e3758b488d971bac5bf46c58dd637ba361c3050a2203e435fd1df07dd1af631f804c8d77109c81946b785ca0f7a352c50d0d4308bc34cc13f085605bc3b780428d2b2cf40338b5c8d2710a411791968d1f14c4206468d99d6019c682468b99ce019c681468988460ff2342c6eb1d191a0e6e680671cf91a061db81c88cff42a483e467b8a1a19e6212867787da3e9c3274653884a1e843f0880f03d2405c33d863a8c9f14c4205464d86420892323ccb70dd632ba321cc910dd6323a320cc970dd6326231fc15302ae15d402846358116023c2df81a48937126c2ff45e980d601a463e44af806206d412090cf0446063c25745e78326042a2f2c3830bfe12e423645e38002009424245e18c060d9c18083b104dd177e1ae839104d9172626183828b83022c2e080928b8f0d342b58f2e8b8b10ac11787768b87076c0ef808a8b5f0aec10f448587260e4424283d507260e44074808a8b5b159429545a98662087a2d2c22703d5168e35e865c8b430e44189459f90321e922bfc52d0e2d15f681f84088ac70ccc7ca4561876242720cec19d0125157e8f6865e890b024c279808a870712141c1455d89861504423455b8752156a293c6010a4d156e1d590ba8a530e3c0d245278a6e47dc28144eb88e2239c8ab44e58bd617b429544e38bea17e429544e18046088a0e3c5d1038d137e2558ca489770d1c0ab4397811a0e5c04744b58a0612d428344b783ba076c08444af881e12bc207865d09d61afc37144b58b6214aa257c2e70cb90a6614c829107bd12962088520891b131423888ed08d911fe323871688fb0cc417e4459855a43da216c47111ce176426d44118b6216e423743c9884a102a1e3c4bb090a11b21e2c7ed08150f0e1b882fe878309c48e443bf8b2a081e10387ef08e10ef62d885fe874f0c5410643a5804a10fc20f43a386de0bfa1d0c54f005e107a1cfc5290be6149a1c4d02107d90e1e11584250eed0e1618a87168513109c114877682d30a240b44383891a17fa1c0d18d08e10566797815906fb15ac20c437b80ce32221bcc1091e6e04421bbc3a924190d8e01591b286b71884840431f801a0c7a1acc985030d0d0601580c0867f189c8f7433d885e461a16fd1852175051e273814681970b7c0654339868a480a0a0c48902810b760048f0285b3002489042a9805224ba12ac66511e5094e12a83d904a509f6008910884f7172c8a342078cde45420f7c0230949075e30991a083ab0dbc0bf41d387ce409a064c617019107462b788f4839f00bc3cf41b78c5e467a0dac621111d06ce30b8f1483630eec8fc41af86aa44e20c8c3e12399063e2b4914a831713e48a041898c2a41ca0c3c67304dd061630c90be810716f4041416f88560fb20b6c4ed01cd05ae1f18f5682d319c41b14167a4260bf20a3c5f50bf213a4886414589660ac478640cb89ca032c7ef8676828714d420540f185623c0435888290f61033e19982fc819b0b8416640c980260a5c0ff40798c0e180424083ff09d211b203bc62d0e2d015e02b80770cc61ce203bc1d903b61b0c06480cd02da059c02b80cf0b8a247c2e1892301e215fc2f085df00ee0774461834103be21ec42c87590cea073c33186930c1a247434a8911012201e4526847d22fa20045238359028503c62f883d10d8a1c3c3aa40cf83b2076c3618077019203340b381dd02da230c2b181df10f61d6402b8675039e03c41de839f0742245c4898169019e24a43a188530eca1384272891d124e19fc39c40cf80ae01dc3ac86c3019203340b3816d03b207740ed88c30ac603c41de839f122e0e844898169028e1f241ac83c103be21ec42c86750be2073c1ee83d1019e20343508145123a05bc488868f0d2a249c2e4816b0d4e063c487416f80f209ea0a2c0cf0cea07640ed868d0d061a640a2892682d307640ed88590b461684494891d02d21b1c34941698be20f443aa87110d2505160ed81df03b221ec1ee83d102d61b4c48786a7042209b416740f183b2076c3618077019203340b381dd02da230c1a0856303be21ec42c875900ae19d42fd85f1039e17f41e880f110720514488837905b6051c2f285a30b42167c494891d12421a3449387d30da618cc31a86a712361d541f886930c56113a0a3c8550cea07640e781db0bd21d0c0678928828b076c0ef81d910f6) (ReplayFast.packedGroup 6 0x93c56388bd084610ac2138b01191e2bca67bcad100d62b9a28fc51d0a3e17fa67ac02f2345259e309896699db092c32d4ceb8b7214924fcd0b113f1339e18382fc99b3184432d4217842e0bf253ac6190036090c53a8054994b10947d54c938c26091453a4c918ad6055a647c6210cb12fce00d89f522f6080a5d0d1cf00a90a8e19882a308f916a631685a8965f18b41988af08e971d2c2c185bb0a092bfe2ac84b4842b000410a81fa8e571cac23e81d1233a140a395c72b22922bd62b7850295e3088c171822495df008c018845295db198c83e4ae384760ae48674ae18eaa403c2ea85068ad715ac2b88502858b15c41624adf85d6474256ec44f08ae003c7fe4adb85de03aa565c6131f5d2b262b285bb0bfd2afe331866920cd2aee0108132956b185c0ff4a99801a407a35bc3b10d6d2a06279849e94ff18640ff4a79850a09a253bc27f048607fa53ac2eb03fd299e17582ef03f529563758ade94a714b4281411d8f0a0472528c2f70a0a041c0be4a4f872606a2526c3932379281e1a38a06833b170c2ff83830339290e1168429222d28ee156820a92770ae480245618686266c2b08f1e8bbf180c2ef893a94370c9418482fc94331db43f4804307da04f450bc509021d213e814822d1e16213a50ac109021e16f40d34a138a221dba508c22d2421281e2b58fc0940b18442208658940716c42e785fe94030384126844b00a90b160808156856f0b1415b49fd86520cbc0e449fb8c5a18bc2ab49f9805a04ca4fac01b1efd26ce20889b293e30c1c19282fc93df185c34e49eda286152c19980cf0276276e0ad813692e30c8401689db05f90ace159897093cb00bc24649a9860226a417f49e193c2389c714850f19e927864f08cf919ed2786288850d1c81276e191834d0265272e0bb83b3060125c611989708f9302f43e480c0938700a410e49bf89f21b924dcc5bd034925c613f89b90c0e180c4b849bd805a0cbc10e49bb86de09a24dcc27f056609aa4dbc08d09da02bc89649b5827e03e2103c607040d26ce2b284ea936316c42b285cb0bfd26be7b48403231a14124d6cf6907fe15948d349a7886e422c32a49a589160ffa428c50b10a1268e3768c26878308a482c83c10415268605c817e8207184c73e4085810a040c8e0499f884e441a3b3c6270ecd2526009894886b700bc1ad44af8c5e12ba49ac62f126926761f285a691f3008c47c47658c5a1d922f1c02b0bc50efe33783be91db184c47648178c56205a188c017062117a603285e8933719c44d741418cca050216cc01f05b10f1e33583c6874b18841d243a18c560e824ccc02d21e9265e00480d1003e01424cac1dd03b6042c53b437d8aea0df24c8c43b2019263e0c98176931b0f94003498980ce0184651498787c61eba15bc2b707bd261617891ea85bf00c48b682de930340840b7497b845624824bac43f0cb525ce27a909092e307f48e981fe8eb300a48b6875892df188c257860f0c4606d41d2843f0482174c32d85690aa91386311824109c125b61f18fba926b00c449a496b9e5e17cc0d3496980163bca4b3c24b12c3003410048ed80060014476491d898e00ac48e4935836a10fc120800b126925661f2883292af131c82149559ed61fc420449538dd635424a8c9ff12d205844da48e58ce22392418c66f10611e3e337878e8b4b0c0c2d2494f8dd639f24a6c42504561eda4a5c5650e2d25261008203046a0a4a4a1c65b05e21b8a476c62311d924fe30f8fd2927b092c06449398dd635ca07bc15f01ed24d611091cf00a124c6276892f85de03a2495c6d90cb124a61dd87548ecf1d9c36c833e887b10f420d4927827e047a492c05d1741248e3bc87ac92433e6c0f4459f8b3e07a23dcc9af1e3e09c415387b8923f1bac737491d883a0e04210491b8dda1bac7084919834e043248bc66f08e123e68b788f8922b01ac0328c928703235c263838123e1244e3758baa8edf10ac116816f0ede465a488c2850405243e21b86e291f346b48698237202a088c10082e10762484c1ef48f389a206d2476d089047208048eb81fe91cf0ebc3aa48e5a3860a142e148d580d60194650433f89a20b2c19f42df857e0b7a2e4c66f0b911236335848c919319c470b48b39c861ba472048919ada223e3748d6a911339ec3748e78910b314c3748c509103349c3748d2490ff371c3748dc890f73b1c433c6e91d89217e2548473120921766fc86131d5d216e8f9906490b318042a7871690af0e3c0d048558dd2333a04bc0971319214e3748eb68937125424d46bf8a2211dc35f48518a223402427c42b232d212e740860f1cf92116034884380ce39ba41eccd90c1e334a41cc8b920c9133e26784c10bfd20de034806b1b2920c62cd846e905f142c2868d1c904b1bac6d9481d8dd6366240cc05d17c11796068808c8b9317242c885870bc912be25783a48ecf13441658f5f10321d9c060481989a20b2c7af80c1009610722e4c4710b9211ba40bc53b087a107a408c8d723e2131c8af8381036d2036214813f045a010a400c22d04151ffe3758d108e2b1c546fd47fd8dd63b223fcc6eb1b791fbe3758dcc8fbf185c72947718ee2184430a8ee08fab1f5430b860f1c151f766bd86131b991f6e6b8860f1add1f66723860f1c891f5e212864e8fab383c3098ee08fa734ac3078d288fa3)) (q (ReplayFast.packedGroup 6 0x11ee3fd8999080a02748b981d903ba2a7455383e70ce6288c0108abb026a0c5429688ad0f6e102c44b8a291542089c3f68a5b001223dc3f0814514820fac556847b0d822aaa339c7fb013a45cc55383e703b20774339852d026e04d418a802714b622c43da87f5081212b48c98aa49163266404e9173153a40a41068f0104522aa45568a9b0cda429a339c6730815225e0ec81dd112d19ce4cc809d22e62a740ec81dd0ce6296c44bc027116a0c5409946738fee1d7c3f687a1133202748b98a9d03be076c04a806501322a94401867307822a6a3fdc6c7080a266404e91730bf617c40ef81d903b6077427d8551130604d418a802700421fec54e8a23156214bc3db82291536225640180988ff707740ec85fb080a17c436384fb0aa204d401387fb00c2256a3fdc1dd03b217ec2f886c709f6260c18a8999013a102c3fb875f1e3e1bb4153820f159d1b1e04e846186660fd61b8830083cb09c40f242c783be076c004808c83e302742f881df03b217f435a8ff7058e134a0b1c61d1e3902764ae806f0be20f6c0ef81db07ae17f41ee83e512be26640f88001005e0084337846f08e2136c1fa825708c202747f082550c320a840ff409d8bf617f422b83db07ba095c0ec81db02f20f4416687fb013a058c3638ac3045a28aa363c5fd0bee01c41528ab5094d058e554806114d502760ec81db12ee24b44e9809d02c6296a04ec1df03b227044bb809d112d11864af81f1000201bc0ec81db02f219bc23786c70b8602621fac46107ea1b044be88b0880f270444a803911bd0fd62308fc683e301bc0ec81dd02660c5409a852d138a0f741e8895f13320b341f285fb0be217f42fb80070cde11bc23884a913ba13142a885050a120fd45308f35002240ac90e84a71ef21b043fd81f114ca2b142038ac294cb077c0ec8a830f6e225c4e08977013a2992541c229045a2af2530c3f50bf617dc29549dd87a227142f8875492bf077c0ec83dd07a2009c7fb80bf09962664167495b94de14bc53241e58452079245ac02703be07647fb895f017d226630a86a28f9b17ec2fe84050f9901c60ef81db0b8601c404647cd88a21f3203dc1df03ba226203ac1df03b601ec4ad88b500ea277251cc1d903b605e251ac1db03ba146c8b34a2f89123ffa514c1df03ba0134027822708461eda456c1df03ba003c026804f089222b24fbc02102691e5e2f881d903b617dc3cb80568d671acc32a49c583b207744e249ab885228224c9c9ab13ee045c4c949ab823204544d546398e3618e24b1ca390dda28c23fdc9630ff62b924e4c62910e5087e11c8623043d27161998132932b10a438d913e92c71fec5758429145522b61ed81df07ba07741138257115a1eda4afc2a721d925760ec81db00de05e445048bd807a00ec43748998042013a445c3e31e7921ce33090c88f832b3c3748acc8f2f05dc2ce46c787ae0f74873829c85370a941eb83dd053a0a6c24c8cf68a4701bc29146b583be07644ae42d38be20f441b88f1f1e960c0436382d2854b01bc15246878bfa17dc877849c854b148c152464b80c229a22d3c06114c9148e1b8805688c317c42fe86210c3a136a18fc96314d10b4e3888754854b01c42fb85fd07d2127c1eb83dd05421a1c14d85fb03b2076c291846102f23cd4295850513921bac16941f18bf60f6c39681df03b228745198a39146e1c6c45f41e38c561832043c3e51de501c63258297010e0fa4038831f0549021e32581f107d20a5c038866f010e09c423985fb0bee078c2d386b50a56141235ac3e9052e165403845a79e6a192a0f1c1e3054b169c03785fb0be207642fe819900ce0a922d3c5fb0be207642fe8a6100de01840cc8a9e83c70fa403881e30996148e037847083c70fa403888d70bf617c40ef81d90bfa17dc1ee83d1059e3fdc0f1805703320d5c79a852305a61ad43cb85a7055a2b144ca8a270e3e2a223cbcaf9146a2a0c38f8a948d6b0f6c1eb83dd07a22b4c5148a8b0e3e3cca2d3c2630f821fa40338a2323362a8a169cad900ce2a9a0f8c3e90c960a5c038808712b207c432582970676021c1f4807105a6001c10c85a703ee0bf20f8c64b07d20a5c038866f0d6a18bc018822103e205aa35ac64b22de0fa414b80710cde1ad4300861303e20fa410f80710cde11cc3fd83310f2d1fee90a8a33084e2bda3cbc3e900e20fac3f1806f08e212a4777840915fa1ba457d46b58c960a5c19d85f107a23cc44af860c8d2f228c054888a8c97021c325847307ae0f7414e848f0d0e1a5c34886b48c970fa42fe85f708b6127424f828b0d0e1a5c325816b03be07643fd80050f2e21cc16580bc8f2f116c2f885fd0f2d1fee0b5845b0be217f430686290f2f134c4e287fa8c9717dc2fe83e908b6127c24e828b0c9621ca33ec3e31e55192e2fb85fd07d2116c24f849d05160a5c138847303be07643258899017e00ac51787968c9711cc2fe85f707d2116c24e849f052e0a2c04388bd04e213440358ab30cfa192a517c06b0c9522f622d85f103be07642fe83dd07a20b3c43980bd018600ac269479780d62aca325c3db07ae0f741e88a291582192c45e467d84e219f400f88728d6b09c455c8ad50f2e19f400f86b48cfb077c0ee867c8f2f2ae4563816b145e0fa42fd85fd08a22bcc2138797044e08bc8f28b00958f28bc55c83db07ba) (ReplayFast.packedGroup 6 0x1d603a806f013501d629188a0807700ec2bd81d903b607c403a409b839e17ec2f881d90bfa17dc0cc849e80eb05e4550403b80de01c403a8a49039e00ec04d85c3001228ac0088a7b027e17ec2f881d903b617f40ee819911ba233c0af8aa0807700ec5748133154207c6291806715a101d601d8ae90bee17f40e7806d093e04cc03a403b8bee17f40e7803b00da127c0ec81db03e2166c0bc41f1807601d602d8aa0807717ec2f881d90bfa292403a803b03322a8204dc68712b900ee01d81f080eb17dc01d84fb0be207640ed809a8077292401d806f0bf617c40ec85fd033201d201dc06f07ca13ec038803b0bf617c40ef85fd03ba235c57285530a622304486818d1456114401c8a0c83e301a457341e5866245520e7c1370cde01bc23741658c46449a09ac62b1e7d03d6005808681df297451288d70f9a2ada04cc6611e55025e16091c680f700240e782c680e300ec54b803b07b6077c0ed83d700f604d451f809900e2200c04685c306260a9404b8a8c80e301ec01d8135147e01c404cc3db07ae440a038c03b03be076c0388099151902760378a38812f28d4127407b807601ec0b28a3e80f703d401d80ef14b2079454685fb03b217dc03d8a710a56058404e8a87060a025a0b2c0ef00b22962077c1e5007603d42fd85fd0bee059403681f114e214ac0fa80ef093e08c4099826481df076c0ee89f312ca03bc48342658076093e3758a92846300ec0b2805b150907d601d80f5151a07940b281f10bf617dc295847715221bac89a8a9283e300ec54681df03b212dc000800b017e288425481f108ee2a4446b86bb151d07c601d83ef0fc63bbc3878a8f11ae017c54841e5807603d454681db03ba1424288810d14e1059601d80f5151a077c0ed8a3f026e235c5478165011a073e15285c282cb00ec51f8a8d00121f34510416183be076c009880300e104de291895c81eb00ec0ef81db026a28fc7f0801501ea02342e18523053504d601d86eb1526017c02d8a91150a04ce2cb8a3881eb076c0ef8fe110062572079c423080102760ef81db03ba22ac44180ef10ed02667f0895c80f7004425b407583e22a82039c2871569015e28d8502807702742308673013a45cc1b8805706020c5403d80731e3e00ec153880880e717c42fb83e507ce167201dc99900ea02741b882ff133609c478f83030ce600ec1ee83d1000e009c16a80731466079c51281f705a501ce4cc8075013a0dc417f899b126e3c7c03984230bf60f6c39485a280f719cc01d8075013a0dc4180831505fe0c0c4cd8f1f04e207d4153888d144901d604e837105fe01cc21183db07ae2a6403d403b933202748b98075153a00ec03983dd13320f6c01a8099049e02748b98075153a03cc01c813281e701cc0b28999013a45cc54e81d903ba23440b0837111c502664cc809d22e601d454e81df03b6200c02d8a4480eb01d404c803500e6266404e91730be2077c2fe83dd07a207740e78aa3115210a40798aa11552296c4568aad09b60b5425982b111e200e4452409980ea00d4039809d22e617ec2f881d903ba026455188a9085203cc5508aa914b6184407a8983127e019455240f5813a45cc553833301e9026604e9173154e01cc21183a101e901d601a807303b2077403a803b0132059409b8039026905960ef81db03ba21f401c88c481330f8c4cc809d07b60f7404c413780ea00ec0ec83e3006a266404e83db03be0f740af88870133093c12b86210c263d2a01dc073013a077c0ec81db03ba00ea03ac073013a077c0ec81db03ba01d401dc03b007a21ac436816106e221c203ac3dd13320f6c01a8137049e02740ef81db100601d41ed803513320f7409b824f013a077c0ed880322e603cc04c4137826601cc0ec81db03ba00e4462813582be2342099c06f03be076c43e8165113d03ce0ec81dd06b101d602d8a4a80e704cc0e7802f138a03cc18f8133005e0f8c0398075000d03ce039809d22e603ca099c26500e704dc01a8133013a45cc0398aa30d8e04d41f3823103ca001a118c06d0bf617f400a8230826b02748b98aa30bf617c40ec81dd0aa204d40f2c0270b4d01ce04e806d22e607640ee83e3005e271409a800700e6103c35a81e51562018453741e5813a073c8b981e50dda2a9a0f2c1dd03b200bc09a806d07c6001c039840f0d6a073c0f241f180c2298a0f2c6ed0c9504de09981f1026e000400489c503ca28b20f8c1f104cb04cc525809d22e6016c55141f1813a45cc415809900eb07640ee802f026a073c1f1809d03be17f42fb86b51fee103c20a807311ae1e5c132826700ea18341fb849e83cb073c4b14137813a077c0ed808d0b860a2c19d80071e0600bc516413388f601840ec81dd03e20c54099802700022aec50e899914be04dc296840b0fda1e8417e8303013a077c0ed88b51006170c0f28a5c83e307c4339c9990d8e1f020f8c7fb03b207740f8852d026a009c3398a6900de141a0f8c1f10f6e08a444b809d22e6077c0ed8673112a2972456c66d0da907c633984050d8e1fec456899903b207740f88a1d144e0d66013898b112d07c61f386c7080a266404e81d907a2077401081350a5a22c400488b514be07c41b88358916b02748b98897013122c60ee81d9004204d429689991de628a452f48ad8bf617c40ec81dd0aa227dc518467380c2))) (q (q (ReplayFast.packedGroup 6 0xa9c4be879105f60bfc187830b03ea0b8c17382b3057204dc180833104360cbc3aa900f1ff22b8415e81b10bda1754272899d202a07fc39481b70026195c0bf81a10732362c0348e4c83430af40ff801300063cfc4a881a113321ad46cb8d9318fa25746ca8d991b36363c25886388d6b1ad40308ca093330af40ff8013073125461cc89908f230ee44be82bb119607d235ac79112a214bc35a49919cba262e3758e64873301ac033881885f70ee44be82e103ea0e6414a829320020b4c86e82fb0662084480791a50c061ce24c1c36106e207d4167897d8642339a15ec6030c2e19fa14dc1bb057a07d414d906a857b0af40698ff692cb00044b1c62b0a8e257e28388eb8a06173621088eb0b9a16c48fb82308ccf151c25a42838cce0a0a4aecb3b1b1a10a46c945738ae61ca2487c6210cb6243c32b43db8c260f6c7a4494b8752080c1008345064d15be2b7894a92b71bb474149498a9a130c20d49478572087249fcc910ae212ec7c4492d89323eca495c3cb07aa0b3241dc6030e6e11c20c3c37105fe061c18040f38036186441d81ff0606089c4da91970a1203ca48cc5050a06160429c8230921b16ac86885cd091e00545178615028e3ff42b68f710461061e1a1818722fa472c169490785ee41f2050c0a1041501ce333828700e609b4135820323760b8c2cf457d885215f47d048f7a1b2010a478c4f909e6197a476c8ed084a423a476d0111b59238e7cd81ea91bf368430c8d78908f05e4423817c91bb317c3078c5a917310ac11781eb117218f246bc6010a961c5a468c52d21560fb2096c12d02fd020e85a8599223e0dd4041817c919f00bc20e48cd845607aa462c7f50fd2102489283ea9163109445848c1a05244fc3da86fb222922d680b83eb116310ac5b948ab800222aa44fc597113e141a0eec54b03ba450a06ac0d5011922a62a488a8915b161483b41f183e2141a0d1c1a30215171e2e3810a913f180c2cb889e8f2b109481c8794878b10ac11786530789028605080409157064c4db48a98a0e00bc0f848a59fce2462450c507113f1184282417582ea072c4f6489d85fe224c16948979f2a10041d1483985ca47721ddc3bb10712256178834503e919ce3378672838b04ac801417182e20712446c36b076a0c02441c0010125039e17280e690fb173426c487187520c9a435c005208d21461788651235d21260138772908f0eb40e648398bba0722415c5b9103713bc11843558aee0d5439448159cbe39843688e629013150c28347fb844a2bc490983010b3f0e2c1d581f488f309e423c86d10b3d1f36314864c8f8300040f583ed0606285a3cfc51304611e5e301860720a51e1e82886588ef708bc41c8fbe85ab122c16a472189da2b6a363c61d0c1e24aa35bcd411a8a14bc6a146b58a62354a34dc4bf04611a467da81ec8d0f1bac6f346738b0e11ba325c8511c9e143c67d46498f22395a2ffcd0f0f3e348a2fec34d02a517ee00c851b007517de2cc8f9514a221022f8c5cd108d175e31781b711d6173411845c98b9a16c428983bd0462099482b411d936a04fc08e877a82eb27b42a5819d02ea141a2e1c06b00ba30222d3c5d10bae141a2d1c20f0f0e048211fc23b047e07d22cec4e70ac311041ff455b87ce449a2a9c43f004a01422a8c6ed1951149e337891c8a47109c33b403b8076140a28fc0030c1913ae18082fd0ab60e2c0fa44cf845a483a01dc03b135d12de01d86b6856f00ec15b449b807626b2246c03b0a3d11ee01d8ac888c300ec4d94415807613aa103c03b040d100601d856087ef00ec50143f180762fca1efc03b13c90f7601d899087b700ec47643d7807625221e8c03b09350efe01d91c2877b00ec2674383807617221bbc03b077d0d9601d838286b700ec246429980760a621acc03b138d0a4e01d829286a700ec1bb429580760a5219ec03b11390cee01d915a866b00ec8c04327807645ea18fc03b06790b5601d884885a700ec84e42c780760d6a160c03b20fd0a9601d9074853700ec1b2428f80763fea133c03b1035099601d8f62849f00ec3904231807617fa0fac03b07bd07c601d86010842173447585030a4e0ef20efc56f035e1cb4193813883bb1804016833504461c5c32483530ade1cb20edc03b03b211b423883f1136210620ecc48108d9073e01d802b083626c4238419d86660c020ccc01b14fe27d430981851ed21a4432c865d0c3e15bc1a7872882c30a3c1788a7e813b0ccc09d403b813a00ea0afcf75080504de30c9118826718548744071919a251a01dc03b03b6077c09b8fe100e103be007808680e3057c03840ed8c42449a04dc625102901ee24486650d3500ee04e803a80eb0034565406f8c1e19941f28fca807701bc01d8071948201742918a9e807701bc03a81cf00760a9423980710bf617c42fe813300f605845398a23153604fc3618aae80df01d40e7803b054a11cc038805b00c2026c0af807b0b860584077806f143a04fc3618a6c80df00ec02d806100ea057c03d81cf054a170c0b080ef0136235c076806f0bf617dc2958505033228dc3758a30833300ec0e7847300e204fc3e686c315f5057e033805b02bd026e030806700b601d40e7803b054a17ec2f885fd013604cc0afc523148d04ce008819c813701d40e7803b054a28f452b807b0b86235c50f87cd14f9) (ReplayFast.packedGroup 6 0x250e2c482308fbf1f7c6f048ef91de3a3a323c4fb0c8d23be3758e92917b1bac3768ea6875b0eb405e48a38dd6395a040c2eb010242f2203c9430ca900de20388bd114600dc47745c78b8e0442522c58104611b8e31584f9806211f419887fa85e7115417984f90f821b8a520c22911c528fe36f8fe2947b15b41fb4a3985c20b9431a45d78b6247dc2eb494b92960bfa438c0170c260c3c8568f7d05fa21c4101492d805e180419983a105fa153c38b86b9060e1cb21e6c22f03d5072e0e582fc816f166405b4091925a02420fcc34503f102b600980ac839f131c0e741b7879a06da33ec66f0cf9175e01885d693970da44e5472b92fa1caa1f8c61907e11d9e0148766946f040c6f748518c322142405c34b101527461f289d086ff00441bf49478052251a4a4c02f129101ce30b80728b3b18442ce407b8c2a01ea0b0c01b02c1026e1f2809a927700a449d49a5802a269251ac00d14ed232e1ae88ca91f3003447c476580461d92438c34510e11f0626887c0905715b44154a338c46463a494c5dd1251205e0128816925f175438b48518312126414b80c910a23d4214fc29f05d241e2025c4f7009624ba518d1e7076d276e0fa8293048a04da47bc429045a23dc80941cb8042009c28181cb13b528be1f08fe88eab22343aa4a2d80ce01ac6db4a2b80d235f24e6c2f30dc5125624a808e873313e41cc49bf8ace13dc11848e98dd23172473c5111dad1ade17989be81671bac63140538166014a07fc0ff0b6e0f4c84945338d6e14cc71885311c8514ce29985351c5d231e15285069137273444d803911d1230e4768b3c90eb1754473486f8b9e1ce2436c3ab05a5202e1748f648dcb0bb4372411b8b66172c1184119901621d443680a910dd01c603888c7023604644614a298e6e0672513c47d066218b43fd4a2587ea100620083c294470dbc81e889d04d928861f1819d0c561cd43064195865e00b40dd8971032a0c041b481f5128e0ae417780bc832b06541af81768b8f171c28149338012261a0a0c615091224cc0a08a1c943f00ac1ad4a1d9f7243ec274848c8123062424c81b3052e0324221844715ba012c0488393020e26e2162c34d0589274600980c91f624762414c1f50526090c0fd42b7856e09aa3e0c02b21351ec600f80d10f911da63f587ab0fc63ba4397c20d0d5f43ac0f54681884a4192261c73b1f3243c21dbc0310c5e08820ccc24b089206621bfc19301150c662cb846b098612e42828507108e15942de8230862f12cc87182b10f6220a4357413d8ed21e843f08043027a1f0216dc22d085214c432787b70fda0c6418b87690f42203c0208fa103d618ec16d8fdd06fe274205fc0bf0d02030205bc3e701060dd4889800702fe02dc1db917e8e131c243978300942f0ecc0fa464b845208ac5b246498c96192473c408587260212506c02d065e1182504d0171f4e0f22503c28f07fd280e260802b085e106a4fbc481046127d62129178936326c485649f38456238a230c7fb05f9076625c81d8821b281c086850108c1089657882252426167a4f6c30d06d927960c9913a93bb0f6482786070c061e5c178865a93a712ac81a49c78a82271628b82309367006430c89b1861e252e4a582fc928b02344a2808e935f0cc47ca49ad89d213dc05f49ab96c626663758b6893232dac3748b6893131094468c8d10791260e25e846c92a30bf438b856f11e92396468840a905b159c28148158c0611b234dc02703711336266869a8fe3089c47147838ed21e0a3f2d1a505410a36356897d061e1afc17f82fd06f20ea44a5838f1f06180430b81f9056607ec110828d1ef51e463168f3e8d7f0c3c7f546b187520ecc0bb421585260852356c30f08f918e6259895480ef0cc403b442d884a4232056c2850ce223941358605015a001a1ccc4f30d3d0bee33082fa815b447c0b48635015a0b942e080e90bea069217dc61721a2123c14b91d90996115434f422383ea0a4c109c24503fd07e619b823303e906de1e7832904ad06864be83b9034206dc15d836103e906de0d083b9054e25f417d8737036e1804303862d0c4618bc109821b03fa07fc7fc8ae11f2a167c0098371057211c41cc8950836f068439b83b913061cd415c81b703f22cbc7fc847083f300c421641b785f60ee40d0898305c604dc17387350e5e27bc1ed82b905ca0dc41b083730e6e07e40db8001006208640fd8f25060618d41118cbf18ce2e7c63f8cab0d7e32ea111c0310c7201846d841b783f206841b883b913060bec39a872f05c60dcc59782230eaa3fe457089070baa07ec0db801312a118e609b82a70062008c31c85090a0a018c4c846398c721f940318b5f1cbe05bc72546399052018c40a86ac83f306841b883b913060b9c17d87350e5e27bc171813707b60ae41b982e506c21cdc153839907ce2b8428385050c1a2cbc23e852d0a1207e40118aef061e18d431c879109661ac43f8840c8f231e440328e908f2301843c84639880a0b5c31c8cd7196a33443ca8ba88c7318e46598cad196226ac59046398c7232944c44639880a23b46438c81141232121ccc3990c721e4464486eb19051e463c884b30d6220b43fa8eff00c6364a3c8c5e91b7518e603086388d6b1bac76746398bd212c666286eb19810e6609b839900c2191a1cccda1057b1bac6d241a18772)) (q (ReplayFast.packedGroup 6 0x30ec30a8c288087045c1518a270052008c23e8303150607743cc81e1008630c458c861118aa0f343d18eef0ed61a4c46b404386060cc4307861508a630bc58781b1045e0f3421487a31dde1dac20580430a5a264a151c1170546008c513456f8de618f2151c7b3022e0cc423e8a27060600a415183f50f8a183c2b78061174a1714581456f97ca171458342a3822e11f4151871912ee0cc4300856f144e00a40ee8a7b0f8a183c47a81b11fb61c5a4bbc10723791f165458ba68f67142438cc11708b3079428241178f8a045c6078c070c2a304c60284250dd6302c3748c1508b214b47d58509216a1c645ec44598c2a3014281874d2326142460889d31811045e3e28459022e439411587ad0f4207ac18182ff06e20dcc5308c188df71cdc28341178f8a116487287b50fea1fa437d89890df61f1422c90e50f5a1e843da87890fea08ac0f08a8321e2235c30a8bb70f66045c2e7c6e91869045e11590e50f5a1e848788615176e14b428185150a0e1ed43b6863303c2180450d872d0e2e0ccc5e585cf161e094c2298a410852010c181811705fe453c4bb45cf845643c430a8bb7001614b430085030a2a18cc50d872d0e2e141c2e78605000e007c0e28b9d0e6e0bfc083817700c22f723d9c6052026103458787b320561e623d9ca95173a12b4615889f0f662f7246bc6330c0a186c5de80191e26146c281852d2026103420586e91632108c62f88bb0a72046c2408c47095a235a37dc7c508b21bec5418a9b8dd61f566168615189d1bee87287ad101e1e843da87e9045610944a681eb07da18f437d84fd18a11f163ea860f18722a6c3e28c4495371cfc37583770ee11f5606587710faa141c54d8595188d2a6e0658771214201a45f347d58e7e02843898a9a88b30c5422c87d515352a7e39787f6953b0c4c0fa8519140208c23eac60f062a3e541fa8be500ce307a2bfc7d50ee1116618a8459181e301c30a8c13180a109417e86330c023e545ec86eb18161ba460a87190a1207442bf8faa8e3344d40348c088e071ba460a4459862a2a741fa831505fa08ac18181eb0f463ba43548c3f1832116461e874d0dd23102354cee904160a9c4098eef0c06180421283c9081218f431d852d09521c6438186cf0d521c5c3668c60953b0c5454d86151f2a0fd45ee8067182d2a6e7ca83f517ce019c6104a99963218545874811913e2fac3018811152f01845d54a9580161f4a549c60f182a2f1c0d78c06952310ac3fa87e902de442c2848bf91312140c2a38bf4951f1814496c00d13d101060658c4f00820ddc623404187d218cc30d804116320034302806511af3bcc5d34859a06612b46238061113e2f9a387c33311ad032e3758c5c81431ba462f404198ba08b421580410f6a1eb43fa87e9101e05bc885863d0a12313c38d85031312317c2a38c3a808310ac11683e90c66186c62e880120520c547928bbd0a2248448bc869918be1f8c5e8892d1dde1dac4098c3b0e1e010431d86a90142032a0d7ccf5035e2162545c06318411da6115872f0ed22a263fb8988950f08ac18d88e29507317430a8c328a0314042d685bd02f91ace30186b294ff0c0439c866923e929f61e583d506c229ac3348ae090631d2c1ca836c810b0dcc42088310b3602140be47db8ac61f6a4a3c23b128d293619a83671fd91f4603180610fa2307a41ec6031079217e18689409097141418082ff02fa2944526483d8bee0dcc2cc8739073605f23edc6ed18b51f56375873e8fa7181477947d194f62f923e5c54703e11f1639f86e90dd6316c3b887c518aa185461786010f96450c2a585092066109c58b802103be0ccc38b47cb80d22f9485080b700d6307a3e2c4ab0e9a315a3e1c6050c0618043c58c5521922fea3c5c6130c1e2ff23b8cc4d0c1e313a39fc77110961cfc3e88069150d1dc639f806b0fa10f063d487b507811cfe3c5884b0faa1fac3fb87710c0a180c30087d30f8a018402d883d0f9624740c6873f0f862a2a3e9c78b14f91f0e21383eb10be1c3a3c5c7d50fd61dc430286030c02017403380630f961f1441e889f123a06343e1873f1516109c1f583ed08e61434236878b0fa51f66004898c8fab1f5430187ab0ebe1f6c3ec8a7f1516416411483c10416097c4254a7f951220f4302818d0f96017402d8a8710951f6e544883d0c0a1d6442587db1516063402e87ca8fb7180c3008a89107a247439f802915061f6c3ac884b12b21dc453f87cb00221f4c38f80670f86227c3e2472f8ebe1eac3974a8da1d60832545cb890c1e2e32544c06310960184543ca7b0f891f2e3e58c5c950b00b4541c32f14e529fe3af87ab0faa180c02e8059109620f43ac83c10fb129f64258a7b8c06178451142258052089253bc01509260ff2539c60108c129c61a682d294df13cc07248c1860640b44604a5b879e296a455c6610c1e44a2405c23f219d1e2e45587728b47202c17e44f986ce286c0fa40a38146168c053878a8147028c3fb80a50819028e3af80a3041d13ae30084f882cf00c4578816709d529b61b682fd064207d2535c3010e720bfc1ca834303e91046208856d14d31324118424d849a07d2532c22d1475298e3768ebc94c3019c02e8bde94bf122c8f04a5d8dd63a1252dc2ef0f91296663d80691929295e3768e589497183c2574a498dda369a523c6ed1d49) (q (ReplayFast.packedGroup 6 0x7d40e49191113e2fc40358bf6822b0c5430286010c064324021805317ea1f3c3e1820d021b1ed43fa87e91311032e254801f08da2e5c2568bf6812f012402187cf0f862c24116816f15221f8c3da83a70d51014e02187c300921f3c3c586010f96151c012850316121424116876f15222ec43da8a1b0a2a083439683848093010c30286030c0231748648bfe8087010c065804900a613ac609822b021a0c541808f95012d0436471830305fe210404bc37117d6019c612405380a62a6c02981170c2a010c06586330092039c2758c050c023c843e589650a8e00942818a99012e0f2c520409786060c1417e82ff176e0c941bc81732181014e02180cb0c66045c02480e709d610143758053021a2f3c3e58547004a140c58285090afd014e02180cb022e01243758615064e08ac04b8353004a1f2c02990f112da2eea029c0250f96205c19382e50456044c31981e10c021e8c3d48ee90efe439418a830105fa0e2c18188f50e2e25b45dd839f062614448bc80f907b23e041a58423022a09ec20e805500a625e204bc2e5012e1bc40b743538c2a1bac193822b0c66180458a85470a060d4c3d18ee921ca0f2e18a895086a707ac18186fb05fd0c9e08984eb18163c843e589650a8e0094015850316162e6428485c507960c0c50d806105fe0de40b98bd885cb1f8c3f58ee90f5608ac11dc6af21c9043637f8bc706662a4a024c049021a07c63768c62821b1bac024c0491109025e21588c1117101260658043022e07c402480970a0a0434113822f0a6e0a94454823b04f718040128439083a13b402a80511f020c9a11dc6e9163507763748c48821b012428285830086045c0f88049012e22a408681dd0dd22f4c18d8c1283bb043402181f10a8214dc11880cb022e012404b850511521ba45418bd318263bdc54389210f6a1eb418182710fd21e8440782fd05fe0ea4398833711e23e041a281dd07d611cc36741dd9506108c21580551635043602181f10a6e045c0248097021a0ef43748bab00c2142a086c043006207c42a085370462045c02480971152457c27b86e9107a103a04bc5050a8214dc2c182310c0618043798c4b123a12e4241890506a501260658633022e010c0f885370e4a22a430a81e10c06142413d810d009230d463182e5225e14642dd893f17820c1404b8c1503ba08ac4f9884d062a0bf4450838b18960c4c22e834b13ae1bbc4ea409798c60c1430a8c3503c218040b383290476108c3bb8691044e09c432f8a31012e1d9c1a9cc2700c62eb211dc0250c02107411d8ba1076d08ee01281e10c0208ec11f91450cbe47b43b384c5175a019462540498dd20122172c96d0b5901260658043021a00940f888a90a8214dc08b86330c022a0c5e9855f1826059c19082e522be10e411885190b7a09ec30a86050c02001c024840f0a020d4c5718846881f2fac05f8a9685cb204430a82e5225e139c24f42e5881e0b92193c00b1fe10b960128601083a059c4088c49115209ec2a082e50c061ce48fa84bf08f50b960128601083a059c19083291152150429b861505ee19e423d82310b0214648a28327212607d440582e500a919e60128601083a059c19484e309da002c028823b14d9160632f916310160d7c0348bea8abf00942848541115218543198601040a08ac18d8ef7150e25ec3da830304e21fa417e82ff07de0fb41d4847308460cdc20e83d91f020d14825805509c605b423d87c10abd043628480431152045c30a80cb021a08ac2c086e915062f4c58d89811ded043628481f1008622a408b86150196180c3008679186a2f5460a8b1d0d42059c2e28bc106060bfc3798c4b113e430408646f380d220f45f6467980861ba46098811189201a4285c83d17d507c602188a9022e185406581f10a0600c401285090a16304c6028c15161608bc907450b8086009408b86150196142c2c0cc3518c62c742bfc42b11821712285c0cb0456010c01286e915062f4c58d86a11dee10ac5df813d0f590f2e5d98c050d422c2a0eec2ff060226a41a183cb062506be2c585810f3e140a08bcc5d00861ba43758c5f03ba313a073c333035d032e07380cb0ee2010c08b8c5f03bb1f2c0158ba7144a2a2a08bc8e901cf1cfc07386eb0ee1039e307873f0086045c5d2802b0f96039a08bc60f0fa1039e37488dc8087010c2bf8043022e039c0ee850b0faa2a143cc85310cf20cc462f8615186919e653982fd00460c0c54c85cf879a159e81f90128a1707740738043022e10942858c5118c62a141988bd314e619e43eb80230f361fb458d822f0279142e0738043022e1bac629833114e60bf40118303162a171437888b883bb039c02181171876310461b8615066230fc6148a7305fa142c01183030b8a2c42073c0430dd21bb46284043822e180c300804303ba173c39f8c5d187e318c2128a8517a614d41518a091f561ea441084730a12140c28285cb0ab217e42b585670d9e089c1178b1b219e01548e780e708da1d64624806b18491b3e0f581e90c760c0c13886cf05fe1cc432f45cf83ba010c08b86e91882317c3078c5b084a0a8c3d488210e7a317c3078c5b0c061804113822f163a008c8678a7307620c842e78bad15c63d7c0fa8a6d0e92241a2e7c0651896227c0308bec85471fd43f488e483bb010c54180a10c2a173a021c2a30086) (ReplayFast.packedGroup 6 0x1d340d686ed19b506b628681ad027e01845a341ad91b606b43768dd4814b0444020850d06b6009407b84c50f1e0ddc0178627122e161c2c8866b08da068c118837d143e071c0ed803121a209bc53780a5013e04fc0308059160d027e46d8909013e21da052c50d014a321458f876f18f5029602d891280831314066866b08da287c1f280a521a2122432380590dda01047968c34814b03343a68a47098a19ac1ad846d122e161c2c8802f06ee068c118874d022203dc313837d0af61e3c50f81c703b6009414187f307e6106429686ed01490446262878f0112033450f811118d63194868805b1721044604484c50f1e03340308ce921a20ada07bc4c50f1e0d6c01780cd143e03dc63a8c6f21a2016c5c940f7898a1e3c1ad802f019a018469a90d100b22f0a066c627098a0d6c48b8591005e0ddc335846d0f1e287c0128031019a1d34088852d08320f7418f80f70dda0f2c1fb8061195e325c592840f87be33221fbcd83168637046d083df8636213a07bc3df08aa03dc1fb80611936103c66a876f19710fde6c483f71b9e1dbc6d3445598f2018469b4111898a19ac1ad846d122e161c2c8802f06ee068c118874d019a189c1be857b0f1e287c0e381db004a04441ef8939014b1e3c05280f79696018459440a5827e0294645840f01ee236a207c50f19b903de27f88050ef203da052c13f00c20fdc46d80a512110fde2878dda87bf37240308cce879734cc0308c7285cb00c484180611b0504463768377098a1e3c50f86e91b8e018466640cd898a245c2c8866b08da022431380cd0222106418f874d05c90446262835b122e161c2c8802f06ee19ac23681a30462022429d811085e71ffc68642e59a261ba468841118222220215bc05900c22eba088c6ed0221033633a84c506b6245c2c38591005e0ddc335846d034608c4044878f0c4e287c1f280cd056e106429d82e505e61bb41d3c06118d10bce37e8ce485cb044469342b783c20fa431383dd0c361832066c3e9098a0d6c48b85870cd611b433a802f06ee16440d184a7004a00c4044878f0506189c50f82e507ba1d34066883908aa1b32066c753074e1b3415b80ad019a24ac31a42e5850613143c7808906b619ac236802f06ee245c2c881a30cea0fa42c384a70c4e1064172802505e60e9c118853b056e184c33e43a7a12e1e741ea863485cb13141ad89170b0e164401783770cd611b40d182310a7600c4044878f0506189c50f86cd0ea61cdc15b91d5125628e416642b799e61bb467841a38c4e17e4277874d0aaa10620acc6ed178104463758d2c81671bb4059410f8bfe043c74c850f1d45043e286870a8217016c6c84089898a19ac236810f061213143c78627021e04441ef81590506068c4c681db021602242f1866b056e13143c78a1f06ee0b921c2c6e919990d4e37586ed1d0d0b96172834900c220746c8434999420c9e3758ca685cb018c033828d056b1bac644428d80c6019c641427b845a18ea0d1c627098a043c08883df02b21e3c14181db122e161c0d14159869a0562109c21303e9067e11481ea822300941ad410f85061314313827b07a6076c087811106fa067c14682b51e5e009420e84ef0ea208c215ac8cf1f1a153440d428d898a19ac23641db8c4e131485c866b03b509ee14184c50c4e19ac13d90b903b70ddc0ed84a4850700041ad427b898a1e3c335810f02220df41c181a7121616fc234426f8c1e0f9404c4235846608d40fa411fa32e04fc2119085023d08660c783490ae6107a0efcf6919d60ffa0e8c2e31dc905ce37486ed1d3905c615a82c305a6167c136411780d201945ca41158dda312a065c123017902860fc81fa80ef309c3748c2480a71ba45ff404980c22e6a021c0170519010602187cf0f86014c0248041181e01dc27580a080ef014c02187cf0f8601046078a8517a22ff44be804907d21e2c3008c3b084a1bac627872b151e2c642298077177a054c2888699027e216447d8903174e138c31b893b0dce240203bc0430f161f3c1f4805317fa1f0c0208c0f18762a1402484250dd6313c54784530e5625f43568017051a0c3c8568c5f00520bf41bc871b174e08640b88f8314ce22fa029c04300921814300860321923d8430286010c064324021805300ee2fba04bc0310bad01de02180cb00861f3c3e1878b09d6289c23e8bf500462c2422c850903a205bc03b87e30a5a3bbc1e4405380861814300860321921e2c0298bc5012e30040ba91430a961c3c01381de80a7010c30286010c06432402980cb9802025e374804880a7010c30286010c0643240298097172e04540658bf6822b140c2a186031232120c4c140cb808620f40348bd6812f181430086032192018406540538c0a180430190c90086014c5fa87cf0f861e2c284809705fa074438b852d1949032e5eb8a7b00c62fc204bc6050c02180c864804300a62fd428480970f9e1f0c2128315022a007c5cb8117176214540659023054e0aac5f88283232213e413740cb8c0a180430190c9003e2e5c06584ad17ee228424183f6822f010c3e787c3084a01244fa90330fc63ba4053820e822b045411380430c0a180430190c9065a0c9418a805317ea142404b87cf0f86109408983e9000e002c8198ca507da1394271893f095214b43f185071dd228f410780a700aa0a9c5cb80d7018a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36d417e81451b3e0f9c6bb822b1b7a18ec6df80a70c4a18046dd85fb19c643c43d18eef1dd2404c8718b41100e3202053cdb50c7636fc2a585430a72030c18a8d8105fa14b46db80a51b5205146cf8d77045636f418083e702aa183439b8f130a0a338c0ab850908260fe487881750f462d047778ee901b2103487b80a71901051618183c90fda1e843f088cd1aee0c3c6de89f519c5030e6c081451b3e36f42178db50c2217240528da90a5a11646bb801b129600ec18583070cbe152c2a18d3108261674220818509e213cc5028655048a063c05181f5060232047b383ab0185116630885fb19c636f41828a4111c62d041138f591f66112432c8cd909e2063c20982fd0a8611622e4c3150cbe04160aa8104828b36042e481448ca336fc2a58d308b9336f421786510c2636f429680a51b5217240c7887119c619f43f1873b22f22d042118cec8cfb3bbc774840b11fe0832328cdbd062a10bc2e4cdbd1b6a0bf41878ce30a220c1c90380a51b5214b42e4854b0a72055c7d58423084e117c5a081f5001a092c64980548b93184c29684591f56108c213865b04962d02217c61f0c7905162968d810c7636fc6da854b0a72150c2178d77028a1d346dd41459b6a02946d4899f16820f9c0a28c81031a2f8402e8a251b1d10be6da8d77014a36a46c0831505fa481c181842f1682455428282c508be0fd454e8d8f07b201745f0874d1b1e018c16787b1190113de0318051003e3202217cfad207e067a20cc44b0461055639a8300814b36d434c86911b6a02946cf81550036186433e85030a0e172420c842f09ed05563288db5014a367c6c0867d115e35dc1298db5014a367c328867d1b7a36dc4578b41045a140c28386790a12146c28985cd1a62338c0aa8001027e0c140ba88e0814b36d405286998d42025a336d09503e902963288db51b021a8434880a4899b260481440a59b6e140c28386790a1217342d88d31004a00ac5a08c81085608b434c816f0d0e0aac67187e30562363c28a8ee9102636ec33684cd01491a8633e8db48d2318ac32f468782de4084400467d8cfa36f220ec57b083919f62a3863c8cf3152401788eb1dd5197e31d8dbe8ca336d4310863b1b7e151c79085030b9a00ac323cc81144a018c6c7417599c608a418181751a6226d43be87a721e236f20bacdbd1b6a0f9c003802702ea18f63748dbe8c771ba46de43fb88560fea223c2b10c71103e223840e8c6f35dc2f1c06b0bc517fe399860c8bc728946ba45d78956171615684f88b0f1fdc3af87ed101e08b481487010c79047e10687b50eda1e2408f4389841a10941c4423d83ea08f419b4581885210ac614457f8d0e37ba2bdc537077915a673882ad1da113e62148f0710010a1e5168e6a805b0cc4316802d0ff63faa136c28704d910e621c823082db15ac0aa40e381c640240b684f88abf0a5c45544f7947a141a25cc665113111ae21784b903b211ac2b444c5802a251220ac01501250a3e28b855f0a360a3c262894509ee13b440a83fe851f144c28b8507082a21e414785698c060ffa2afc597113e141c5038878897b12f453444578ada115a235c00108da181c20e43198b2e44142358eed063115568f884c70976181c7c784428a9b15b441645258bd617b429245459fae180445744bb897647c229dc6e91989146630c901a8a1716e43cf4501803601ca27fc2310ad22bd2075c2ef09e601fc02380ea89f3009420d43fb8da20fea262c513011112ee303895688d3009400788d2882f13bc22744138aca27121f9c5370a820fcc23484130c06105a234c5370972271c0448504882f150429b83f30826181c20b842f0976417220bc5410a6e0fcc044846a88270764044846884ef005400384170826440430189a4819b033462782731c05033613b80cd17f112fe009898c8633131c18c4443805602fc4df841c81b3003c00f844301b2013a25dc00107fd12966b08b7f027e347224fc30511c5125e1ea82e9221d121e28b849688bb249c3c19196870317d42fc838087f7200413dc82304f50e06292842f1ed20fec000838088b30d3c827438189ce417215bc87520e1073e33781d9005625fc263891d23e20e040e785cb0b36440430082b720be0fda22ac62108661844203440f888608c21d3c041074d0fde05f80eb21660f3c84f43f3890e27da1eec47b0e710f2e310855a82af12ec7c48156874f151c43a437d891218548688a1d12190d6e2488443001e3ffa172d1f10b6625fa15bc02f098e2524240841b0a7a08c2141c231054a1514283426f872a241a0edc6610d3e0ed414a40978c5e140c04b8506838f165c10341ad9942068e0308d90822319444c240f78dd239ea066c27904ea3072052c8011e8a09ea04fd021236d02262c58a44808313143358a1f0f1e0ddc23680cd0082022405290d1091230b402c8cae81130104262835b06ee00bc3c78a1f0796010406684c506b60ddc0128a1f01122c945c1805921a22c52044c35b004a022402080cd0c4e131448b85870b2200bc1bb866b08da068c118837d0f1e287c0e381db014a43441378a6f01ee1d3404f40f7874e339204fc13f05ca027c2078cce813f027c288805918a102966e18061199501060668627098a0d6c48b85870b2200bc1bb866b08da068c118837d0f1e287c0e381db004a03dc0888041014a) (ReplayFast.packedGroup 6 0x362c6cb8d2f0bf612ac670870705890a8e052800f08f21894316851b080a0eac2a782a309ee35f22a7c0a508ca10ba28dc00f014a11e4315851a8a971a1c37886f511710eae1d580a488cb28942324539831a2f8a295cc8b0dd23222275c05f00d62f6a232c0a5001e187c23244dd8e5241ec1a782fc893f126426e447f8ace3e8223cc0a508cb01ac0f2c1e51b3511264ee8abe867f00a415c9062822300c43e0833f02223d7a0f7c4eb02d5003e0f7800f07ea02942248a2687eb0cc41fa4449805217a221bc22f0f5220842b783cc87f3160c83b4143884a050a19dc24112e90c5e11884370511003e00780a500d605165128d7c801f152c00741058dd62faa007c63707f2003a078c4290801003e0f78105028a0cec224800f21aa0f84052847f01e208ac368847900d628945ed8d8d031a0c5c63e40f1814a36b423284ab07ea3bcc18a80f1190911fe0358a251b290cee0a281ef21aa041419d8449944a02943a6806b1b2d0cee05286a706761124115806b144a36344ae840088932d1423283f50786075e18a81d68677289419d440189561d121fcc1ef028a041431b80a507f210043a68dc4880343546e18dc1045611e45f18015130e14ac64180631b210fe61fc80a48397124c1ff4105820a0514052861107c23d2c29c410583de051430883e1014a3d2c79690d508fe100430885fb014a06142a78105062a01ac6cc849f0c22089c1148b3b08923d647d98659127e13c40e5454f80d6338223fc61107c23d2c1d543a18666153c1d0847f144112d611584b48b930c0c06745b18022261a0a2c54b0289167651285388a972894052853980d62072295cdc107ea0dc418a831d05fd146e0358d8c830b152c0c244f7845636346cb84b5884a12ac54f840888cb10bc0524459895640c2217c06b1b25107e1568686828b02940a2841d80d628946c8440180d636420a2c0a50bc6100451280a5028a362c151c06b014905161f3806b1b1a36641628229084e1cbc15187eb0f52051437a81ea882729fc2834401814a07bc1fcca250a8e3c8428185cd005617a21d5c06b1ae9087e10f8d8882670f84099433b9b9637446ca8b470bae36ba18ec30313e5093663f8b3f031a2f7a0f7c1ef014a093403584011b35093605281ef08020932162cb3b00be17a40c68bda851300ac20e841e849b01ac0f2421f8dd2361a0f7c0a503de0fd40358d9a83df029403583f503cb1ba46cc41d786062902052c7f90149063e120843f0d8d039e4d990ac81b314c40aa40a781ce2882052c0d9014e36d40f2800d0cbe27c40c7832d014a18644a5830b03ea090c51a81371b1e0a4c40c40a583de338c32f8db5014e063c19680d913e2075c6db81e51b7a140c28385b1014a36a46cf852b13ea15343f190950e9a3bbc0fa8dbb1dfe3fbc64041ef81b236d405385070e6e42b20f2cdb5014e140c2848507014a36a45a0865f030a063c0f28d31062a36040eb8db7099a40a46cf87b50a361db44068ce283af197c6da80a701b2141c1f386130c3e17fa070c0171361036632f8d77014e02946d48db50a06141c28481e51b0236f40c7831501b236dc11590e50f5a1e848788ce30a360e246cf40d99b6a029c32f818f062a35dc6de818501b2140c28381e51b0203846cf851b0a263ecc2248ce3127e0c14471822700aa13cc46340e18cbe187c6da80a7031e0c546bb8dbd030a0364281850703ca36042d883e901c2338c49f84e5096a138c18284ff089a238c2ad874d044e19740e5c9cd00a9038632f8db5014e063c192832d01b2140c28a81cb0606231c22589ed049a36d405385030a2a002c46389ed078607d46c780e109ed072e6da80a70a06145406c81cb0896231a0e5cdb5014e197c0c783151aee140c28381e51b02238c113851501b2002c192832d030a231c4f681f51402038416280510786007c6c780631901063e8aa8506830b28a428340d99b6a197c053850703ca35dc5a080d91a6236d405385030a1202946d48d81045236f40ab8d9f0a36338c0bac30502b70c744da41578452051414487e306063ba481740d98a06033c19981cb01b1051621383ec81b3056c09c40a78cbe029c19880a70a5a02946d48db505fa0c0418180d912fa0c3c6de8ce3023636dc0a28d9f0c32006c01d850900462d0480987ed0ef226d43748650804708dc01181ef10da08720a2c0a51b5214b4212903913e9046e10f886d03ad03666bb82fd0606029c29680a51b5236f406c8db70b9e2d040118a270c79036618082fd014e188c1128646818714247d540a7814e030c6db80a51b5236042968db50c7636fc2a585390a8634c408d8d77028a05d46cf86190bf600ec6718157082605545a080d9014632020bac0a51b5205146de863b1b7e27c421283c90f6e1fb411387e122f2338c18790ad1e4a252c0fd83a90c2e0a4c6dc879517c1046e6da852d1b02030c6db80a70c7636fc29c80a51b5208ac4a690e50f6e367c3d6842308521e845a08dbd21e2338c28d8f13067622ec6dc811b08ca29dc5f04145801a006c5a08d9f08564092053c0c31b6e02946d48d810a5a36d418a82fd240e0c040a28d9f014e186400d830f060e00ec67185170a2618ec6df854b0a8634c40ab841302aa2d0420780d914ea32040fa806306ce363a0aac13f11ed029e0528da90a5a36040618db7062a)) (q (ReplayFast.packedGroup 6 0x19bc03f8d9d03b2292203fc105056a0d941a0866f00fe209215ac3410569082e46282290a361ed412f820a856b132403182b4820b0b9408280858b361e3c1f2808506e6268400341d79082075c7ca41058682041402e854487131eac3ba438784560e2487583868257166c3c7812b0bb10b961cb82e50b361e3c2ecc5d90aa33e541b9900302fd0b961a082e50a8b0d04264439786820e5c09582e4872f0d041cb812b8b360f940428f9506e6001c095817e872f0e5c0c3805917b5132637581871b310e5e0c38c7c85cb018c13bc05d17290766315891c81d3122c00a866f07ca09dc0ec82e50a8a0f54074839685cb0e0c23482e4841318ac4ce419f833e14f40aa866f07ca08241a08df30992297c88080791c0a06342548187209a2d3c6f385c51c0113260aa85510683055403383408413055410484c88aa3016c5fc4467884e2312104c19f0a7a05542a8820900ce0f940c681870cde37a45a68425045a23143da882120520c54180862d1bda1cdc233462d8d0237ac39b85aa8413061c0aa8067041115460c3815500ce18cc2a8419f8a7a05540cf8df90cde2474315859d9c121ba4703419f82aa019c0c3866f1bc6067c48e456f8c4224722a8c66f07ca1bb46f88fcb0dd628da29ec15500c2190a264c18700ce379a1a0c1870d89082602d8bf0833f18ac0aec6ed1be105561bb81870a7a15440aa820906ca17b42f9866f02ba067c2b780150916440426281b90e8214744db84a9143a0ff40cd84230aea102445280670fda0c0c5b187c70f420f320cfc19f068111c6226815105b10d062ce834086cb19bc264846d08e216441b244c9899212f41b286728aa3061c2a840ff802219bc2459101028211bc33987410b22103c11884ed01fd189e13a857c8aa305542a8456f80ce393a2a8c3770add05560c38154898b122c880846f037202bc26241558a7a0824337815500221544313862d091644043398983095213240dc84bd091a1a3c07780af1f0e0ff43f6808f0dd615d43d082711fce416418181e7171118b610481550aa2019c1f289691146067c4cc46278a7a055400883e50aa23bd4104866f0c4e122c8808673130612a426481b9097a123407780af1f0e0ff404784230aea09c42048fe70fda0c0c3d081e720b22ce2313c2090a7a05542a8806700220f9477a8d47031a067c59945c986d60c0229fc0611939055629e866f02ba0554245910108de13142a880af0371055629e82090aa214fc31385c90c5a019c29883e51ca205540c68b5c8c5b14f410483e500ce05746a38e511dea0634115869508ca10a429791531cb21e8c3b080ce8b930f9428686ed031a019c2e4871f0cf62d922e4c3e5031a18f40cf8b650b922cca313c6470aa214f431682088a7f154429e82090a7e192c31383e50e3e063403389988c9718b4323c06719f518b61f2818d00ce18b229fc5510a7a191c37680671cb2351c30f853e8c8f14f410483e50dda0634033863d0c3e067c29f8b328c7b067c5b5462d833e2caa2e4c5c9070d189e03388a28aa31bac0308067194d14fe33780cf033a0ccc1b08313069e24bc38b87370a7e0d94237453d830e016c313837700ce307228dc42720b223143d4419f8cde08a421388c50f521ed4546819e863b0c5418e435980ba2e8a1a0c06716c50c7e3768b3080ff2474310807e85cb17e42f98015091610c41fe912d0a3a0692104c18700ce082203fc91d0c56159c26391f100fe08ac11482e48413082428d831f0a4e0184193431f8c5a146c1c182090cde0574300862b0c420d6418f91f1098e159c3258a5700ff11cc01585ed130e01fc1a080bf054e14f420d84230d720fac18a875d0fc50c7e31580610aa10b963768b8a839f19bc4bf859105ca131c8f8802b039e0c7c20d463b8dda2daa316c2090c4f016c03385e38dd63092024c05b00ce01222e6c6eb19a516761f2818c853f1bb468b40ff891622ec7f0808f01fe0a7c02a454f802a122c880846f0c2209941ff454ba3fe015228dc209030e019c4c544118dd6298a129c6ed1ccd01e600a860120323c1488080790821082628d837704a608242a7453980ba39ca104c601030e152c33783590706189c104866f23e214e2104c473091e082473b8e9b1db609d42b38743170908262478473045617b40ae856f0056131c4c3807f068202fc153853d0836108c35c831504121ed43d687e9101e0fac8328e988adf01840338ca08a97188431584579db20aae3748ed684a70ddc129805b186d094e1bb851b0c02081433783e51d6a1674757856f08da173412987b91cba0aac74590191e0a005403c845685572dcc757822b07d222c4229854b1d66132c3648cbd055627022a5c2ad0a9517360c68061197915be1f28473091e122c758856f1d15167675a861f10a515be0c38e5d04ea018c3a18cbd031a2dca2b3c0250fb1153e033815d030e042e0858c1c856f44d48c985950cde3c842a082b68a370ddc2a780670a35153e293853980ce01840c38ca0874f464c2a085951e421d52010c0210fb10ade15b85bb074e1ce228dc1871cb913de3748eb488f31ba47324465845610a42e790eb0f6d10be2178dd90c52362220ec0a50546167420e442f8c5a18946c243ab968614e464142c5872a0c4a151ca250756119400780a50a3611e43128185054610bc03586090c02) (ReplayFast.packedGroup 6 0x1044115846f04bf10ac343825f0f1911be010846f01451046005802116f2075c143411580420452132c25300d6008413242538146094c15a805f053e268c499863a856b008415a415980161a1405386d682ab05640aa806b06eb002c4c580a712a505660aa829f02b10c7e02f8c1e853f00840f8c1d707f905660aa815900be104437580a30b6207c20acc15500be028c14f815912660c7a105c05d18550556105803502aa028c01081d7083a019c02d848d1cb5055601083c702aa1322105c00b0042082c29e8545083a019c1ba45458ac62cd44b68d5a8a7b34540538cde88df1bb420ccead170224cc625411f96fe1bac5bb400b823e225c08f83a700150c5e3108541062d0c6e47981b5087e0c6a1e5cb130d362cd2055c98f01560dfa0e0c69b0a79002e005811f004211bc20c83cb038111c64e5829920da07d2237c1d708972d8c0358b768833075c08f43cb80d626620e0c0210d9505560eb8b2c810b164c0e081788017028c08f80850796002c02f806b02a90f2e042811f0146017c1e5806b1f2a0c544208303083230721e5c08500be0f2a20cc7f1003e112a005c00b108241a40c9847101a216242c989cb01160234118824f08310f2e051811f00d60f2a226c1eb0eee1ea4211877f0eb60b621e5cf95062a2104181801f08de178a042c11f1f2a0c54420830301460084226800b079602146219069032611c406888e30b12164c0468227046210662778996810b21047ca83150606238c113808520d211c44cb85890b261062226c0210146047c7ca831510820c0c00f83cb089a238c62182270897112c7e2446f9f8a1fc4225c0d100123e54420834306e6007c225444d9f2a0c54420834306060dcc00f88e3044e02147e2800901a2112e4cb86bd089a112c0dd84d710d63ddc7c943cb80420f2c02e846e8a7b0dcc42081bb24160e4c7c9429b9f2a21041a1832b05350f2e02e8e6882eb01745dc411f944a008420e83cb0146047c03480670c2217ec67f853d16c208a402d8c1b09ee005401d88450a1205d229ec3e9006a016c258451b80ba310a08fca25023e00840abc41d004201a40338e4c823f2894010841d00d2047a09ec0670a35047e29e811f0042107405183e700ce016c60d818d16c208a42138845098633fc3b9813d02ae14243f685030a5a3eb229eca250797008420e83cb00d211260338e688637130431082890a8e0b042c185bb04f211243cb427990ea1ce208fc021083a01a4512853d0796008420e80a300ce2d847348e5b01d208a4163802b0c4239b46a5895f0a8e39c418d8921023e09e424683c68a7b2894010841d0146019c72d89330a37016c60d44fb8056415227bcd4b0d36306a276cd630d36312a26dc3e1100d1326033841c8797008420e806707951316599818d179112c67268c1b21f22d82246c5b1183511be010891e87970f2c01083fd80d210721e5c021144a247a1e3ca2519fd0dd672d896d16c1001e1ba83e70b32001c85043aba41205fa0aac5e31839020e0358e72800f020c00340a3814601940108155083a0e9c44b83ab078301ac65043ab8042055420e889700ca01ac193412d81da395a05bc4f71d6d028e0108155083a0e9c0514007816e04b400343a7a14216644208f9506e617dc53f834306261d2441840a3804212c41d3802102aa107444b83ab0042055420e8f95062a0dcc44b80a300c60f02051c53101450f063768d4b033a39c21d3c021074e12c21d5c0631cd10e9e0108155083a225c02c80631cb6306c86f81d716c10e5e7968ec286fb14ec66342838a260a0a1a0c6150bf50b962a38f210cce140c2fc887d21710ade1528808856b39c4140c6e91cdd09963768eac84773a543748e9283bb0774625420b8042079e37686eb1da5073e11587a90f6a08ea0d2c6690da9067e14081f48337037431a4169801206d41d285530ba6037c26c415580c200840348a25028f019c64f412b870a333a082c6ed0dd63372076c6e91cb103a61f180ec810b1bac624404180820e9a010c377004101e602083cb056d008607480790042067c0428d7881d301e4010853d025635e203cc0e9010a0ddc0748155004219bc0828da1039e36ac0c38d9100ba2f8c1b2848b220201e42628a5f0e8212a48268dc5168617146e0410582aa008407480950cde0f940c38d9100ba2f8c0828dab075619bc1054105943e15bc26385671b8a37048688b43055a0fec6e140e986ee055401080e90256320a074c063025603a207fc05d17c503a60c38d9080ff0214095402180420214095802186821c7408283410cde01fc2458015220211bc33984a90b2203a40108365098a03bc50e851d037218441fe89b7015e108c2ba819b011e102445282710fda0c0c3d0905903ce2d12010c341020a01fc07484050cde0054245846f0b22440427d8205004205a487f80330992096c07f81470dda136c3a68063191505a600a826513490086337810500fe122c23785910042153c1a080e909f60df488084a902d21b4c0318c870c4e32120b4c341020a01fc074866f220212a4245846f0b2219cc010854f002a1b4c15a83c7225a20740b483c1034a1fd42468688856b101425484db09da023c138857d0fdd03a607481cf104903a6074882480ff0d0408282b500fe0af41f2818d0cde1324369820b884e082a03fc2b50682))) (q (q (ReplayFast.packedGroup 6 0xe9c151811708c611bc0514463822e00c4513846300c2331a231c11700c214ea18cc89f0632165c04b816b0a0a1504231882b22bd10362b986568787019c0308c9e83af38e40d3c6e91c6d028e64a80a3191904be180812f02f5028684a80e1061e0fe43008617111a0bf41e181a701420ce40fc83791ef6433c19b411780ca10340358a2518e2075c2a486791152428430385e9077e045a206c065022601a40358a2518fa166485085410aa10286187801701420bf2172c5470c560f8c28382e50c3217fa172c62b07c63cfc20682e483af116c0eb426f86420ca41e5826f03e9135e00d9040899303240d9830b04691316174822085670acc46581f483ab0dbc45381d511964822260c05f00ca01ac5cd44b9a01619b225ac1f50576202a172c74d1e4218ac1f182e50e661cdc30690ad0c3512c685091f51f2912be1d390a11e7e10ea240c45b0901125e19c8336891b428421dc59906e620c453f440d87c63f34309862101c2199c172872308761032240c06514b111e6310845b00d20e9c007446f80c20a8a0edc61703b509962f58264847b0d1411e428f85de125a00ac015051d11ae18c8554819b096c0664465911a29aa226c2e314b510b61ea8a38863b17ac18e44118c42269a0b3c62f02cd103630e86b287973d5453643c98b9617c2088c62f02210f1e03484ea874318841d04387891212e208bc05f022d0bee4e882fa86eb1204235433b83c2002a18bc537062d0cce310833a863f3e5c51183b120790c762da847b0a0909962c29131108d063e0c784ae84bf10944aa41cf8dd237d20e0c06108390566260905c822b28ec411906480af2cdc4248b14807f04fc01f400b8382008418e8115074e10740518a250016097c0e7815904ca1db402d84b11c9a1194349852d00ae0f1a005c021063a04541d3841d00161da45168a2505050c7612f81590382008408a83a7083a0f9c0518a2504be099402d8e5b183600ac2d8818d130e06e41e38b6112ca39341ef8e70822b097c0ac811504bd0b6e02f8c1c822b0084512811504ca39a212fc25f074e008420e806700420e9c20e8a2500160a0e0348e6a84bf289408a800b0042020c75f41c1850600841d3841d0382019c12f42d98fd2234212fca2500d2352a0e0c02105060e9c20e806703820a0c12f876900420e9c051841d144a0b6403484f71c990b66010829f874e0dd212fc3a7004210740338185144a002c73f8a2504bd0a0e08a8021144a0a0c6ae806b1a990a0e0e0828300d60a7c51281151cee1d34512811511110a7e035829f096a028c51281150042393c01383fc853f04540058a2501050a0e08a800b00423afc51281591cd10a063748d5083af0e9c1fe41c180420a0420e83a7038201ac0eb428180d20702129ceeb0b061524501828284a31ba472b41f188f2399a0ebc11503ae04540058a251a9a029c44441d7944a39720e8c29f18b5070608a8021038210741d381d100ba289473441d1822a028c01081d7074e3aa4621893316ed070651281c100ce39a473881851a9507060338280822b289408a414d988a06345bc4115829a002c0518021022a056403581c082b30084033815883830a1c26d81d716f104560a683e10016028c010811504ca017c60f818d03e22d9208aca55029a045400580a3012a00847358ad709b62d840eb841d00b6306c16d8015130e396a0a6c14d04ca04540e0814d0a62119400580a30042073c3fa87d70c9e1a3c7268b6d084612a402e8067185610744cb8ef91f2a0dcc44981d0838304540a680a300420564033805b1cb6393460d85b112660f1c3528b60829b0534005806b129d02661f18098829b002c01087fc822b289408a81c104ca002c051806b04a1009e013814c84a3353c34d831e83830454051802103820174033841d03ae136c1e541c1814600846a584f7004e016c20e814d945e070208ac115029a09441298265804201a40ac42538016094c0358d4e84a70084051800b00d210740eb825300d62d92129c027080a21047ca8373112606ec18183150656135c7c988e30b12164c1c98227227a07d43ed8ef501ae0a6c4cb886b135a134a128c05f0299056620e8841063a3e520a6c11500420564129814d04a235520a6c021029a09447268b6d03ae1322128c1cf0fea0f2427e8386829b073c3fa800b014600841998e4d185606340a682651d290536102852f211a103421184a905b2265c0a6920104a10cce0e787e90fea00841e48387085a1e4c296850d0822158c199841d107e019c1e3441180423b4a129c00b0042357c3768ecb0ac60a1a0acc02102b201747268d4b0042094c2b1837580b61072129c1cf0fd21fd421687931da50566005802100ba39aa08aca25022a05641ba80210146002c03584110056029c0dc82528823356c34d856314c10dd61ba815982b20ad60358352853f1ba462c425f8dd239f20acc11502b20ad2129c05d1799056602e80a300421bb42764115822a056408a88bc82ab143c749411582aa0454129806b0a1a002c0518021053e029c6af822b00ba2f34499825f16690a7e0108d5b04cb158c26442538016028c010825300be09941f180a7053e1312132c05f0a1a002c0518d491cbe3064067822b053e0c0c2268b5e84a7352c0538e5a822b0554129826500d6094c051805d082224cc08a44118a1a) (ReplayFast.packedGroup 6 0x359c6b28d4d062e2cda18ece7900ba314218dc623067d0c66206865881d718a426582cb01d6478218bc4290ef50c16222840685cb10942138b7881d700a406080eb04410b7e30b82950d3d0b1e4dc850485630d2c189429f87aa0c4a0b3c16706621672145c6ed00d637fa053c3a1014d00c6018862f14620bc48f6428987ce1dcc1b78f97074629444c7858f0389093e15f831f1f2e0e8c4dd86070652093c15440f1845a03c2140c48709320a2c81d8529082909ee249856084f311d43ab420f944a056e0ad820f074e35d41bb825380d23792128c6230ab5090633185070a0a09e42dd85ac8187141c0618504841f083c0e7815a832b06542364229a14242d4061c52d0185083e1bb815b8afe01ac107822902b508ee0148a268453019c38e420f80fe1c520ebc3691ed9071e2a18230832b065419781bb203a25c44fc41b5828224320d7c4bd122d069e156820e831f187c4ce4169923616720adc0671af104d62b5851506122292094c27b2051044625982b109f103363c089b4816b017c0358bb4814734242d88ca8812f19c416f407983720332020c767022100ae0208079005502261f1813480f30e94270870d0665010621f8241132e0e9421f81b5016a1382015c00b074a10fc0da818f12de13841208a33025205a45d0400b944a028c00585490a06094c2848041058e00ac4b1904500f208ec04b833b1e720ef40448ecb170215a434340898146002c2a49045058e0104281850900f200ac4b182530476022404b833b1e720ef437480a19d923b3c20f8b7e812f002c2a4804100f2028c0158963012e075a044c0a3001615240158963058e010404b85030a12094c03c823b1cde39ac70b8e71099e0cec5b083bd1bc901e6051800b0a92428401583e304a2002c2a490a10082069a029c2ad07f5002e051802b12c6289400580a30056135c1d38053014600ac00581b9035e04f41514053874e028c015800b03720f1a005ca250016028c015807900a60f8c0448fe5014202fe21c8e7081430224051802b00a60f8c7f282c081130284044800b00f2014c14f80bf1d2a2e046ff8d631a3e08a476983050a22056a05fc47900150286051802b0016188418d895e8113002c051802b0c42257c1fc83168017289402980a300560f8c0058fe50112028405f81c706ee0a045c08ecb1ac63b4c5098d1e85030a0402f8bd48503017c62d8b1d1782284c63141c79cb2017461a40bf8016028c01583e31fca014c02081c708350286051802b07c63f94070883d01410226051802b0632002e029800b05120a7c044833b1c1a34f46798b5114263842044c289014600ac2d88281098e02242ae831d08d6129c2798f5b017d0a0605185b100a60a0414fc37700a60a7c172428986ee014c0518035080a0a24738805d08310a2602980a312660b02140c33b0511002e0298df70676014c0058e591c560a04221400b80a637dc1f9800b1c55110e0358e94883738e402f8c1485cb388c0358e38858301ac17242899bfe017c6004053944a028c01583e300a63f941608053014600ac1f18fe500820a2420d40a1814600ac1f18fe50141106e09e80a487db302402e8e1687bf138c28243c980d6017c60b40a1802e02821dec0a300560c660069040858320f444584b08513014c051802b07c609467f283c6838f42544be8f5503ea18bc49d4053944a014a0d3c0690545055e303831e80a7055c051802b00a618844af83170bea150403c825107c60cec16085090eaa13443e081630cd2108c32291c507da0a9c3f18ee920c234e40358d3a82af069c128405380a6071c128804106760e9c0ab846d19de2d346f483df1a71071e1fc8053014616c4128802b038e141c28183c90a2a0ef4118841b09de12ec18c41c7814600ac29b85410af608c4221846b09de13cc05fc289038e02fa221c0a30b62094418cc33b06310c762fa80a3005616c445683f684a30944051802b0c42257c18b85f5063a01e41d382a30b0629fc53e836b088611b40348e16888718840158461064208f40fa82b9076d0a7e1d3829e86331ba46fe805f17fd09461bb81cf04a10a7e051802b0c5e118419080970a823d540e48537053e0f2c0fa82f7072a29fc2c182a5135a0a2214fc02b057211341db425184a21ba46f7425186ee0942140c0a300561574263862f012e0c648f485f508850946140825100a60e9c15186e9053e1176737805f18490a7e051802b07c61dcc03480a30056385c7358b6119fe18bc04b8461085608bc18a852d08b9073e03383a70545014e0298041053d069e19d81ce80a7069c05189330676014a05ac241146624d47db80b48113199404441a789720fcc1bb81a68973028c49983f30907017c24143f3814600ac317846115c60fcc190832903ea160c53e448380d6300a04fc09f2051074e00989108113028c01584c703a60222237c721017911b6035843d80ce0292044c46d12fe4344241858b01120fdc29b843c88c7090c78443f3814600ac1f9433394960cca21cc06b00ba312a1f9c3f312bd0566015815887e7150429b80a308720a2205ac0b500a90b9602f8c2681470104051411780b2018c5ed40a3822e0fcc05182e506f90fce51283f30146045c172846287e7289408b86e900c639ba1bac97d097106be1ba83f3035e141a051c0410145118e0318e708147)) (q (ReplayFast.packedGroup 6 0x2ec04b8a25014502fe0cb81b11f2502ee09c806b0dda02ec04b8a25017e32a209cc0bb012e1bb466389af07ea051c20e40bb80ca02ea089c629141902ee031809701761bb404b8a251ce1025e04b81130272333c0c38ca1135e0a3209cc113070a025e089807f030e025a089c07f0226048603181208267019c63741218dd60dea089c187064e061c03f8061103903be0308d2e81af10a4117840081a704140318352817f327c03489af083902ee4d781c0816f01846cc40b18fd62a22051c06300ca39a204bc0630345016602c8c1a80fb12cc2568ece80f32d0c2138da08097012c047405780d62492020c377083900c6773840b16ce109c72a402b837605da00ec4270451006600c862f0a4e025c00e8663005607bc43d803100d603da018c0190c5e149c04b801d0056198c0f7887b00d639e2015c01d0cc6006404b81ef056a006400e86630c5e07bc03e401d847600643178527012e00ac00e81e91ce90076015801d041e00643178527012e00c47348e4f141a11d46a68041126616c45b18d01027e1b0c73c4041812e18bc29382db1cd100c601580190c5e149c038402b8056006404b80b712b500ae03c8019003a02c431785270082025c01480b71eaa1184190805700562b8c4998031079607d4250830313da0e541cf864914ae11d4507881f1f3d015e00c862f012e007403c80b7141a025402b85b10176295c37680a31cfe2dac3528d5281770064317802908c201e400e8041012e0c6c1de83cb0c060c0c10c86490822243c203822708461ddc45140b780d602c600c862f00fb149c0f340798032025c0ae80190c5e149c145401d80321b8c03c8019012e2224035801c80f7034c31a401d80f601e400c80410dc618bc2938ec11d86025c734846916ee007475f86d10ef63efc21187a322be209c25486aa80f701e40b3801880f3006437190d700af1bb400c862f0a4e025c16086ed017d0076317815900520c6c21984fb20b6115430890670f0d006610b840d003a1d34444801d00321d3420680b70e9a03ac07781390c5204cc3a691ab1ebe03ac19482cb0b3a283401487cd044e223c02b84b506da0c0c0a181ea80af04e43148a0d01d6223c29a874d00ae167200ec40d054e00a4513801d081a01c620d80ee80af0aac3748b871d8a173c03483031082107200ec40d00f200641f2807f081a083c0148a27003a1dcc4b480571b92016c62940578cc601ec1f281650dd209ca00ec0190cc602c40148a2700ae044c2ab89591eaa01ec1f2816500fe10341cf807d0572086c1e58301240e0c4c1a6834f003a1f6442b826722ba1cc448b80bb063a01c43748dc91a4e060c629401d88a600742bc836480fb198c058860112b23d541f2816500fe00a43e486b701ae0074247807d0d3d035e03f8f5500521f244ac804701ad02c60148a270385015e0148a27081a22444ac80191eaa10341f28165041e01ec3318efd1fd610641b087a901620174090884900ae119c61641219dfa0d847f5801d06260ac48688971017626f203dc3e502ca198c244814104aa260c03d87490e620c0417f83210625006620680190e9a222400c840d02e603ac3148a0d06660694131812103d301ac76041219ebe03ac113812104ea1d340f481438f463bbc0358ec71d7e050c747412184ea03ac7af91ab06520c543148a0d0e9a0c6c11e83cb06c20e4c18181ed08da1e8c0bb8785035601ac09085351d8d06960758629059600a43e681a5047e11b2199c74d0b3900662068019054f00a45138888803300a4513840d003202da0b9c40d00f300a451380b6803300a4513840d003201e4077c06b1d8d01e60148a2700fe019c6e44019881a083c00c841b0a6a10e401480790dd203bc3ec81731dba31443ca8ed681df1ba40b98edd170e0f1476b40798a6a10e401480ef00f21ba45c3847f1dad00662068019082a098e0358d5c8033103410784390032223c7aa8efd1fd60d8405886e902e63b7c76e8b87067e3b5a00cc959087200a486b80ef00f200641998efd1fd60d5c1b0830306260e241a587a5137a1efc153826286670ccc6b44439877a19bc20dc06b10cd0e3e035851a847f00a442084db145e0a7c12c41c388c20e3c13741398c5228343348f5f235600a45138f5506361b64307823d07961d241c8869c81af00a45138f5513861f2406b826e81630cbc0148a27128e08fc0fa821d069a25c409c81c30162152a20ccfeb0606283477e841903da0ae42cf827112e2457405d8731122d10360148a27081a0d4a20ccfeb0b4a26f220ac8d908d9103620686ed0052289c375806b1da510360148a2707e701fc1e6c6ed0dd6019c6ed43bd8052289c311831b04de11821d2c47508b10e3e03f82b9005228342268220816b02d467f4155905e0554685435d84ba2182139ced71d3a31445c3827306b906be2c881ae871307b41398c4d079a2c5203dc3870dca01ea1aec3891f410afe314813281f3129407c42a9871e0de209ec069027903ae0758958849f00a43b98011032618244e5846110be0c840fa82b9098a41b210bc2bf0052093c10b82a90c0e188c7f6826b23220d9c3e482eb03ea0c848cc85a304390aa610b824f057e00a481b82a90c9a0ca422681f506ba0bfc1c88268842f0afc19789bd206e085c303834b14990e86068800900990cfe212877a8667) (q (ReplayFast.packedGroup 6 0x494803834d0c7d069e60b805b1b1505ee00f80bd03761af20bac06704ed059e0358174829f019c02e8bdc82930f247264135925205ea069c42501a504ce5e4805f1a9504960ff91a5200e0132086c06b041504260358216820709fc0ff82e304d103de0e982850bbe180c30981fb226609ac17e8345105247f207ac14f1429034e2138b6480db0c3c17e82ff0752181400b819310be27940928f8110520de202ac05506ee01540c3805501c2005c0f0830f05fa0c5403680f7021a040c4c380f501a6217412a827881a7038418782fd062a184c00b86eb01a6095475c4103821a005c0708613061e0424031806d05fa0c54856836b13da040c12a8148821b005c02a830f05fa01fc4f68a150672059c02a810900c601fc09986eb0519042607b806d002e038402a830f05fa0c540408255135604242b380d31cb904260708055002e0c3c17e831500da020412a89ab01ea043207bc055215a0dac18782fd00fe27b408480f700c604d40a480f5034e1bac0338b42834f019c5a44149861e005c0a48b25199a20a43748a1b199d052618780170dd604140a48b26826b005c50a8339026a059e07a8167029f25ac1bc413586b21bac099c05d175503de084801700aa42b41b589ed061e26ac07a81331052286c1a980f7194104ce02a810d80fe012207bc06d01c2020421284050c2e015473a80f7088e39da084c06d002e03843098055061e0bf418a90ad0c0609540408063020604cc23387b5034e3b8c3758ed48207173466440818c2639cc375810280db08a4070805500fe078415186eb1cae019c3dd405584e604340708605002e0154005808100da0c3c4f685f7111a042409a806300ce093209ac00b16be399441486e913e2399a084c01701c2184c086813500aa0c3c17e831500160954755806b1cbd02061588055821a038430b801704520b5418789ed215a0dac13280d304f220a41888f81048e053c08485bd010214842b6805484f32d8c5b98063130e2c92069c0e1061e42b41b589ed0c0a005c3758279031a20a450d80d284f32da45ba8063130e2c9a132c01701c2184c0868135061e0bf418a884103c209541328e731d5e018c4c38cc884cb1bac73e80670fb9095681482650f6904d608682290556002c725806b1d11043613980e10452081412a83f9054e09e41608281061e27b42fb888d05fa0c54086806b061e101430986170c0a180c300801705f626440c6882907b23d741888f81026a053c16681090a12020402a8f73089e13a43669035095a137a17dc30f002e286c414806916750a0613c825501c217dc035861300d2364a13cc2a704aa038430282c105f60c6c37482811cde2dfc031827886370bec16082a704aa0c3c4f685f7111a0bf40528315021a019c18780171ce205245b042fb84aa03843098e6b0bee11b2160c255056317dc09e42a784520a9c12a80e103c208a437482b105820bec446831d06361f7a18ec25500d60ac218dc9ed061e005c1148e59143620a45ae8429045a10043a68e5485f709540708613045239442fb80671b450b06114825507920ac61148e4d0bee10f212ac0e10c2e0aac15882c105aa0bec18782fd10820c5412a8e8100ce374a12ac60508ea019404f8255199a06345c342558dda01ac12a8e8685f70384309806b1cf90b56187884102790b061588e6f061e210423642b185621bac15580e10c2e0b0416a806b1ce90b560708613010611d4032806b01c218146508f25031a0c5404f8b6285830ac437582b380d60b6a158c6eb1cd20c3c420843c855708a415186eb054f395c0358e92854708a418788411c9e0a2e0338da084ab185c30282550e9a3a12140c425021a161c3828fac84f3063466242559cde0954032818d194d09567378e8116d212ac13c41c7838e231a057c255097e434405791d884cf39a47608ebf04ce109408a42679d861d34763410d821a40a20a6c14d198504ce265883a81ef1a9c18782fd062a038430990ad06e2005c1028e791ce6397414087b5205208345b1822703f604cc036826701ed04ce856836b06e20c3c42082fd13da1d3409942818452393c3098e73084a1fd420484a9107509ce1b890ac84cf42b41b58a1b05261d346114149943620a2099c01702922852077c0ef00c604ca077c0ef18e10996116842b1431098e14981fe84ab0bec12a4257852a07fa12ad0d123b2476c2d542538cae25cc32d423f8676083a0f4c1e90c6d06be2f581ae847b186424c8297019246ec7a8816104ad084e109885084530cec073820e835f17b40d742198cde0b5206ac49301a9085e02e8c48842712642af41ef852a084a0f6cb611cd639c45218d4a80b3015c02c41eb80ca328a0f4c46d04a5070e32d835500a904f609e83c7014901662608059193d05260a48496826b0f4c09a41c18c2a0a0208bc00b0701012608b8048834b002c8d841a389060fb20c1c629096905de4be82b28043008415140158916005202bc06300ad05ce00f83a082cf0f9477a411780c2045a0aec069078505661f384ae828f00442f341438032377a051c1e1014505060f080968033006404b40bb9f2a0ff204bc097074e02ec23680bb014628942f48c9e82730ddc2364049809231f2083c2650a0e141442381070b5902ee1bb80968147025c1d383770381025e05d80970146330451283c08147) (ReplayFast.packedGroup 6 0x9c018811704161d3c0f3830b060e009c08b820b025e1d3c078412f860e009c185811704160ed47ca4117827a04bc018805506160c1c013811706a503c60788030825f04f40188027060e0c2c02a8117025301ac0f3411786e63e540068563065a07d412184631ef6401c0bd81b10755043e0f380f18dda1bac0348dda8063009c183830b002a03c4105874f111200c423640f1827a00c67ca8015004e0c1c185803104d6082c196887a80633e54013830706160054018820b065a01ac4444031802a08f416d4027804e00c437580f110860292078c0270dd600c4236809f80d23662018c02700aa00c43758d1d00d6341a018c09f0062009c18380f1021e03ce7ca86ed0dd639bc7678ed31d9a3b2453282ad0ac60cb43da83fb1ac20a4c3b6877f01e63a4a087c74d03cd03c67ca8315002603c4375806b1d0a3a0473e80650da2329c094898708523992078c74d0569027e00a811f00d626aa018c0270062247c06380268063009c035802f80be178a013c015004e00bc22480a4805f009c00a8136804f009c00a802f0026261c0188e690107018c6604031802a2352017cf95062a005402a820503aa00bc0188ec51d7e34640878e8e80630f240ac8477013e14e2017c3731f2a222c1f183070616006c0f681e501061ebc01883cf066e19fc0178607022e136446784210862250c097408387c618ac30683730616006c0f2873302f9009e00a8027010603c409b8ec51d7e3aa4374822d04cd04de236811580d23642078c015026e03c47348ebf1d823a3c754822d08520f8408a8396826f11b444440f1802a03c42368e4e81e300541f08f2d08da39d47398e5d01e239da041c01508da2d8a013c27f002a01547ca8315004e112c0418ec51d7e3464087c5110999020e1f48f95062a005402a808308ae027c2668475021d020e7ca831500260c1c1858015065a0a4c0fa81ff05de023c239809f0105009e00a8281004e393c74e8e971d163a3c2eb86e91d361d3474f402784fe00541838205026e009c46a887a804f3e5401383b5066d04de7ca8315002a01542b1832d052604dc113820d0f6a1db43bf828500d63afc68c8ea9101a3572142cd0101e63532140c015089509fe00a82b304d70e3c73441d5871e2d8a0accb15189a313c23a809e806729ec0198a3503aa232c13f40f780260a1446582810c0629ec2f0826b01ee10b40ac428191960a1400991b5203600cc31a82ef03ea0d9c7b68a7884ff0dbc7cb8893142d077e2fc844103bd09ee00980af23b203248688987126109e6033805d175d057e0af83fe81ff019c07f4255936a23543be89870fce1cec72e424d860e46e2124c613060e0924100423d802a0e3a0f6c5250946100a0f2d1bd2382100a084c015071e031e3758108802b005406381db86e6166442541078c2e041a0e5c4dd209e2bd20e3c30b1281031e51280c682c3006c30c894b060e0c2c01d85130a2e117c0fa829502c23d4424881c6830b076c2e44163803618644a58307061622340f74159860e07d2098cb07175e2f945088bec825b1ba4756410783ea0a54231410380b63092063c01506ee04f2049c61302c5024602e8bea808b19ac85240318542421c0ff4015840a004c00a80310c3200ec243894b0a260c2c183804504163d9c1b4817f0b1e103c0e58230808b00fc2464033802629ec1b788cb236a3e5c53c8103076207d2018c055002a12341b990b50b32428433184e309ca0f7200ac01300aa00c430c894b06160c1c1348015050a14640dc8803008a0bbc0fa85c106ce0b0c53c4015802600c430c894b060e0c2c01d851300160054048820b106209541b58412802b00c400a810700661a6c0c281e4807f004c109823c806700cc0058031002a041c1268991007e07b40348d931b36290c697403f9cb601a46c6403380620154009861912960c1c185803b0a26121c22f81f5052604dc1478493056e142a018c377144a0f9c018818d020e07940188055026100c60188285133500c684a801300aa04b406482971eba00c411481f505de18d2018c00b00260814019812d01923d7411382970366002c0838055212a09a41f38013040a41b403d80930c6a421c1b58473018e1b041808315041a1ed43fa876d0fd2056401f83ef07d614245298030807f33f45af803f1a9100c6213803116c1056667d8b5d007e351a096c159020e0f9c009812d1dea07960ae81e484530cac2e4412d820e056402a81a50b06163413285f90a9a13fc24e812d00aa4254134800b020e004c1028093045209e467e8e6516be397c5088e6684f307b403481e484530f9c30981631296424449b865c833714fc6c54159802608140c2800b00aa42544f8845f00f600ce0199040820f0ddc08340158026186400a803a826327c484a845f0526004c0cd81f4820f08a400983e700aa11b47ca884102b212c482090b50b3242843008f2d026213941b1810684ef08b408a42238026184c4a58307044509a62db82c6834b141427281a484cb002c57f407b80260a4c03d81f48453004c30c894b06160c1c1268229111a082a12ac4870b1a0a9420781ca849b004c30c894b060e0c2c01d851313b6084c13d836b0e960a9453f88c684530814009823d042f1234236420b83ea0a4c23141fb801a092c3f2807483a700340434125801a092c03a8967234a))))) (q (q (q (ReplayFast.packedGroup 6 0x9fc084802500aa005432480270112158c0a48133016a043c06986768057009c30b804f002606cc185830700ae00ac02a8025002a19243a680c680b33e5404583150302083449180fa805700940138617009e004c0d9830b060e015c01380c9044e06cc181829700260154102908705de00ac236874d1f2a022c18a8181041a1ed43bf806b02aa03ec68e86e91a3d00ae0138617019208140d990870e9a0f3c183830b0132005402a802b00f60054146402b9f2a0c54035802a80af1d4c0f7404f827a1d34017c055040a015c02c402b81063aa2012c0270c2e005402a801b004a06d4244815f013e1d1c4468295070d0096012808106a60094040802e804b020401390d500360f8430b801500aa0814015819906b6029c42886311fae417c21a80250a4a33ac2b8804f093629d43d780e2814f029c013402b805611b202bc373212a482c086402b840a01540408027007e006c30b909503ca0dcc02b802b021902ce30b824d020e0a541b0830b0e920e72053c617049a42543a98106813f0c1c19c82fc81073b1c7628ebf132a2dda040c0270c2e0f843de8851027a43543888f9480f3185c126909508be041a013c027030e0204041807906a5020e03c802f010301e406f80b300f3009c00a80790102020c03f881707060244085408380f20054040800d004e01fc0418087013d024637581031b31020e03c801501220204006802707ca19bc7e680831ce639d47278e771cba1094223808719410246013807f00f20054040809103a6027e37580b7069102460138015043201e403f810a8103009c1f2866f1f9a020c03c801500aa0244324809f1e760154013807f00f2005433780910c92033c10480a703b2066c07789ab0ede0202067c02700fe19bc04183e51f9a01e40488055002a192404f839f08a603fc06780d9002607cc4c589991146034c40e89cf00b608b460f40d980aa009c337808307ca3f3403c8091002a192404f80d914b9043e5af8e5f1c961dbc6a440d98c92027c4c5864907ca036477a80ff93321bac73e8e570ede354204fce731cea2d8c7278e77045a10ac42d816e8123009c1f2866f1f9a01e4041807f002a015430c801b043208240488ce100b62ed2048c0910216262c1f280d91dea027a06cc6eb13560d240888e7c813f26643758e7d01b23542048ca5d1ced01e6048802700f2003403f80870241024600a802700f2003403f810e80f3009c1f2866f1f9a020c03f801500aa024403c809f0d1a1bdc17982ad00ce1a2c1fd8ce8813f047c156802707ca19bc7e68091010601e403f80ff013d047e0138091010601e403f86eb00ce375a07fc067057a143434386eb0d05027e03386d280f3009c1f2866f1f9a01e400a802700fe078404f82ad00ce237c6e08dc307f62d0a03cc015004e0f943378fcd00fe082403c809f80ce371203cc0671b82370c5a18dab00f209da048c09f004e086403f86eb00ce024204fc027002a0864049c07f01fd020e02a802700fe027c00a809301061d3408e800d010e0d4c0d6411d8c92031e1a980c6821f021c146409f8e9a009c03f8015013e037e1f98026818f39ec7398e7916c6133c72740b3804e01fc00a809f80ce21fa041c083004e186404d807f043202cc37686eb00b6376a041c015004e186404d821900fe03fc4444027944a020c01383530106009c017c0151111009e01380830c26005402a802f12ce0474185809f049a117c375820b08b9027e08a8e68805f009c04180c7123e00bc375809e805f184c0e38f9508be0c940fa802f048a03360098262818f020c00a80551a0239a473c8e7516c6031c3248e4f022a3bc442085630fd60c0c0668d4c818f00540138093010639a402a801b023e0452041c083004e184c04980c712ce0934185812501be181c029810e824b009c063805508da04764b3830b0c26093403a824b001a3e541b9856308be082c1698125200e05ec1d581c50bd61744527817c821b42547ca884106e60eac18383b3066d031e06381290105031e236808300aa071c7ca884106e6158c18a830300d6031c00d8013075606ac02e810d02ce1e6c5e6811d1625031e01380831f2a0c940e3845f03ea091430981ff0526031a08fcf95064a117c30981c703ea09140ff829306e6187c0f281ed02fa162408f40938e9a024a06fc075049600343098117063207ec848897301be070a041c08300e30054038411f8c26077c11881910609045e309824503fe0bb418c40938126000c1249095022e1d4c0fa41178c3a184c1228a3f0dbe15cc32c4083802a020c009838e8107009c23680318492184c00a81c71f2a0cb40fa824503fe0a4c1c74027802a00c401380f08063009c00a806b0061014e7ca8373215d009e00a8053004e247c734402781060034013801500a61f4c03283488107009c00a80530106045437588451b31020e02a8619002a19247ca8315010603ce7398b63099a393a041c8a3133213340404053804e01543a68053010601ac37c846d001a015400a8619073e081442083730fa607dc16888ef0a1a1ad415689d904c2278a041c053001a009c00a806b0fa6020a029c46d00aa005401386190e9a014c035811f1f2a0c9406386eb01e63472029c06b1d7e3b045bb8ec300a63a3a078c353111100c60f3887a804f009c420813d0026252a013c30b060e) (ReplayFast.packedGroup 6 0x385a048c675042d022e02d80a48103037c025c0090319003e604805b014a170c0d188c9063d002600483e50c1618141f380d9001e000c1df804b048e02440b980508097032c04080050116034406e80bd037e012a06ec3b90195022e1f380d9001e000c302860b077e022a065c605001e00241498f53041502060078605212a08a4105404d87ce0f841f180808097001406883bb0179003e107833b07ca1824026800f00960f9c06c806101bd012e1f28609009a003c1f380d9009601a402b404b809603741ec83d5079e01341f380d907c20f947138e33028603840b989970196108c17e830301ce09c414c8f9d08ea38f2073c0d100121d8c07e863481c30f9c06c83e51c660f641e7860b05c60cd404740cb87ce03641f28e3307b20f541e7817301960cf404740cb81a2001406587b081bb037417e80e1068e0d140b940e1875200247c181f5071a1d8a06ec0d1000a0e2c06e859f075a07d206ec34d069605ca025c3e50c120134007804b07ce03641f280691c65012e1f28609009a003c03483e50c12013400782ff06020f9c06c80dd033a012a06ec3e701b20d0c002806101be034406e83b1076602f206ec3e507ce036430587b102e202762368e1681170f94028404d87ca0f9c06c860b063e013401280518136037a026c37300a20f641ea8005009a034405e81bf1df20bfc7c2808a811f01ac70c408b87b20f841f2800902fa179483685b309ce0a6424e4051800a013406880bd037e00241b982ff112607d40cb83910ec501360268373112501360eb860b063e0f9c06c8009009a0b340fa835f032e22743b1404d800a0f841f1800905c60374170804d00a2023c1bf808b0c7e15d427784170b7e44dc11881bd0baa04ec04e907a81b3181430488f90031031e063847d01c1031e06380e706620362074c6230c26045c18c82e723a5039e04b80c701b202de18580b70601038e4be8329096e2b7c0fa40a7951e029a011c97d065e3fac011830081b3036442a40e181b204aa06fc0070c81036637580c6819f24b404b40c781b2031c02f8baa818f036406780c701ce03dc0358ca6818f025c06340d9998a03640038ccc81b3033c1f080250cde326404b861923c60412067c02d018f009464c402d805a32fc0058ccd020a00b43718cbe805b32dc0038ccd018e009464c8097005a1d943568c77164e1c7c63640c7800e041466640b783420ebc11a85a8816b0dac1b08234800f0ddc00380971eaa425411a80b7016a0df205bc1a10b5102d605a8007012e3d540bb84b10bd102d6003809707ce27241bb848d0e9a28940ae852a800f00941bb8c950902001c48a40a7846e2582050c0eb012d01c630b897d02ca01c412b40558c2e0382027c0551c29012602780488137018c48a8e16812700fc78e4091869a0d44100404392fa010c00b8f25061e085407a408783c20ddc00c408387be141428384e508f502061cf855713c214cc434407184660a5411a874922b901be7aa8375000a272202cc07f1b0d015e3758e3680ab000c19d8de280971bb471c402b91661bac015403f8c5218940258003007d012e0258625067605a2025c6290c4a00fe01f86250c521bac3748e42807f39243768e40806316540058507226a15942ea855880571bb4724402780061b12012c33b0006083a00ac0150026032414b84990096062200ac297093e00fa001c0270cc6000c1b8826c8007009c001801513a209ea00ac003004e009400a805900f20d4a012c00300fe005404880150006009403f802700de0f32012c015004a00c4001807f00aa09e4033805d0a1a2fa45f2841f160d0056001807f002a00ac0854025804a015c4518025000601fc0a74057800601fc012801500ae393a018c003004e185c00a809b006203c402cc00d00fe021c027c06302e901160fa86dd05bd00c601280550006009c30b83e5008a026c00a811d0006009c30b809b07ca0114012807f00aa00c445e806700ba04c45f54031800600ae00a80928007009c001802b002a01e4078402f8c2e09341149095020d00ae013800300f204a4013800300f201c2001c0270c2e000c00981b306160c1c017802b006207bc22f8352806301540158027000606cc18582970192004c102908705de18d401382970c2e032410281b3210e0bc47a8847305de009402a80150c923e5418a8055004e032411381b306060a5c009820d0f6a01643f483ef19f500ae236802f004e000c064822703660c1c18583030026009430b80551f2a0c5401581ef045208343da877f0dd601ac0aa80f91a3900ae01580270006032401781b306060a5c0098025040a421c177808b03023e5418a822700aa08343da80310dd601ac0aa80a080631dfc035815501f6342a017c003004a005402a802f0c9239a473c8115002a2d8c72780551a02009c0d9830706160c0c00986171f2a095418a8d4d01e608a40f7402f88da01c47ca8315002a009402a80270006032411381b306160a5c0098617011200c42b1845f041a22543da8f510eda1fa4239802f116a0fbc4738d20805f2dbc74b8d0d1d1620346ab4003805600940138015009e03a4001802f06a639a473b8e4f183a2d8c72e847709561d5a017c027009e000c11e83cd004e013c001802e80af005414540038cc6185c7e68003013e425422f81ee809f04f413f810906a6)) (q (ReplayFast.packedGroup 6 0x2400583e7008243240238055212a00bc008879113920f6c4be8f55099209040388453052a07d42ca858d007e00043988efd060205b405680950436134c1fb808d01ca0464037805905ca04b42524059801623b402f800b01a20352008c041002227c484a845f00aa000c00480a500ae000c03d8480807f185c01f89ef05e20322008c041000600cc0208003001600440208003008e00bc00486e9043e2d6c213809c805f198c1f38041219201e4004909500aa09a40598f550016000c019802f034a1654007805f0e0624f402c8630808f01040238009144a3d54264804880e33d5403840478082000c0048d7f144a019c709404180122894020837703d10106004804106ee0cec00e80970476002404b82511eaa2b84089804681ab28940338b0c81a316048514093846a0332024c093009200a487940cb80260f9c4f440c588de031205fc2b9059207d205cc0291fc902562d381c8808f014431491ab1ebe0b2c8208329089a1f240238094815f08ac21286530d021fb416c8820815b17bc2fc826481472df45b88b2316f22dec5b682e50c71026e11c80e880a70024029404d86ee0132022c6610089025602882588127053c0d3402180060082047c003001d023600380c681130024246408587ce0362041c095014501a62368e7100d2366a037c9e70d2e22da02cc06f00b200ca037c3e710e6002c3538009015e00cc00786e900d210ba02cc6e900121d346c4805b1829015e02b8bd900ba051202bc05b00ce289460140518052025a026c02500ae003a008c6e91c61002600483e121aa023c3148f550962006400d80708013009400485f706e642b400c8011112e01fc0d1402b8dd2388a004c6630012185c041889700fe08fc00c808c8013198c04188411f2a0d0c03f802b0032014416280090b4200fe351869d09e2462a004cf950cc621041a1802b058a0ed40418019009a0cdc483800910823e541a18663007e0a6c28f84850625013633180590e9a013202cc3e303c501361b9819d10823e541a182990cc6020c0158019112e083c19d89e1009a0b3c0fa8395017e0e7c042804b0c1a0164431835d10c901361a1829e80570134001889700fe00ac4d781a28057198c041839f212a21047ca834306e600ac044806f07b63d54137816b15da1c9c0838295046a155c3a3839b0bfa114c0ff81350af2147c2c9823104361b841cc82f48113000c331808300fe003c01986eb00be302a015c6630106000c015404d8006198c0418089009a00ae46c802a809b03243318083073e4254001889706e63e540fc8f5503ae27840268f3f0126026c31090df036d026e14b80030c6214cc2ab893d13d627fc4ef825d00b1022600186630106225c03f8373033a01e44d7808901962784035805880a3198c04188411f2a0d0c1b98739111a11941cf87470e920c4c30b8107052a026c0d48013019205fc0f7889505c60bbc2ee82df092a0f44028819d0e121c4c04485fd0133114c2bc40518bba21047ca834300fe24a419b809900a20a6c26a409b86e605f2041c3730b32020c39c408f811e0e9c00a81da811f009444b807f011b003c040808e810b1c44483406d8006020202cce151c262d4c69f85231c310146334803f0d99004600880ad00fe009400740119082064c184830d139607d404683cf010a040422d8193002201642f985f90bda05440a585750aee3e4c0e685b120da0a4453882e905da127432e81b91ed202e430086030d9a009403680ad00a2225c019820f0dd6386471e8b571c5e38fc18b8e3a80b302140808193002201640bc809b009606ec895405988b602142c985b304620f4424980d080a30214080802508b602b40c980112082016428181270b8e012c02840858bee051c0428897061a0c2403681930b7209f404689cb05320a72042c147061a0c2422d81930022026c042847101b902160c980110a3a0354042823081bb0c3418481930a42272c2fc81f5093a023204dc0ad004a037c22d8897013503467ca81010326004417b8835131e16cc2e88123093a400c2fc804b225502360c98011011a0bac13e40598326272c1f3877300b20a22056c06d049e025a055c065000d02961bb800e813b030c2ca801c8123020470c408b844a025a040c6eb0065016642f83a306de0c240cf80aa806700cc71080670066388402c806180d6003a019c033112e361a02bc06501bd00ce0c3801d80d2003e02b8e33001638b40408e25015a00740078e17015a377401980610149003e02b8e33001638b405680811c4a38dc070800e8103015c7198081074e015c71980e701a2022c0488e3503820272045cc090b86385c0ab808a81a3015c719809121aa38d2040c0571c66024471a8501002a0fb2039c0d101ba170c70b80811c4a006c04880731c69037606e8e250103020471b40dd9c6e084c71a809101d502060f086eb1c66002c716800f00ea259c1c886e91c72289422f8e170446170a030c05b00c20202004c00905b902b671b86eb1c66289406e8e16803b38dc007cddd003a1ba471c800f015a385c03380cb014900765aa801d04e60272075c6eb1c65039e04883411c6902060408c0881c3096c0d18063010103760f081ce81a3015c71940cb9c6e1bac719874d096101b60098193061e01b410089e504060d4414983690d620be2048c091144a) (ReplayFast.packedGroup 5 0x2c004801103e100260048015811204e2004c009144a00540ad802d000628940178377011228ac047402f8c32006c512897d12960c2c0448f55046a0334024402d944a00540ad8009144a395c51280031c26289437480111cb100560168a25001200bc008803501da00240168a25005e00d40f08011002a1ba4613837700be39c201ac1e1144a395c00a803b184900be5128035005e013201ac33b1c3d00be512802f006a0cec02f80a4806b0cec601402f80960cec0008a251c3a2d4c06b80a4805b289473e802d041e28943748e7f0676004470d402d944a39f40018e1b0dd2004473f4009944a0024017802d004a386a016c009144a00bc0168035012e012c06980c30b2a1664141841c806b289401a83771cd500d651283e7017207aa017c025008200b40048021005e083c0288097009600d41bb8194806b0f9c3b9804b0022020c1bb816d07d2002c229806b000228941f3814d1d960b946af8d1b027e14d447e843b050d00be01683e70172018c003402d801200840e88021001200940088c0c8013008401f8009005a0ddc03580250b8600440ee402d944a308c0168c03002201da016c003015e083a004c03f006a0fa4004800300660f9c05c802d00ca289401783e90012000c01983e7017200b41bb806500fa01747674009841e011404b804b008a289404380091cde0e94742400984ea01ac0048b7e808b1da40194035807e00d41078045008e1da40524047944a0f9c028809700221dcc02586e9008e08bc00484c304ea3422023c08717010116212847500ca405c22c86e90fd210dc3b4804500962d640088b8e808b050406f4035808e02ac023804500aa01641bb800b05ae00d202ec2af04bd00d61f4800b006a114c21280070e5612cc50586f10d7501661bb86e900223b4202ac0470156011402383e90002289400580cb00aa0ddc5b08b23055e028a02ac37716f9011e1f380b9008b000c51280a501120ddc035801d1af9010603580a4807f0ddc0008a25007e39b40448836807f0224236402180ba01042cc803f00b628940104041807e016c512804100431ba46cd8011004235f2020c507000210ea01fca2500ba00ee02f802f86ee39ba00ad0d7012d0046513833108fa02dc02840099f421eac0584001800200441bb8009083a083c19d801c8003000400883770012289402881b902790046008816300010046017800100220054512801b013e425430a803b0a2643540058631007e231c24886db030a011201fc00121aa0044005802f0c620054512801b013e425430a803b111a011424885d50a1500be0b080008023000400d90d507ce0afc03840018cc6))) (q (q (ReplayFast.packedGroup 4 0x8c8d686bd017e038c10e400b8002006418780a680131c9c04c4001804a0ddc0048001144a00cc015800100c100263a68008800302240048001014210740088a25108a1ba40344001801218a4506801306520c8400082ff000e00441f887370349001e0538043002e0aa2000c377001218a4009832906420c2c0fa82bb002228340fc8f5f000e402c04d800b03060c3c134816d00021d2c17b809507ce3c74334861903ee21bc39c80ad15de13542c18f430d9a220c0c5806f002a04640378037007a00e444d80a9110d005600588c300b60352009c00923560bf49038097060e3d548d580970c5208d42d781f480130024009830105fa00743118014803b0ddc012800f00260c041b59207001200741118020803b0ddc012800f0176004e009820f0676004c01683770112007420e4013805a004c001808900ad004e00486130026006c4a5830b04920ed44ed40138012184c001802d005e01cc01980310026252c1858223065a000c51286e900d6388a018c02d005e000c51281a2804301ac5128021180500be2ca803b006a00c419181cb040e00ba01dc009048a3d7401a8031065619b201ac0090c26063a017c0090c260004005865b0cae094c2a684f500ea1142016c32900222b8200ac08b060e046a004c0150012002c512804f144a) (ReplayFast.packedGroup 3 0x84411a81c703921f242f78ada803b005c002800b003a007e300893b0795007601481fd0422031200bc97d002e0ca414a40179e9e2104512897d017e00a40029007017a03042ed89fc800b001405c40078d7e0c3c4be82fd05fe0ca41b980068017021400580ce802b083c036800f00060184000800300fe360c033800e8027302c03f805b1b05003e5128013001e009c00a801106a6004a00ac081002700040078de7000638640088888801f00040f08019067600360008a2501220204000806b001e019c03f8d82800b18243028005001a0ca4230400d92fa0f5c18580928017000400c8a8f001a093400f82370016)) (q (ReplayFast.packedGroup 2 0x16107801512fa00140149207060202fc05a821c800b000400e8017000a25f4014800700160e7c008832905ee0cbc1858153017e08d40fa8f5f04420edc30389fb001219fc02989070e8e1f240c580db05be08c40d78a80803b005c4be802921120c2c05f4017865e005c0028029001600741d9801f03fa) (q (ReplayFast.packedGroup 1 0x83c0028007000601ac0474003800a083c10c8001000a001c10780030102004a003c00f0002006400d83e100c620cc0634005800a005400780630119) (ReplayFast.packedGroup 0 0x94006800300020062001c1e1001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30440 : (runProg 6 (evenMask 217) (s30440,get4 s30440 0) p30440).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h5 h9 h50 h57 h73 h89 h122 h125 h127
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u61 := (R u125 Z3105 125)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s30440 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3679,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z933 u81 81),Z5733,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1762,Z6957,Z1762,Z1762⟩,⟨(R u113 Z2506 113),Z7546,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z287,Z4758,Z287,Z287⟩,⟨Z1124,Z6206,Z1124,Z1124⟩,⟨Z1951,Z7074,Z1951,Z1951⟩,⟨Z2764,(R Z7679 u122 122),Z2764,Z2764⟩⟩,⟨⟨Z501,Z5017,Z501,Z501⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6606,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2110,Z7231,Z2110,Z2110⟩,(R u57 Z3003 57)⟩,⟨⟨Z671,Z5224,Z671,Z671⟩,⟨(R u32 Z1531 32),Z6861,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2326,Z7415,Z2326,Z2326⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z985 u81 81),Z5966,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1817,Z6977,Z1817,Z1817⟩,⟨(R u113 Z2604 113),(R Z7575 u122 122),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z310,Z4803,Z310,Z310⟩,⟨Z1145,Z6310,Z1145,Z1145⟩,⟨Z1973,Z7111,Z1973,Z1973⟩,⟨Z2784,(R Z7756 u122 122),Z2784,Z2784⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5066,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1388 89),Z6738,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2183 u122 122),Z7272,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3078⟩,⟨⟨Z718,Z5263,Z718,Z718⟩,⟨(R u32 Z1574 32),Z6893,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2350 48),Z7446,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3488⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3861,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1025,Z6042,Z1025,Z1025⟩,⟨Z1856,Z7007,Z1856,Z1856⟩,⟨Z2661,(R Z7615 u122 122),Z2661,Z2661⟩⟩,⟨⟨(R Z349 u69 69),Z4889,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1187,Z6402,Z1187,Z1187⟩,⟨Z2010,Z7145,Z2010,Z2010⟩,⟨(R u127 Z2827 127),Z7798,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z569,Z5117,Z569,Z569⟩,⟨(R u32 Z1432 32),Z6785,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2226,Z7323,Z2226,Z2226⟩,(R Z3181 u61 61)⟩,⟨⟨Z765,Z5330,Z765,Z765⟩,⟨(R u32 Z1629 32),Z6915,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2390 112),Z7468,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3524⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z4344,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u5 Z1050 5),Z6122,(R u5 Z1050 5),(R u5 Z1050 5)⟩,⟨Z1899,Z7032,Z1899,Z1899⟩,⟨(R u113 Z2708 113),Z7655,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z398,Z4939,Z398,Z398⟩,⟨(R u96 Z1229 96),(R Z6482 u122 122),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2045 48),Z7190,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2882,(R Z7834 u122 122),Z2882,Z2882⟩⟩,⟨⟨Z621,Z5152,Z621,Z621⟩,⟨(R u125 (R u89 Z1499 89) 125),Z6821,(R u125 (R u89 Z1499 89) 125),(R u125 (R u89 Z1499 89) 125)⟩,⟨(R u48 Z2260 48),(R Z7374 u122 122),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3333⟩,⟨⟨Z883,Z5511,Z883,Z883⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6938,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2458 48),Z7502,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3703,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z5764,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6963,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2513 113),Z7550,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z293,Z4773,Z293,Z293⟩,⟨Z1129,Z6242,Z1129,Z1129⟩,⟨Z1956,(R Z7079 u122 122),Z1956,Z1956⟩,⟨Z2771,Z7733,Z2771,Z2771⟩⟩,⟨⟨(R Z506 u73 73),Z5029,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u89 Z1336 89),Z6717,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2136,Z7236,Z2136,Z2136⟩,(R u127 Z3032 127)⟩,⟨⟨Z679,Z5236,Z679,Z679⟩,⟨(R u32 Z1535 32),(R Z6871 u122 122),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u125 Z2331 125),Z7421,(R u125 Z2331 125),(R u125 Z2331 125)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3821,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z992,Z5982,Z992,Z992⟩,⟨Z1828,Z6992,Z1828,Z1828⟩,⟨(R u113 Z2614 113),(R Z7594 u122 122),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z320,Z4828,Z320,Z320⟩,⟨Z1159,Z6326,Z1159,Z1159⟩,⟨Z1977,Z7116,Z1977,Z1977⟩,⟨Z2797,Z7769,Z2797,Z2797⟩⟩,⟨⟨Z548,Z5071,Z548,Z548⟩,⟨(R u89 Z1397 89),Z6746,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R Z2187 u122 122),(R Z7280 u122 122),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨Z723,Z5269,Z723,Z723⟩,⟨(R u96 Z1599 96),Z6897,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2361 48),Z7453,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3495⟩⟩,⟨⟨⟨Z180,Z3868,Z180,Z180⟩,⟨Z1030,Z6062,Z1030,Z1030⟩,⟨Z1860,(R Z7013 u122 122),Z1860,Z1860⟩,⟨Z2669,(R Z7630 u122 122),Z2669,Z2669⟩⟩,⟨⟨Z374,Z4910,Z374,Z374⟩,⟨Z1191,Z6422,Z1191,Z1191⟩,⟨Z2018,Z7152,Z2018,Z2018⟩,⟨Z2832,(R Z7805 u122 122),Z2832,Z2832⟩⟩,⟨⟨Z593,Z5133,Z593,Z593⟩,⟨(R u96 Z1446 96),(R Z6790 u122 122),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2230,Z7334,Z2230,Z2230⟩,(R u125 Z3193 125)⟩,⟨⟨Z773,Z5363,Z773,Z773⟩,⟨(R u32 Z1642 32),Z6920,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2410 48),Z7472,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3534⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z4652,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R (R Z1089 u69 69) u81 81),Z6142,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1918,Z7046,Z1918,Z1918⟩,⟨(R u125 (R u113 Z2718 113) 125),Z7660,(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩⟩,⟨⟨Z404,Z4944,Z404,Z404⟩,⟨(R u96 Z1238 96),Z6542,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2061 112),Z7197,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u57 (R u49 Z2895 49) 57)⟩,⟨⟨(R u5 Z632 5),Z5172,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u89 Z1504 89),(R Z6826 u122 122),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2274 112),Z7379,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3351⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5548,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1712,Z6942,Z1712,Z1712⟩,⟨(R u48 Z2471 48),Z7506,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3760,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z967,Z5800,Z967,Z967⟩,⟨Z1797,Z6967,Z1797,Z1797⟩,⟨(R u113 Z2551 113),(R Z7564 u122 122),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z297 u69 69),Z4779,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1137,Z6262,Z1137,Z1137⟩,⟨Z1962,(R Z7092 u122 122),Z1962,Z1962⟩,⟨Z2776,Z7744,Z2776,Z2776⟩⟩,⟨⟨(R Z510 u73 73),Z5058,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1347,Z6722,Z1347,Z1347⟩,⟨Z2156,(R Z7254 u122 122),Z2156,Z2156⟩,(R u127 Z3043 127)⟩,⟨⟨Z697,Z5247,Z697,Z697⟩,⟨(R u96 Z1556 96),Z6884,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u125 Z2335 125),Z7427,(R u125 Z2335 125),(R u125 Z2335 125)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3828,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1015,Z6002,Z1015,Z1015⟩,⟨Z1846,Z6996,Z1846,Z1846⟩,⟨Z2626,Z7603,Z2626,Z2626⟩⟩,⟨⟨Z334,Z4849,Z334,Z334⟩,⟨Z1167,Z6342,Z1167,Z1167⟩,⟨Z1993,Z7131,Z1993,Z1993⟩,⟨(R (R (R Z2813 u51 51) u53 53) u63 63),Z7777,(R (R (R Z2813 u51 51) u53 53) u63 63),(R (R (R Z2813 u51 51) u53 53) u63 63)⟩⟩,⟨⟨Z558,Z5091,Z558,Z558⟩,⟨(R u89 Z1401 89),Z6762,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2204,Z7299,Z2204,Z2204⟩,(R u125 Z3141 125)⟩,⟨⟨Z737,Z5280,Z737,Z737⟩,⟨(R u96 Z1603 96),Z6903,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2375 112),Z7457,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3501⟩⟩,⟨⟨⟨Z190,Z3877,Z190,Z190⟩,⟨Z1037,Z6078,Z1037,Z1037⟩,⟨Z1866,(R Z7019 u122 122),Z1866,Z1866⟩,⟨Z2673,Z7646,Z2673,Z2673⟩⟩,⟨⟨Z380,Z4921,Z380,Z380⟩,⟨Z1197,Z6454,Z1197,Z1197⟩,⟨Z2022,Z7159,Z2022,Z2022⟩,⟨Z2841,Z7813,Z2841,Z2841⟩⟩,⟨⟨Z606,Z5141,Z606,Z606⟩,⟨(R u96 Z1456 96),Z6804,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2236,(R Z7340 u122 122),Z2236,Z2236⟩,(R u127 (R u125 Z3251 125) 127)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5376,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1646 96),Z6927,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2431 112),Z7479,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3613⟩⟩,⟨⟨⟨(R u5 Z251 5),Z4740,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨Z1095,Z6170,Z1095,Z1095⟩,⟨(R Z1923 u69 69),Z7056,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u125 (R u113 Z2725 113) 125),Z7665,(R u125 (R u113 Z2725 113) 125),(R u125 (R u113 Z2725 113) 125)⟩⟩,⟨⟨Z472,Z4971,Z472,Z472⟩,⟨(R u96 Z1245 96),Z6562,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2070 112),Z7208,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u57 Z2949 57)⟩,⟨⟨Z647,Z5185,Z647,Z647⟩,⟨(R u125 (R u89 Z1510 89) 125),Z6848,(R u125 (R u89 Z1510 89) 125),(R u125 (R u89 Z1510 89) 125)⟩,⟨(R u112 Z2281 112),(R Z7389 u122 122),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3394⟩,⟨⟨Z922,Z5610,Z922,Z922⟩,⟨Z1749,Z6947,Z1749,Z1749⟩,⟨(R u112 Z2476 112),Z7510,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3764,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z979,(R Z5943 u122 122),Z979,Z979⟩,⟨Z1812,Z6973,Z1812,Z1812⟩,⟨(R u113 Z2558 113),Z7571,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u5 Z303 5),Z4790,(R u5 Z303 5),(R u5 Z303 5)⟩,⟨Z1141,Z6286,Z1141,Z1141⟩,⟨Z1969,(R Z7104 u122 122),Z1969,Z1969⟩,⟨Z2780,Z7749,Z2780,Z2780⟩⟩,⟨⟨Z522,Z5062,Z522,Z522⟩,⟨Z1377,Z6726,Z1377,Z1377⟩,⟨Z2169,Z7265,Z2169,Z2169⟩,Z3052⟩,⟨⟨Z706,Z5259,Z706,Z706⟩,⟨(R u96 Z1560 96),Z6888,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u125 Z2340 125),(R Z7431 u122 122),(R u125 Z2340 125),(R u125 Z2340 125)⟩,Z3454⟩⟩,⟨⟨⟨Z159,Z3832,Z159,Z159⟩,⟨Z1019,Z6022,Z1019,Z1019⟩,⟨Z1851,Z7003,Z1851,Z1851⟩,⟨(R (R Z2649 u50 50) u51 51),Z7610,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z344,Z4861,Z344,Z344⟩,⟨Z1180,Z6370,Z1180,Z1180⟩,⟨Z2004,Z7135,Z2004,Z2004⟩,⟨Z2820,(R Z7784 u122 122),Z2820,Z2820⟩⟩,⟨⟨(R Z562 u73 73),Z5104,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u32 Z1419 32),Z6773,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2218,Z7308,Z2218,Z2218⟩,(R u125 (R Z3156 u121 121) 125)⟩,⟨⟨Z745,Z5298,Z745,Z745⟩,⟨(R u127 (R u96 Z1607 96) 127),Z6909,(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u112 Z2385 112),Z7463,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3510⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z4124,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1041,Z6106,Z1041,Z1041⟩,⟨Z1870,(R Z7024 u122 122),Z1870,Z1870⟩,⟨Z2677,Z7650,Z2677,Z2677⟩⟩,⟨⟨Z386,Z4929,Z386,Z386⟩,⟨(R u32 Z1209 32),Z6466,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2027,(R Z7164 u122 122),Z2027,Z2027⟩,⟨Z2867,Z7821,Z2867,Z2867⟩⟩,⟨⟨Z616,Z5146,Z616,Z616⟩,⟨Z1480,Z6814,Z1480,Z1480⟩,⟨Z2240,(R Z7359 u122 122),Z2240,Z2240⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5424,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1652 96),Z6933,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u127 (R u112 Z2435 112) 127),Z7484,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3617⟩⟩,⟨⟨⟨Z263,Z4745,Z263,Z263⟩,⟨Z1114,Z6186,Z1114,Z1114⟩,⟨Z1934,Z7066,Z1934,Z1934⟩,⟨Z2749,(R Z7670 u122 122),Z2749,Z2749⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5007,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6586,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2076 112),(R Z7224 u122 122),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2959⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5201,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1521 32),Z6857,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2292,Z7404,Z2292,Z2292⟩,Z3412⟩,⟨⟨Z929,Z5712,Z929,Z929⟩,⟨Z1758,Z6952,Z1758,Z1758⟩,⟨(R u112 Z2481 112),Z7532,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z934 u81 81),Z5743,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1763,Z6959,Z1763,Z1763⟩,⟨(R u113 Z2507 113),Z7547,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z290,Z4761,Z290,Z290⟩,⟨Z1125,Z6218,Z1125,Z1125⟩,⟨Z1953,Z7075,Z1953,Z1953⟩,⟨Z2768,Z7680,Z2768,Z2768⟩⟩,⟨⟨Z502,Z5018,Z502,Z502⟩,⟨Z1307,Z6713,Z1307,Z1307⟩,⟨(R (R Z2133 u73 73) u121 121),Z7232,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3009⟩,⟨⟨Z676,Z5225,Z676,Z676⟩,⟨(R u32 Z1532 32),Z6864,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u125 Z2327 125),Z7416,(R u125 Z2327 125),(R u125 Z2327 125)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z986 u81 81),Z5970,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1818,Z6978,Z1818,Z1818⟩,⟨(R u113 Z2605 113),Z7576,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u5 Z314 5),Z4816,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨Z1146,Z6314,Z1146,Z1146⟩,⟨Z1974,Z7112,Z1974,Z1974⟩,⟨Z2785,(R Z7760 u122 122),Z2785,Z2785⟩⟩,⟨⟨Z544,Z5067,Z544,Z544⟩,⟨(R u89 Z1389 89),Z6740,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2184,Z7273,Z2184,Z2184⟩,Z3086⟩,⟨⟨Z719,Z5264,Z719,Z719⟩,⟨(R u32 Z1575 32),Z6894,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2351 48),Z7447,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3489⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3863,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1027,Z6046,Z1027,Z1027⟩,⟨Z1857,Z7009,Z1857,Z1857⟩,⟨Z2664,Z7616,Z2664,Z2664⟩⟩,⟨⟨(R Z350 u69 69),Z4904,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1188,Z6410,Z1188,Z1188⟩,⟨Z2014,Z7146,Z2014,Z2014⟩,⟨(R u127 Z2828 127),Z7799,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z588,Z5127,Z588,Z588⟩,⟨(R u96 Z1440 96),Z6786,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2227,Z7325,Z2227,Z2227⟩,(R Z3182 u61 61)⟩,⟨⟨Z768,Z5333,Z768,Z768⟩,⟨(R u32 Z1632 32),Z6917,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2402 48),Z7469,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3528⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z4396,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨(R (R Z1064 u17 17) u53 53),Z6130,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1900,(R Z7034 u122 122),Z1900,Z1900⟩,⟨(R u125 (R u113 Z2712 113) 125),Z7656,(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩⟩,⟨⟨Z400,Z4941,Z400,Z400⟩,⟨(R u96 Z1232 96),Z6486,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2048 48),Z7194,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2890 u128 128),(R Z7837 u122 122),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z622,Z5154,Z622,Z622⟩,⟨(R u125 Z1501 125),Z6822,(R u125 Z1501 125),(R u125 Z1501 125)⟩,⟨(R u48 Z2261 48),Z7375,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3335⟩,⟨⟨Z894,Z5535,Z894,Z894⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6939,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2461 48),Z7503,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5765,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6964,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2516 113),(R Z7554 u122 122),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z294 u69 69),Z4774,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1131,Z6246,Z1131,Z1131⟩,⟨Z1957,Z7080,Z1957,Z1957⟩,⟨Z2773,Z7734,Z2773,Z2773⟩⟩,⟨⟨(R Z507 u73 73),Z5036,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u89 Z1338 89),Z6718,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2144,Z7249,Z2144,Z2144⟩,Z3034⟩,⟨⟨Z680,Z5237,Z680,Z680⟩,⟨(R u96 Z1546 96),Z6872,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2332,Z7424,Z2332,Z2332⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z993,Z5990,Z993,Z993⟩,⟨Z1834,Z6993,Z1834,Z1834⟩,⟨(R u113 Z2615 113),Z7595,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z331,Z4831,Z331,Z331⟩,⟨Z1160,Z6330,Z1160,Z1160⟩,⟨Z1989,Z7128,Z1989,Z1989⟩,⟨(R (R (R Z2808 u51 51) u53 53) u63 63),Z7770,(R (R (R Z2808 u51 51) u53 53) u63 63),(R (R (R Z2808 u51 51) u53 53) u63 63)⟩⟩,⟨⟨Z555,Z5077,Z555,Z555⟩,⟨(R u89 Z1398 89),Z6752,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R Z2188 u122 122),(R Z7284 u122 122),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R Z3103 u128 128)⟩,⟨⟨Z724,Z5271,Z724,Z724⟩,⟨(R u96 Z1600 96),(R Z6898 u122 122),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2362 48),Z7454,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3496⟩⟩,⟨⟨⟨Z186,Z3874,Z186,Z186⟩,⟨Z1031,Z6066,Z1031,Z1031⟩,⟨Z1863,Z7014,Z1863,Z1863⟩,⟨Z2670,Z7643,Z2670,Z2670⟩⟩,⟨⟨Z377,Z4911,Z377,Z377⟩,⟨Z1193,Z6426,Z1193,Z1193⟩,⟨Z2019,Z7153,Z2019,Z2019⟩,⟨(R u127 Z2833 127),Z7806,(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨Z595,Z5138,Z595,Z595⟩,⟨(R u96 Z1450 96),Z6791,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2231,Z7335,Z2231,Z2231⟩,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z774,Z5368,Z774,Z774⟩,⟨(R u96 Z1643 96),Z6922,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2428 112),Z7474,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3572⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z4733,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨(R (R Z1091 u69 69) u81 81),Z6146,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R Z1919 u69 69),Z7048,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u113 Z2719 113),Z7661,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z405,Z4945,Z405,Z405⟩,⟨(R u96 Z1241 96),Z6546,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2064 112),Z7198,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u57 (R u49 Z2901 49) 57)⟩,⟨⟨(R u5 Z633 5),Z5173,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u125 (R u89 Z1505 89) 125),Z6827,(R u125 (R u89 Z1505 89) 125),(R u125 (R u89 Z1505 89) 125)⟩,⟨(R u112 Z2275 112),(R Z7380 u122 122),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3352⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5566,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6943 u122 122),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2472 112),Z7507,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3761,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,Z5875,Z969,Z969⟩,⟨Z1800,(R Z6968 u122 122),Z1800,Z1800⟩,⟨(R u113 Z2552 113),Z7568,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z298 u69 69),Z4780,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1138,Z6266,Z1138,Z1138⟩,⟨Z1963,Z7095,Z1963,Z1963⟩,⟨Z2777,(R Z7745 u122 122),Z2777,Z2777⟩⟩,⟨⟨Z512,Z5059,Z512,Z512⟩,⟨(R Z1359 u122 122),Z6723,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2164,Z7255,Z2164,Z2164⟩,(R u127 Z3044 127)⟩,⟨⟨Z702,Z5248,Z702,Z702⟩,⟨(R u96 Z1557 96),Z6885,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u125 Z2337 125),Z7428,(R u125 Z2337 125),(R u125 Z2337 125)⟩,Z3437⟩⟩,⟨⟨⟨Z139,Z3829,Z139,Z139⟩,⟨Z1016,Z6006,Z1016,Z1016⟩,⟨Z1847,(R Z6998 u122 122),Z1847,Z1847⟩,⟨Z2628,Z7605,Z2628,Z2628⟩⟩,⟨⟨Z335,Z4854,Z335,Z335⟩,⟨Z1175,Z6354,Z1175,Z1175⟩,⟨Z1996,Z7132,Z1996,Z1996⟩,⟨(R u127 Z2815 127),Z7778,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R Z559 u73 73),Z5092,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u89 Z1402 89),Z6767,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2205,Z7300,Z2205,Z2205⟩,(R u127 (R u125 Z3145 125) 127)⟩,⟨⟨Z738,Z5287,Z738,Z738⟩,⟨(R u96 Z1604 96),Z6904,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2376 112),(R Z7458 u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3503⟩⟩,⟨⟨⟨Z191,Z3878,Z191,Z191⟩,⟨Z1038,(R Z6090 u122 122),Z1038,Z1038⟩,⟨Z1867,Z7020,Z1867,Z1867⟩,⟨Z2674,Z7647,Z2674,Z2674⟩⟩,⟨⟨Z382,Z4923,Z382,Z382⟩,⟨Z1198,Z6458,Z1198,Z1198⟩,⟨Z2024,(R Z7160 u122 122),Z2024,Z2024⟩,⟨Z2864,(R Z7815 u122 122),Z2864,Z2864⟩⟩,⟨⟨Z612,Z5143,Z612,Z612⟩,⟨(R u96 Z1457 96),Z6806,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2237,Z7341,Z2237,Z2237⟩,(R u127 (R u125 Z3252 125) 127)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5377,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1648 96),(R Z6929 u122 122),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),(R Z7480 u122 122),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3614⟩⟩,⟨⟨⟨(R u5 Z256 5),Z4741,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨Z1101,Z6174,Z1101,Z1101⟩,⟨Z1924,Z7061,Z1924,Z1924⟩,⟨(R u113 Z2726 113),Z7667,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z475,Z4972,Z475,Z475⟩,⟨(R u96 Z1247 96),Z6570,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2071 112),Z7213,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u57 Z2950 57)⟩,⟨⟨Z654,Z5194,Z654,Z654⟩,⟨(R u125 (R u89 Z1511 89) 125),Z6849,(R u125 (R u89 Z1511 89) 125),(R u125 (R u89 Z1511 89) 125)⟩,⟨(R u112 Z2285 112),(R Z7395 u122 122),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3395⟩,⟨⟨Z923,Z5618,Z923,Z923⟩,⟨Z1750,Z6949,Z1750,Z1750⟩,⟨(R u112 Z2477 112),Z7524,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3793,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z980,Z5954,Z980,Z980⟩,⟨Z1813,Z6974,Z1813,Z1813⟩,⟨(R Z2574 u122 122),Z7572,(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨(R u5 Z304 5),Z4791,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨Z1142,Z6294,Z1142,Z1142⟩,⟨Z1970,Z7105,Z1970,Z1970⟩,⟨Z2781,Z7750,Z2781,Z2781⟩⟩,⟨⟨Z531,Z5063,Z531,Z531⟩,⟨Z1380,(R Z6728 u122 122),Z1380,Z1380⟩,⟨Z2171,Z7266,Z2171,Z2171⟩,Z3054⟩,⟨⟨Z714,Z5260,Z714,Z714⟩,⟨(R u96 Z1561 96),Z6889,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u125 Z2341 125),Z7432,(R u125 Z2341 125),(R u125 Z2341 125)⟩,Z3455⟩⟩,⟨⟨⟨Z160,Z3854,Z160,Z160⟩,⟨Z1021,Z6030,Z1021,Z1021⟩,⟨Z1852,Z7004,Z1852,Z1852⟩,⟨(R (R Z2651 u50 50) u51 51),Z7612,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z346,Z4862,Z346,Z346⟩,⟨Z1181,Z6374,Z1181,Z1181⟩,⟨Z2006,Z7137,Z2006,Z2006⟩,⟨(R u127 Z2821 127),(R Z7788 u122 122),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R Z564 u73 73),Z5105,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u32 Z1425 32),Z6781,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2223,Z7312,Z2223,Z2223⟩,Z3158⟩,⟨⟨Z761,Z5303,Z761,Z761⟩,⟨(R u127 (R u96 Z1608 96) 127),Z6910,(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u112 Z2386 112),Z7464,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3512⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z4148,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1042,Z6110,Z1042,Z1042⟩,⟨Z1871,Z7025,Z1871,Z1871⟩,⟨Z2678,Z7652,Z2678,Z2678⟩⟩,⟨⟨Z389,Z4930,Z389,Z389⟩,⟨(R u32 Z1215 32),Z6470,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2028,Z7165,Z2028,Z2028⟩,⟨Z2869,Z7823,Z2869,Z2869⟩⟩,⟨⟨Z617,Z5148,Z617,Z617⟩,⟨(R (R Z1488 u25 25) u61 61),Z6816,(R (R Z1488 u25 25) u61 61),(R (R Z1488 u25 25) u61 61)⟩,⟨Z2241,Z7362,Z2241,Z2241⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5459,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1653 96),Z6934,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2436 112),(R Z7486 u122 122),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3618⟩⟩,⟨⟨⟨Z267,Z4751,Z267,Z267⟩,⟨Z1119,Z6194,Z1119,Z1119⟩,⟨Z1943,Z7069,Z1943,Z1943⟩,⟨Z2750,Z7671,Z2750,Z2750⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5014,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),(R Z6590 u122 122),(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2083,Z7228,Z2083,Z2083⟩,Z2962⟩,⟨⟨(R Z667 u73 73),Z5203,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1522 32),Z6858,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,(R Z7408 u122 122),Z2295,Z2295⟩,Z3413⟩,⟨⟨(R Z930 u81 81),Z5720,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1759,Z6953,Z1759,Z1759⟩,⟨(R u112 Z2483 112),Z7539,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3697,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,Z5744,Z936,Z936⟩,⟨Z1765,Z6961,Z1765,Z1765⟩,⟨(R u113 Z2509 113),Z7548,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z291,Z4763,Z291,Z291⟩,⟨Z1127,Z6234,Z1127,Z1127⟩,⟨Z1954,Z7076,Z1954,Z1954⟩,⟨Z2769,(R Z7682 u122 122),Z2769,Z2769⟩⟩,⟨⟨Z503,Z5019,Z503,Z503⟩,⟨Z1327,Z6715,Z1327,Z1327⟩,⟨(R (R Z2134 u73 73) u121 121),Z7234,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,(R u57 Z3015 57)⟩,⟨⟨Z677,Z5228,Z677,Z677⟩,⟨(R u32 Z1533 32),Z6865,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2328,Z7419,Z2328,Z2328⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z988 u81 81),Z5974,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1821,(R Z6979 u122 122),Z1821,Z1821⟩,⟨(R u113 Z2612 113),Z7589,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u5 Z315 5),Z4818,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨Z1147,Z6318,Z1147,Z1147⟩,⟨Z1975,Z7114,Z1975,Z1975⟩,⟨Z2786,Z7761,Z2786,Z2786⟩⟩,⟨⟨Z546,Z5068,Z546,Z546⟩,⟨(R u89 Z1390 89),Z6741,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R Z2185 u122 122),(R Z7275 u122 122),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z720,Z5265,Z720,Z720⟩,⟨(R u32 Z1578 32),Z6895,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2352 48),(R Z7450 u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3491⟩⟩,⟨⟨⟨Z173,Z3864,Z173,Z173⟩,⟨Z1028,Z6050,Z1028,Z1028⟩,⟨Z1858,Z7010,Z1858,Z1858⟩,⟨Z2666,(R Z7620 u122 122),Z2666,Z2666⟩⟩,⟨⟨(R Z352 u69 69),Z4905,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1189,Z6414,Z1189,Z1189⟩,⟨Z2015,(R Z7149 u122 122),Z2015,Z2015⟩,⟨(R u127 Z2830 127),(R Z7800 u122 122),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z590,Z5128,Z590,Z590⟩,⟨(R u96 Z1444 96),Z6787,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2228,Z7330,Z2228,Z2228⟩,Z3184⟩,⟨⟨Z771,Z5342,Z771,Z771⟩,⟨(R u32 Z1633 32),Z6918,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2403 48),Z7470,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3531⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z4528,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1070,Z6134,Z1070,Z1070⟩,⟨Z1905,Z7038,Z1905,Z1905⟩,⟨(R u113 Z2713 113),(R Z7657 u122 122),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z401,Z4942,Z401,Z401⟩,⟨(R u96 Z1235 96),Z6534,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2050 48),Z7195,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z2891 u128 128)⟩,⟨⟨(R u5 Z627 5),Z5158,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u125 Z1502 125),Z6823,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u112 Z2269 112),Z7377,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3337⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5537,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6940,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2462 48),Z7504,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5774,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6965,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7555,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨(R Z295 u69 69),Z4776,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1133,Z6254,Z1133,Z1133⟩,⟨Z1959,Z7087,Z1959,Z1959⟩,⟨Z2774,(R Z7738 u122 122),Z2774,Z2774⟩⟩,⟨⟨(R Z508 u73 73),Z5042,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u89 Z1339 89),Z6719,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2145,Z7250,Z2145,Z2145⟩,Z3035⟩,⟨⟨Z692,Z5240,Z692,Z692⟩,⟨(R u96 Z1547 96),(R Z6875 u122 122),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u125 Z2333 125),Z7425,(R u125 Z2333 125),(R u125 Z2333 125)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3824,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z999,Z5994,Z999,Z999⟩,⟨Z1844,Z6994,Z1844,Z1844⟩,⟨(R u113 Z2616 113),Z7597,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z332,Z4839,Z332,Z332⟩,⟨Z1161,Z6334,Z1161,Z1161⟩,⟨Z1990,Z7129,Z1990,Z1990⟩,⟨(R (R (R Z2809 u51 51) u53 53) u63 63),Z7774,(R (R (R Z2809 u51 51) u53 53) u63 63),(R (R (R Z2809 u51 51) u53 53) u63 63)⟩⟩,⟨⟨Z556,Z5078,Z556,Z556⟩,⟨(R u89 Z1399 89),Z6756,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2189,(R Z7290 u122 122),Z2189,Z2189⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z735,Z5272,Z735,Z735⟩,⟨(R u96 Z1601 96),Z6899,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2363 48),Z7455,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3498⟩⟩,⟨⟨⟨Z188,Z3875,Z188,Z188⟩,⟨Z1034,Z6070,Z1034,Z1034⟩,⟨Z1864,Z7016,Z1864,Z1864⟩,⟨Z2671,Z7644,Z2671,Z2671⟩⟩,⟨⟨Z378,Z4915,Z378,Z378⟩,⟨Z1195,(R Z6438 u122 122),Z1195,Z1195⟩,⟨Z2020,(R Z7155 u122 122),Z2020,Z2020⟩,⟨Z2836,(R Z7809 u122 122),Z2836,Z2836⟩⟩,⟨⟨Z599,Z5139,Z599,Z599⟩,⟨(R u96 Z1451 96),Z6794,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2233,Z7336,Z2233,Z2233⟩,(R u127 (R u125 Z3248 125) 127)⟩,⟨⟨Z775,Z5374,Z775,Z775⟩,⟨(R u96 Z1644 96),Z6924,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2429 112),(R Z7476 u122 122),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3578⟩⟩,⟨⟨⟨Z247,Z4734,Z247,Z247⟩,⟨(R (R Z1093 u69 69) u81 81),(R Z6158 u122 122),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R Z1920 u69 69),(R Z7050 u122 122),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u113 Z2720 113),Z7662,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z459,Z4946,Z459,Z459⟩,⟨(R u96 Z1242 96),Z6554,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2065 112),(R Z7199 u122 122),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u57 (R u49 Z2907 49) 57)⟩,⟨⟨Z634,Z5183,Z634,Z634⟩,⟨(R u125 Z1508 125),Z6840,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u112 Z2279 112),Z7381,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3357⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5577,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6944,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2473 112),Z7508,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3762,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z970,Z5879,Z970,Z970⟩,⟨Z1808,Z6969,Z1808,Z1808⟩,⟨(R u113 Z2554 113),Z7569,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,Z4785,Z300,Z300⟩,⟨Z1139,Z6278,Z1139,Z1139⟩,⟨Z1966,Z7099,Z1966,Z1966⟩,⟨Z2778,Z7746,Z2778,Z2778⟩⟩,⟨⟨Z518,Z5060,Z518,Z518⟩,⟨Z1360,Z6724,Z1360,Z1360⟩,⟨Z2166,Z7257,Z2166,Z2166⟩,Z3045⟩,⟨⟨Z703,Z5253,Z703,Z703⟩,⟨(R u96 Z1558 96),Z6886,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u125 Z2338 125),Z7429,(R u125 Z2338 125),(R u125 Z2338 125)⟩,Z3439⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨Z1017,Z6014,Z1017,Z1017⟩,⟨Z1848,Z6999,Z1848,Z1848⟩,⟨Z2645,Z7607,Z2645,Z2645⟩⟩,⟨⟨Z336,Z4859,Z336,Z336⟩,⟨Z1177,Z6362,Z1177,Z1177⟩,⟨Z1997,Z7133,Z1997,Z1997⟩,⟨Z2817,(R Z7779 u122 122),Z2817,Z2817⟩⟩,⟨⟨(R Z560 u73 73),Z5097,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨Z1406,Z6771,Z1406,Z1406⟩,⟨Z2209,Z7302,Z2209,Z2209⟩,(R u127 (R u125 Z3146 125) 127)⟩,⟨⟨Z739,Z5292,Z739,Z739⟩,⟨(R u127 (R u96 Z1605 96) 127),Z6905,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u112 Z2377 112),Z7461,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3505⟩⟩,⟨⟨⟨Z192,Z3879,Z192,Z192⟩,⟨Z1039,Z6094,Z1039,Z1039⟩,⟨Z1868,Z7022,Z1868,Z1868⟩,⟨Z2675,Z7648,Z2675,Z2675⟩⟩,⟨⟨Z383,Z4926,Z383,Z383⟩,⟨Z1199,Z6462,Z1199,Z1199⟩,⟨Z2025,Z7161,Z2025,Z2025⟩,⟨Z2865,Z7819,Z2865,Z2865⟩⟩,⟨⟨Z613,Z5144,Z613,Z613⟩,⟨(R u96 Z1458 96),Z6810,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2238,Z7354,Z2238,Z2238⟩,(R (R u127 Z3262 127) u128 128)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5409,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1649 96),Z6930,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u127 (R u112 Z2433 112) 127),Z7481,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3615⟩⟩,⟨⟨⟨Z261,Z4743,Z261,Z261⟩,⟨Z1102,Z6178,Z1102,Z1102⟩,⟨Z1930,Z7063,Z1930,Z1930⟩,⟨Z2734,Z7668,Z2734,Z2734⟩⟩,⟨⟨Z478,Z4981,Z478,Z478⟩,⟨Z1250,Z6574,Z1250,Z1250⟩,⟨(R u112 Z2073 112),Z7217,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u57 Z2956 57)⟩,⟨⟨Z660,Z5197,Z660,Z660⟩,⟨(R u125 Z1512 125),(R Z6853 u122 122),(R u125 Z1512 125),(R u125 Z1512 125)⟩,⟨(R u112 Z2286 112),Z7399,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3397⟩,⟨⟨Z926,Z5658,Z926,Z926⟩,⟨Z1756,Z6950,Z1756,Z1756⟩,⟨(R u112 Z2478 112),(R Z7528 u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨Z87,Z3794,Z87,Z87⟩,⟨(R Z983 u81 81),Z5958,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1814,Z6975,Z1814,Z1814⟩,⟨(R u113 Z2602 113),Z7573,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z308,Z4792,Z308,Z308⟩,⟨Z1143,Z6298,Z1143,Z1143⟩,⟨Z1971,Z7108,Z1971,Z1971⟩,⟨Z2782,(R Z7751 u122 122),Z2782,Z2782⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5064,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1381 u25 25),Z6729,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2177,(R Z7269 u122 122),Z2177,Z2177⟩,Z3075⟩,⟨⟨Z715,Z5261,Z715,Z715⟩,⟨Z1570,Z6891,Z1570,Z1570⟩,⟨Z2343,Z7444,Z2343,Z2343⟩,Z3456⟩⟩,⟨⟨⟨Z161,Z3859,Z161,Z161⟩,⟨Z1022,Z6034,Z1022,Z1022⟩,⟨Z1853,Z7005,Z1853,Z1853⟩,⟨(R (R Z2652 u50 50) u51 51),Z7613,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z347 u69 69),Z4863,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1184,Z6378,Z1184,Z1184⟩,⟨Z2007,Z7138,Z2007,Z2007⟩,⟨(R u127 Z2822 127),(R Z7794 u122 122),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z565,Z5110,Z565,Z565⟩,⟨(R u32 Z1430 32),Z6783,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2224,Z7318,Z2224,Z2224⟩,Z3175⟩,⟨⟨Z763,Z5304,Z763,Z763⟩,⟨(R u32 Z1627 32),Z6912,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2387 112),(R Z7465 u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3514⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z4212,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨Z1044,Z6114,Z1044,Z1044⟩,⟨(R u5 Z1880 5),(R Z7028 u122 122),(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨Z2679,Z7653,Z2679,Z2679⟩⟩,⟨⟨Z391,Z4932,Z391,Z391⟩,⟨(R u32 Z1218 32),Z6474,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2029,(R Z7170 u122 122),Z2029,Z2029⟩,⟨Z2870,(R Z7824 u122 122),Z2870,Z2870⟩⟩,⟨⟨Z618,Z5150,Z618,Z618⟩,⟨(R u89 Z1497 89),Z6819,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2249 48),Z7370,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3320⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5464,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1655 96),Z6936,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u127 (R u112 Z2437 112) 127),Z7493,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3619⟩⟩,⟨⟨⟨Z285,Z4752,Z285,Z285⟩,⟨Z1121,Z6198,Z1121,Z1121⟩,⟨Z1948,Z7070,Z1948,Z1948⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7675 u122 122),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z497,Z5015,Z497,Z497⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6594,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u57 Z2086 57),Z7229,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2965⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5211,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1523 32),Z6859,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2308,Z7411,Z2308,Z2308⟩,Z3417⟩,⟨⟨(R Z931 u81 81),Z5727,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1760,Z6954,Z1760,Z1760⟩,⟨(R u112 Z2485 112),(R Z7543 u122 122),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3699,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R (R Z957 u3 3) u17 17),Z5745,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6962,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2511 113),(R Z7549 u122 122),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z292,Z4768,Z292,Z292⟩,⟨Z1128,Z6238,Z1128,Z1128⟩,⟨Z1955,Z7077,Z1955,Z1955⟩,⟨Z2770,(R Z7685 u122 122),Z2770,Z2770⟩⟩,⟨⟨Z504,Z5022,Z504,Z504⟩,⟨(R u89 Z1335 89),Z6716,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z7235 u122 122),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,(R u127 Z3031 127)⟩,⟨⟨Z678,Z5230,Z678,Z678⟩,⟨(R u32 Z1534 32),(R Z6866 u122 122),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u125 Z2329 125),(R Z7420 u122 122),(R u125 Z2329 125),(R u125 Z2329 125)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3820,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z989,Z5978,Z989,Z989⟩,⟨Z1822,Z6980,Z1822,Z1822⟩,⟨(R u113 Z2613 113),Z7590,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u5 Z316 5),Z4819,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨Z1148,Z6322,Z1148,Z1148⟩,⟨Z1976,(R Z7115 u122 122),Z1976,Z1976⟩,⟨Z2787,(R Z7766 u122 122),Z2787,Z2787⟩⟩,⟨⟨Z547,Z5069,Z547,Z547⟩,⟨Z1396,(R Z6745 u122 122),Z1396,Z1396⟩,⟨(R Z2186 u122 122),Z7276,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z721,Z5266,Z721,Z721⟩,⟨(R u32 Z1580 32),Z6896,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2360 48),Z7451,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3493⟩⟩,⟨⟨⟨Z179,Z3866,Z179,Z179⟩,⟨Z1029,Z6054,Z1029,Z1029⟩,⟨Z1859,Z7011,Z1859,Z1859⟩,⟨Z2668,(R Z7624 u122 122),Z2668,Z2668⟩⟩,⟨⟨Z353,Z4909,Z353,Z353⟩,⟨Z1190,Z6418,Z1190,Z1190⟩,⟨Z2016,Z7150,Z2016,Z2016⟩,⟨(R u127 Z2831 127),Z7801,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z591,Z5132,Z591,Z591⟩,⟨(R u96 Z1445 96),Z6788,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2229,Z7333,Z2229,Z2229⟩,(R u125 Z3192 125)⟩,⟨⟨Z772,Z5353,Z772,Z772⟩,⟨(R u32 Z1636 32),Z6919,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2405 48),(R Z7471 u122 122),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3533⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z4536,(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨Z1083,Z6138,Z1083,Z1083⟩,⟨Z1911,Z7044,Z1911,Z1911⟩,⟨(R u113 Z2714 113),Z7658,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z403,Z4943,Z403,Z403⟩,⟨(R u96 Z1236 96),Z6538,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2058 112),Z7196,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z2892 u128 128)⟩,⟨⟨Z628,Z5160,Z628,Z628⟩,⟨(R u89 Z1503 89),Z6825,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2273 112),Z7378,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3339⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5543,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6941,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2466 48),Z7505,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5798,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1796,Z6966,Z1796,Z1796⟩,⟨(R u113 Z2549 113),(R Z7558 u122 122),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z296 u69 69),Z4778,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1134,Z6258,Z1134,Z1134⟩,⟨Z1960,Z7088,Z1960,Z1960⟩,⟨Z2775,Z7741,Z2775,Z2775⟩⟩,⟨⟨(R Z509 u73 73),Z5057,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u89 Z1341 89),Z6721,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2146,Z7252,Z2146,Z2146⟩,(R u127 Z3042 127)⟩,⟨⟨Z693,Z5242,Z693,Z693⟩,⟨(R u96 Z1548 96),Z6879,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2334,Z7426,Z2334,Z2334⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3827,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1005,Z5998,Z1005,Z1005⟩,⟨Z1845,Z6995,Z1845,Z1845⟩,⟨(R u113 Z2617 113),Z7598,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z333,Z4843,Z333,Z333⟩,⟨Z1164,(R Z6338 u122 122),Z1164,Z1164⟩,⟨Z1992,Z7130,Z1992,Z1992⟩,⟨(R (R Z2810 u51 51) u53 53),Z7776,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z557,Z5081,Z557,Z557⟩,⟨(R u89 Z1400 89),(R Z6761 u122 122),(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2203,Z7295,Z2203,Z2203⟩,(R u127 (R u125 Z3135 125) 127)⟩,⟨⟨Z736,Z5274,Z736,Z736⟩,⟨(R u127 (R u96 Z1602 96) 127),Z6902,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u48 Z2364 48),Z7456,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3500⟩⟩,⟨⟨⟨Z189,Z3876,Z189,Z189⟩,⟨Z1036,Z6074,Z1036,Z1036⟩,⟨Z1865,Z7017,Z1865,Z1865⟩,⟨Z2672,Z7645,Z2672,Z2672⟩⟩,⟨⟨Z379,Z4916,Z379,Z379⟩,⟨Z1196,Z6442,Z1196,Z1196⟩,⟨Z2021,Z7156,Z2021,Z2021⟩,⟨Z2840,(R Z7812 u122 122),Z2840,Z2840⟩⟩,⟨⟨Z605,Z5140,Z605,Z605⟩,⟨(R u96 Z1452 96),Z6799,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2235,Z7337,Z2235,Z2235⟩,(R u127 (R u125 Z3250 125) 127)⟩,⟨⟨Z777,Z5375,Z777,Z777⟩,⟨(R u96 Z1645 96),Z6925,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z7477,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3589⟩⟩,⟨⟨⟨(R u5 Z249 5),Z4737,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R (R Z1094 u69 69) u81 81),Z6162,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R Z1922 u69 69),Z7053,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u125 (R u113 Z2724 113) 125),(R Z7664 u122 122),(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩⟩,⟨⟨Z471,Z4969,Z471,Z471⟩,⟨(R u96 Z1244 96),(R Z6558 u122 122),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2067 112),Z7203,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u5 Z638 5),Z5184,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u89 Z1509 89),Z6841,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2280 112),(R Z7385 u122 122),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3359⟩,⟨⟨Z920,Z5603,Z920,Z920⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6946,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2474 112),(R Z7509 u122 122),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z971,Z5883,Z971,Z971⟩,⟨Z1809,Z6972,Z1809,Z1809⟩,⟨(R u113 Z2555 113),Z7570,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u5 Z302 5),Z4789,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨Z1140,(R Z6282 u122 122),Z1140,Z1140⟩,⟨Z1968,Z7100,Z1968,Z1968⟩,⟨Z2779,Z7748,Z2779,Z2779⟩⟩,⟨⟨Z519,Z5061,Z519,Z519⟩,⟨Z1368,Z6725,Z1368,Z1368⟩,⟨Z2167,Z7263,Z2167,Z2167⟩,(R Z3049 u121 121)⟩,⟨⟨Z705,Z5258,Z705,Z705⟩,⟨(R u96 Z1559 96),Z6887,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2339,Z7430,Z2339,Z2339⟩,Z3452⟩⟩,⟨⟨⟨Z158,Z3831,Z158,Z158⟩,⟨Z1018,(R Z6018 u122 122),Z1018,Z1018⟩,⟨Z1850,Z7002,Z1850,Z1850⟩,⟨Z2646,(R Z7609 u122 122),Z2646,Z2646⟩⟩,⟨⟨Z343,Z4860,Z343,Z343⟩,⟨Z1178,Z6366,Z1178,Z1178⟩,⟨Z2002,(R Z7134 u122 122),Z2002,Z2002⟩,⟨(R u127 Z2818 127),Z7780,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R Z561 u73 73),Z5100,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1411,Z6772,Z1411,Z1411⟩,⟨Z2217,Z7305,Z2217,Z2217⟩,(R u127 (R u125 Z3147 125) 127)⟩,⟨⟨Z740,Z5293,Z740,Z740⟩,⟨(R u96 Z1606 96),Z6907,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2378 112),Z7462,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3506⟩⟩,⟨⟨⟨Z193,Z3881,Z193,Z193⟩,⟨Z1040,Z6102,Z1040,Z1040⟩,⟨Z1869,Z7023,Z1869,Z1869⟩,⟨Z2676,(R Z7649 u122 122),Z2676,Z2676⟩⟩,⟨⟨Z385,Z4927,Z385,Z385⟩,⟨Z1200,Z6463,Z1200,Z1200⟩,⟨Z2026,Z7163,Z2026,Z2026⟩,⟨Z2866,(R Z7820 u122 122),Z2866,Z2866⟩⟩,⟨⟨Z614,Z5145,Z614,Z614⟩,⟨Z1466,Z6811,Z1466,Z1466⟩,⟨Z2239,Z7355,Z2239,Z2239⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5410,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1650 96),Z6932,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2434 112),(R Z7483 u122 122),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3616⟩⟩,⟨⟨⟨Z262,Z4744,Z262,Z262⟩,⟨Z1105,Z6182,Z1105,Z1105⟩,⟨Z1931,(R Z7065 u122 122),Z1931,Z1931⟩,⟨Z2748,Z7669,Z2748,Z2748⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4992,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u89 Z1281 89),Z6578,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2074 112),Z7220,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2958⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5198,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1520 32),Z6856,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),Z7403,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3399⟩,⟨⟨Z927,Z5666,Z927,Z927⟩,⟨Z1757,Z6951,Z1757,Z1757⟩,⟨(R u112 Z2480 112),Z7529,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3795,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z984 u81 81),Z5962,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1815,Z6976,Z1815,Z1815⟩,⟨(R u113 Z2603 113),Z7574,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z309,Z4794,Z309,Z309⟩,⟨Z1144,Z6302,Z1144,Z1144⟩,⟨Z1972,Z7110,Z1972,Z1972⟩,⟨Z2783,Z7752,Z2783,Z2783⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5065,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1383 u25 25),Z6733,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2180,Z7270,Z2180,Z2180⟩,Z3077⟩,⟨⟨Z716,Z5262,Z716,Z716⟩,⟨(R u32 Z1573 32),Z6892,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2349 48),Z7445,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3465⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3860,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1023,Z6038,Z1023,Z1023⟩,⟨Z1854,(R Z7006 u122 122),Z1854,Z1854⟩,⟨Z2660,Z7614,Z2660,Z2660⟩⟩,⟨⟨(R Z348 u69 69),Z4865,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1186,Z6386,Z1186,Z1186⟩,⟨Z2009,(R Z7142 u122 122),Z2009,Z2009⟩,⟨Z2823,Z7797,Z2823,Z2823⟩⟩,⟨⟨Z567,Z5116,Z567,Z567⟩,⟨(R u32 Z1431 32),Z6784,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2225,Z7320,Z2225,Z2225⟩,(R Z3180 u61 61)⟩,⟨⟨Z764,Z5305,Z764,Z764⟩,⟨(R u32 Z1628 32),(R Z6914 u122 122),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2389 112),Z7466,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3521⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z4236,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u5 Z1045 5),Z6118,(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨(R (R Z1892 u33 33) u53 53),Z7029,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2680,Z7654,Z2680,Z2680⟩⟩,⟨⟨Z392,Z4938,Z392,Z392⟩,⟨(R u32 Z1221 32),(R Z6481 u122 122),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),Z7180,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2873,(R Z7827 u122 122),Z2873,Z2873⟩⟩,⟨⟨(R u5 Z620 5),Z5151,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u89 Z1498 89),Z6820,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2255 48),Z7371,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3328⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5488,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6937,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u48 Z2456 48),Z7494,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3620⟩⟩,⟨⟨⟨Z286,Z4757,Z286,Z286⟩,⟨Z1122,Z6202,Z1122,Z1122⟩,⟨Z1950,Z7073,Z1950,Z1950⟩,⟨Z2763,Z7676,Z2763,Z2763⟩⟩,⟨⟨Z498,Z5016,Z498,Z498⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6602,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7230,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z2999⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5217,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1530 32),(R Z6860 u122 122),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2310,Z7413,Z2310,Z2310⟩,Z3418⟩,⟨⟨(R Z932 u81 81),Z5732,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1761,(R Z6956 u122 122),Z1761,Z1761⟩,⟨(R (R u112 Z2487 112) u128 128),Z7544,(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30440 ok30440)
