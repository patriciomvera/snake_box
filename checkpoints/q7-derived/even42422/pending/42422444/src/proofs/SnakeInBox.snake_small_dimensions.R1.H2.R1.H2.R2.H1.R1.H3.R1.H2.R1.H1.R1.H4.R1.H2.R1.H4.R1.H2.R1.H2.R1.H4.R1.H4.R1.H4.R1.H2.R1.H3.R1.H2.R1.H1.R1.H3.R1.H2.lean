import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s32199 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3162419) (lf 7453250300183650320406) (lf 1204363)) (node (lf 96218878664843) (lf 9371648634557661675544) (lf 96218878664843) (lf 96218878664843)) (node (lf 1035941177416278210) (lf 9372062982216054931510) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 9445732885817342951584) (lf 108856349327393) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 43433863667727) (lf 3539313) (lf 1071950177185071146) (lf 43433863667727)) (node (lf 3288719401) (lf 7895918118056491204636) (lf 3288719401) (lf 3288719401)) (node (lf 131406606491847) (lf 9372062999808240975958) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203773255855) (lf 1157555960211685458) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1237015) (lf 900827138461597726) (lf 134154512400466) (lf 1237015)) (node (lf 135801968418967) (lf 7895981169550786134046) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098997070630109332) (lf 88520216051726) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 140204310192311) (lf 7748524298456525225992) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10537312397) (lf 6862891436130552741904) (lf 10537312397) (lf 10537312397)) (node (lf 12684992669) (lf 9298086850338686091310) (lf 12684992669) (lf 12684992669)) (node (lf 6241869909) (lf 1107974029086474262) (lf 6241869909) (lf 6241869909)) (node (lf 140204310388927) (lf 9076599803072016171022) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 40133852274697) (lf 3473729) (lf 111060741341206) (lf 40133852274697)) (node (lf 11068532865974057410572) (lf 7527046284777389129752) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 50033081294923) (lf 8855419042361449857082) (lf 50033081294923) (lf 50033081294923)) (node (lf 15503777959) (lf 134148203773985) (lf 15503777959) (lf 15503777959))) (node (node (lf 9346855575561) (lf 3391869) (lf 9002920932959310135346) (lf 9346855575561)) (node (lf 11879653521) (lf 7895990175650529263644) (lf 11879653521) (lf 11879653521)) (node (lf 5436416017) (lf 909815644542287880) (lf 5436416017) (lf 5436416017)) (node (lf 1153054011731607728) (lf 1157555961956515948) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 118209782145171) (lf 1144021519816441908) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120639541) (lf 7527109338470707314718) (lf 8120639541) (lf 8120639541)) (node (lf 118211661586583) (lf 1098966829294845966) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315055288) (lf 9002686724887965515788) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14966579343) (lf 7895918111459421437968) (lf 14966579343) (lf 14966579343)) (node (lf 12819325087) (lf 7379517383576880857140) (lf 12819325087) (lf 12819325087)) (node (lf 16980353229) (lf 1157536166049300518) (lf 16980353229) (lf 16980353229)) (node (lf 3449251) (lf 9002920913168100835342) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13624270987) (lf 3490125) (lf 9076563787469136674854) (lf 13624270987)) (node (lf 130304812884109) (lf 9297978751853001097240) (lf 130304812884109) (lf 130304812884109)) (node (lf 42336231399437) (lf 8043735291414593568844) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194605) (lf 1157554859894734918) (lf 7584194605) (lf 7584194605))) (node (node (lf 7674638256168252850316) (lf 878296495001272336) (lf 1062964968028782660) (lf 7674638256168252850316)) (node (lf 1089973376620322962) (lf 9371765730346996776988) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 185823505580115) (lf 1157516373094875148) (lf 185823505580115) (lf 185823505580115)) (node (lf 68727597867061) (lf 7305550239107557474312) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6789122479188201341064) (lf 1144026468625399884) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11585104751533025091626) (lf 9372080988917983051816) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 5973385289) (lf 909815645347594260) (lf 5973385289) (lf 5973385289)) (node (lf 9372081034555501134042) (lf 134149814779916) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1409192) (lf 7379508356586416799760) (lf 1409192) (lf 1409192)) (node (lf 401441) (lf 7896161325630509187124) (lf 401441) (lf 401441)) (node (lf 14967070879) (lf 801734202965245994) (lf 14967070879) (lf 14967070879)) (node (lf 3473689) (lf 7453232284685629177876) (lf 3473689) (lf 3473689)))) (node (node (node (lf 95118293082253) (lf 3375457) (lf 9002920926362240368678) (lf 95118293082253)) (node (lf 96218744414351) (lf 8043744270026546003992) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132620) (lf 9371927887421373104206) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413930401964) (lf 1157554860163170378) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 46732801155093) (lf 954870333587488792) (lf 129755660517446) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 8043699236229295472668) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327672045637) (lf 1098966829160628236) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135043461982617780) (lf 91268592222216) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 14698143883) (lf 1144046259834699888) (lf 14698143883) (lf 14698143883)) (node (lf 1548349) (lf 9371756733043346669614) (lf 1548349) (lf 1548349)) (node (lf 1794139) (lf 1157522970835828758) (lf 1794139) (lf 1794139)) (node (lf 139104664527037) (lf 9224119712466432475150) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10920724719606218145800) (lf 9372026932528314974224) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 2105505) (lf 9371864823832450269238) (lf 2105505) (lf 2105505)) (node (lf 663585) (lf 1157562554597195818) (lf 663585) (lf 663585)) (node (lf 3326247) (lf 115458653700116) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 122889) (lf 3309875) (lf 8781415873493153955862) (lf 122889)) (node (lf 129204227498123) (lf 6862900447727854010392) (lf 129204227498123) (lf 129204227498123)) (node (lf 44535120453701) (lf 9371864826031473524794) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990891) (lf 111061479538756) (lf 1990891) (lf 1990891))) (node (node (lf 96217938927759) (lf 3408249) (lf 115460130095146) (lf 96217938927759)) (node (lf 3288702993) (lf 9297870667660967264284) (lf 3288702993) (lf 3288702993)) (node (lf 8191291231262545068174) (lf 9372063002007264231514) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762365821102) (lf 1157560358258262098) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 3691192343) (lf 963877533244899358) (lf 137454792163436) (lf 3691192343)) (node (lf 135801968320663) (lf 7600842271570151194654) (lf 135801968320663) (lf 135801968320663)) (node (lf 65427317907539) (lf 1157533965415399438) (lf 65427317907539) (lf 65427317907539)) (node (lf 9372063017957968232630) (lf 115457848393736) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 14832345229) (lf 7895909104260166680592) (lf 14832345229) (lf 14832345229)) (node (lf 4228341815) (lf 9371900848231422787630) (lf 4228341815) (lf 4228341815)) (node (lf 6241820749) (lf 1157562553255018518) (lf 6241820749) (lf 6241820749)) (node (lf 2105473) (lf 945833992576860174) (lf 2105473) (lf 2105473)))) (node (node (node (lf 110512261177481) (lf 3342661) (lf 129752439291926) (lf 110512261177481)) (node (lf 12684992683) (lf 6715425574329711493144) (lf 12684992683) (lf 12684992683)) (node (lf 120410416455883) (lf 7822347338732888768584) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726091) (lf 135250735710276) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361898505) (lf 3506557) (lf 134152364916786) (lf 44531361898505)) (node (lf 32439284441139) (lf 6862999529118679597084) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948559) (lf 1071945231127920648) (lf 16174948559) (lf 16174948559)) (node (lf 16443662547) (lf 1157562559026380908) (lf 16443662547) (lf 16443662547))) (node (node (lf 963870386017198226) (lf 954870335869190202) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12416639145) (lf 7600977379558972555294) (lf 12416639145) (lf 12416639145)) (node (lf 135804116066455) (lf 1125977980355747854) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827377979451) (lf 7305712370893166362636) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8191210140627843072142) (lf 9371702673355143708688) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325175) (lf 9371765743541136310324) (lf 17114325175) (lf 17114325175)) (node (lf 6376087639) (lf 11141390374) (lf 6376087639) (lf 6376087639)) (node (lf 3383707) (lf 134149948997646) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155085) (lf 3195219) (lf 945847186716393510) (lf 1155085)) (node (lf 25841409253391) (lf 9298059816646293913624) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947084) (lf 9371909871923351961676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501005) (lf 1098987171535028294) (lf 8389501005) (lf 8389501005))) (node (node (lf 1220755) (lf 918841536031588368) (lf 15972810820) (lf 1220755)) (node (lf 12416622771) (lf 7822257242551085383708) (lf 12416622771) (lf 12416622771)) (node (lf 118211795902611) (lf 88520081833996) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727329169461) (lf 9224011622776840503304) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671595667) (lf 1135020368882270286) (lf 10671595667) (lf 10671595667)) (node (lf 12685107371) (lf 7822230229749414133804) (lf 12685107371) (lf 12685107371)) (node (lf 8120901657) (lf 17248190484) (lf 8120901657) (lf 8120901657)) (node (lf 9298289549712696230074) (lf 7305586271203111387150) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 30239724216359) (lf 7896026197850478526480) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564849) (lf 9298122882434240004148) (lf 1564849) (lf 1564849)) (node (lf 17114587343) (lf 891806195512819754) (lf 17114587343) (lf 17114587343)) (node (lf 3391773) (lf 765693305077186580) (lf 3391773) (lf 3391773)))) (node (node (node (lf 774704907479523466) (lf 3514795) (lf 9002956955159259398182) (lf 774704907479523466)) (node (lf 131403384971407) (lf 9371927857734559154200) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197556295) (lf 9372062995410194464846) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826572574767) (lf 1107996569813041226) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 86321931657363) (lf 878300893853155356) (lf 137452242026566) (lf 86321931657363)) (node (lf 65424633258007) (lf 7896161312436369653788) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762089264516544363790356) (lf 1157562552583929868) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528440148023) (lf 801715505026449416) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 837756402579685514) (lf 6346364587667236257808) (lf 837756402579685514) (lf 837756402579685514)) (node (lf 4094074909) (lf 9371765740242601426990) (lf 4094074909) (lf 4094074909)) (node (lf 12765696389844770185290) (lf 1157533965952270358) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 9445872510601273245884) (lf 7748398200965493506062) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12416524455) (lf 6420169582758764707864) (lf 12416524455) (lf 12416524455)) (node (lf 1728707) (lf 9371873831031705026614) (lf 1728707) (lf 1728707)) (node (lf 1827025) (lf 1157533967831318578) (lf 1827025) (lf 1827025)) (node (lf 3506473) (lf 135249863294996) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 188431) (lf 3424567) (lf 891795194289618966) (lf 188431)) (node (lf 1053937981860438154) (lf 7822131139562495524888) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12101460473106039078920) (lf 9298086856935755857978) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 958573) (lf 1318980) (lf 958573) (lf 958573))) (node (node (lf 113811198697611) (lf 3506553) (lf 891810587452407858) (lf 113811198697611)) (node (lf 7583703057) (lf 7600833263271384809500) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092016033906830) (lf 9372081032898448162936) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991998988336) (lf 17248911468) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 87421443301523) (lf 954870334929666092) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076626847213796245654) (lf 9371729702649489375262) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65427317907527) (lf 1157540562485264398) (lf 65427317907527) (lf 65427317907527)) (node (lf 2039929) (lf 135249057988616) (lf 2039929) (lf 2039929))) (node (node (lf 10551960966121102950414) (lf 6346391609265000529936) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 4228309039) (lf 8855419035764380090414) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 1157522971909570598) (lf 6241755165) (lf 6241755165)) (node (lf 1056881) (lf 1098956382189158414) (lf 1056881) (lf 1056881)))) (node (node (node (lf 109962438246537) (lf 3539273) (lf 137449020801046) (lf 109962438246537)) (node (lf 130304812884139) (lf 7896017195049270280216) (lf 130304812884139) (lf 130304812884139)) (node (lf 129207314800843) (lf 9298113886230101524552) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 909835987185123398) (lf 16040943787) (lf 16040943787))) (node (node (lf 79724190736521) (lf 3408255) (lf 1062958370958917700) (lf 79724190736521)) (node (lf 102816619602099) (lf 7896017197248293535772) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027432081) (lf 1125988426656464904) (lf 14027432081) (lf 14027432081)) (node (lf 16577880243) (lf 1157562559160598638) (lf 16577880243) (lf 16577880243))) (node (node (lf 13745439023113) (lf 963880284506996808) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 8043708244528061857822) (lf 12416622745) (lf 12416622745)) (node (lf 9076770979996205891734) (lf 1157516373631746068) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1702429936633724986) (lf 7453376395475658784780) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 270361) (lf 9371720687753653223440) (lf 270361) (lf 270361)) (node (lf 9371806279240076607646) (lf 9298059832039456702516) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376054863) (lf 1071947981584711718) (lf 6376054863) (lf 6376054863)) (node (lf 3375377) (lf 9003083042754686468110) (lf 3375377) (lf 3375377)))) (node (node (node (lf 42334217805837) (lf 3342675) (lf 7453376409769309945894) (lf 42334217805837)) (node (lf 91277957943850287122169870) (lf 8043699234030272217112) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960629963) (lf 9372081008709192351820) (lf 130306960629963) (lf 130306960629963)) (node (lf 130307900154029) (lf 1126008766681628705) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013723795) (lf 1144021517400522768) (lf 1099008059235991620) (lf 12013723795)) (node (lf 16443154611) (lf 7527172387765978988572) (lf 16443154611) (lf 16443154611)) (node (lf 8043744303020015894674) (lf 1157536164304470028) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 134706483601589) (lf 675614715459846152) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12550643859) (lf 1117009268907638868) (lf 12550643859) (lf 12550643859)) (node (lf 138001528610995) (lf 7600977387255553949740) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564384921) (lf 1157559254585868308) (lf 14564384921) (lf 14564384921)) (node (lf 68727329366109) (lf 8781325797102559870990) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 127005875314855) (lf 7527172381168909221904) (lf 127005875314855) (lf 127005875314855)) (node (lf 1548465) (lf 9372080995515052818484) (lf 1548465) (lf 1548465)) (node (lf 778329) (lf 945849391041364010) (lf 778329) (lf 778329)) (node (lf 3522845) (lf 97866467393556) (lf 3522845) (lf 3522845)))) (node (node (node (lf 918828892453732493) (lf 3285391) (lf 134151559610406) (lf 918828892453732493)) (node (lf 131404458745999) (lf 6198817663272125448220) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028197523471) (lf 9371909876321398472788) (lf 61028197523471) (lf 61028197523471)) (node (lf 1648386740299874350) (lf 14093533217) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 117108525703317) (lf 963877533110681628) (lf 9002956974950468698186) (lf 117108525703317)) (node (lf 101717107957911) (lf 9298122869240100470812) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307530389) (lf 1157507577135939598) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204444672243) (lf 909801896486141960) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 981886983818330250) (lf 7600743184681767469072) (lf 981886983818330250) (lf 981886983818330250)) (node (lf 8389107741) (lf 9150422825756193669166) (lf 8389107741) (lf 8389107741)) (node (lf 16846135515) (lf 945844442500841494) (lf 16846135515) (lf 16846135515)) (node (lf 115457138711704186634616894) (lf 9224137726864941989902) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12416524425) (lf 7379400274593406222360) (lf 12416524425) (lf 12416524425)) (node (lf 1459212463857270853) (lf 8043744286519220420662) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1810641) (lf 11946696754) (lf 1810641) (lf 1810641)) (node (lf 3260715) (lf 7305658333195195957270) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 581655) (lf 3350935) (lf 1107967979624628246) (lf 581655)) (node (lf 26941055131661) (lf 9150296712871999160344) (lf 26941055131661) (lf 26941055131661)) (node (lf 118760746303624) (lf 9371900854828492554298) (lf 118760746303624) (lf 118760746303624)) (node (lf 16040911047) (lf 141303082745924) (lf 16040911047) (lf 16040911047))) (node (node (lf 927837190414786698) (lf 3277179) (lf 7748524321546269409330) (lf 927837190414786698)) (node (lf 16174686383) (lf 7379481341585722294300) (lf 16174686383) (lf 16174686383)) (node (lf 5436448841) (lf 725162012505718792) (lf 5436448841) (lf 5436448841)) (node (lf 132507192107185) (lf 17248977012) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 118208171548823) (lf 954870335063883822) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655861) (lf 7527091324072197799966) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415303) (lf 1062938032275816462) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554777) (lf 78074720927756) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10671546511) (lf 7379409277394614468624) (lf 10671546511) (lf 10671546511)) (node (lf 8523341871) (lf 9298239972726016966702) (lf 8523341871) (lf 8523341871)) (node (lf 14832853149) (lf 891803990382395425) (lf 14832853149) (lf 14832853149)) (node (lf 2105585) (lf 8707754993589701623822) (lf 2105585) (lf 2105585)))) (node (node (node (lf 11476770955) (lf 3260747) (lf 765703200681836582) (lf 11476770955)) (node (lf 130304007577741) (lf 7527091320773662916632) (lf 130304007577741) (lf 130304007577741)) (node (lf 8634058124478159274122) (lf 9372026963314640552008) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224444023324234301610) (lf 13288128545) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114908697059465) (lf 3539327) (lf 1126008766681628740) (lf 114908697059465)) (node (lf 133602945163411) (lf 7379517370382741323804) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728595) (lf 1157506477490077708) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 76974940848136) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84122774184073) (lf 954875284275494988) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622809) (lf 9372080983420424912926) (lf 16711622809) (lf 16711622809)) (node (lf 5973401685) (lf 88520618704916) (lf 5973401685) (lf 5973401685)) (node (lf 139105067032763) (lf 9224263826554996965388) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1319065) (lf 7822203192758487072784) (lf 1319065) (lf 1319065)) (node (lf 499769) (lf 8043699249423435006004) (lf 499769) (lf 499769)) (node (lf 8523603999) (lf 1157560355305472038) (lf 8523603999) (lf 8523603999)) (node (lf 3178773) (lf 82473304375316) (lf 3178773) (lf 3178773)))) (node (node (node (lf 112709673787531) (lf 3424599) (lf 9076689888258703278118) (lf 112709673787531)) (node (lf 131403519221931) (lf 7896161310237346398232) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306960629901) (lf 9298122896727891165262) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127393965) (lf 945866983227408458) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161436819) (lf 878297595049787416) (lf 111063962566726) (lf 14161436819)) (node (lf 134702591025301) (lf 9371846795140289593372) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 17248124940) (lf 1744981) (lf 1744981)) (node (lf 1135043461982863572) (lf 8707538817509052563464) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14698373277) (lf 1135024766928781398) (lf 14698373277) (lf 14698373277)) (node (lf 138001260109995) (lf 9371900847131911159852) (lf 138001260109995) (lf 138001260109995)) (node (lf 16711885001) (lf 1157516373765963798) (lf 16711885001) (lf 16711885001)) (node (lf 139105067245805) (lf 7305658328797149446158) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 126455515512999) (lf 7600977371862391160848) (lf 126455515512999) (lf 126455515512999)) (node (lf 1515681) (lf 9297996782744185028662) (lf 1515681) (lf 1515681)) (node (lf 761937) (lf 17248370730) (lf 761937) (lf 761937)) (node (lf 3522847) (lf 1125981278890917908) (lf 3522847) (lf 3522847)))) (node (node (node (lf 43432789811215) (lf 3441009) (lf 9076897053841562697766) (lf 43432789811215)) (node (lf 8781505959783715651726) (lf 7379409283991684235292) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609439695047) (lf 9372081013107238862932) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507191861423) (lf 1062964968028782625) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 954848893111279762) (lf 1144021518205829148) (lf 137452510462026) (lf 954848893111279762)) (node (lf 105015642841239) (lf 9372080982320913285148) (lf 105015642841239) (lf 105015642841239)) (node (lf 134705007206549) (lf 1157518572252381198) (lf 134705007206549) (lf 134705007206549)) (node (lf 140204310421687) (lf 1098953083654275080) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10478164982626875768844) (lf 9371630615761105649680) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 16980091067) (lf 9371864819434403758126) (lf 16980091067) (lf 16980091067)) (node (lf 14698569931) (lf 1157554856673509398) (lf 14698569931) (lf 14698569931)) (node (lf 140204578889919) (lf 7748434229762512535566) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 163830319906859) (lf 7895909108658213191704) (lf 163830319906859) (lf 163830319906859)) (node (lf 118211393167559) (lf 9150566945342316298294) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105561) (lf 1157555958064201778) (lf 2105561) (lf 2105561)) (node (lf 3457325) (lf 9002758787979561713686) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 1597579) (lf 3195187) (lf 7748398205363540017174) (lf 1597579)) (node (lf 129204361732267) (lf 6346391613663047041048) (lf 129204361732267) (lf 129204361732267)) (node (lf 1035945575462789314) (lf 9372080996614564446262) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925351) (lf 108862456250436) (lf 1925351) (lf 1925351))) (node (node (lf 87420906365067) (lf 3211639) (lf 108863060230186) (lf 87420906365067)) (node (lf 3288719377) (lf 8043492070646436053020) (lf 3288719377) (lf 3288719377)) (node (lf 131405532684431) (lf 9372081014206750490710) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762366017742) (lf 1098993765584617505) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2080579607) (lf 918841536971112478) (lf 9003074072938827055186) (lf 2080579607)) (node (lf 105015642742935) (lf 8043555122140730982430) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653364884) (lf 141296774184974) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 135805189939383) (lf 108860778528776) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12684861589) (lf 7379400270195359711248) (lf 12684861589) (lf 12684861589)) (node (lf 16980091053) (lf 9371873826633658515502) (lf 16980091053) (lf 16980091053)) (node (lf 6241869901) (lf 1157560354231730198) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099733975230) (lf 9224173755661961019406) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 40134926082057) (lf 3547567) (lf 8707773012386257649686) (lf 40134926082057)) (node (lf 11879686315) (lf 7527055291976643887128) (lf 11879686315) (lf 11879686315)) (node (lf 181424653697099) (lf 9372026955618059157562) (lf 181424653697099) (lf 181424653697099)) (node (lf 1108016365720617126) (lf 134151224066116) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 26939175854093) (lf 3416479) (lf 115460666966066) (lf 26939175854093)) (node (lf 16174686377) (lf 8855220867485170778140) (lf 16174686377) (lf 16174686377)) (node (lf 7583965201) (lf 945844441561317384) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011597390000) (lf 1157559260491448428) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 118209782210711) (lf 963877534855512118) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120639529) (lf 7822257243650597011486) (lf 8120639529) (lf 8120639529)) (node (lf 135804116164759) (lf 1157559254183215118) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153058410180837560) (lf 91268860657676) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14966841503) (lf 8043492064049366286352) (lf 14966841503) (lf 14966841503)) (node (lf 17114325179) (lf 7527091336166825705524) (lf 17114325179) (lf 17114325179)) (node (lf 14832738461) (lf 945847192018108454) (lf 14832738461) (lf 14832738461)) (node (lf 3482023) (lf 115458251046926) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1400971) (lf 3539277) (lf 7748434242956652068902) (lf 1400971)) (node (lf 8707709976289488486540) (lf 9371765728147973521432) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551710733) (lf 9298113888429124780108) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 1071965570347876385) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7674638256168252850312) (lf 878297594512916496) (lf 1098993765584617540) (lf 7674638256168252850312)) (node (lf 1482805) (lf 7379535384781250838556) (lf 1482805) (lf 1482805)) (node (lf 185823505596499) (lf 801729253753634828) (lf 185823505596499) (lf 185823505596499)) (node (lf 66528305913909) (lf 7453124191697502322696) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7969822190145161576596) (lf 963883583041880142) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916399648939) (lf 7527055302971760164908) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120901717) (lf 945837291111456788) (lf 8120901717) (lf 8120901717)) (node (lf 9372081034555501134010) (lf 7305577264003856629774) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1474728) (lf 7822230214356251344912) (lf 1474728) (lf 1474728)) (node (lf 96718788214909369626001440) (lf 9298113875234985246772) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038159) (lf 1157522972178006058) (lf 14967038159) (lf 14967038159)) (node (lf 3490073) (lf 7748380189865518874644) (lf 3490073) (lf 3490073)))) (node (node (node (lf 112710479126669) (lf 3408225) (lf 9076707902657212792870) (lf 112710479126669)) (node (lf 131403384971431) (lf 9298122867041077215256) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062970472097464460) (lf 9150666037728258162766) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1135039063399170220) (lf 1071967772794011722) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 46732801187861) (lf 963877532842246168) (lf 130855172161606) (lf 46732801187861)) (node (lf 1499191) (lf 9298077833243826683932) (lf 1499191) (lf 1499191)) (node (lf 64327672045589) (lf 1157559254048997388) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 8707610875103090622472) (lf 2023543) (lf 2023543))) (node (node (lf 14698373279) (lf 1144052856904466556) (lf 14698373279) (lf 14698373279)) (node (lf 4094124085) (lf 7600878309163263246382) (lf 4094124085) (lf 4094124085)) (node (lf 67626072694859) (lf 82467935756310) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513900345131196) (lf 765690006542303246) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10920724719606218145800) (lf 9372080975723843518480) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 9445588753034933305504) (lf 7822347328837284118582) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 106390194915959185433296928) (lf 97867339956274) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375401) (lf 129752305074196) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 188425) (lf 3326259) (lf 9002776802378071228438) (lf 188425)) (node (lf 102816082649227) (lf 7379409281792660979736) (lf 102816082649227) (lf 102816082649227)) (node (lf 48933166964805) (lf 7896134307331279798330) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925315) (lf 115454224400417) (lf 1925315) (lf 1925315))) (node (node (lf 113810124972175) (lf 3424633) (lf 129753781469226) (lf 113810124972175)) (node (lf 7583703085) (lf 9371657643955939688476) (lf 7583703085) (lf 7583703085)) (node (lf 8781587041621250719886) (lf 9372081016405773746266) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9372026984762097385646) (lf 1126015363751493665) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 47832447000599) (lf 981891931754414110) (lf 134156391448686) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 7822203200455068467230) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003847) (lf 909815644944941070) (lf 65426781003847) (lf 65426781003847)) (node (lf 9150697582724241866934) (lf 129751499767816) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8117414157133615890572) (lf 8043483056850111528976) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228341807) (lf 8855401021365870575662) (lf 4228341807) (lf 4228341807)) (node (lf 8389369941) (lf 765703206922960934) (lf 8389369941) (lf 8389369941)) (node (lf 1056895) (lf 9530015758) (lf 1056895) (lf 1056895)))) (node (node (node (lf 110512261243017) (lf 3211591) (lf 130851950936086) (lf 110512261243017)) (node (lf 11611234445) (lf 7379508360984463310872) (lf 11611234445) (lf 11611234445)) (node (lf 113813212455051) (lf 8855365006862502707272) (lf 113813212455051) (lf 113813212455051)) (node (lf 15906726059) (lf 137447141310497) (lf 15906726059) (lf 15906726059))) (node (node (lf 82208726765350394861289480) (lf 3539325) (lf 909835981346619460) (lf 82208726765350394861289480)) (node (lf 168228903354419) (lf 7379508363183486566428) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448465) (lf 1098966828892192776) (lf 14027448465) (lf 14027448465)) (node (lf 16443662515) (lf 1157559260625666158) (lf 16443662515) (lf 16443662515))) (node (node (lf 963870386419859607) (lf 918844288233209928) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416639129) (lf 7896125284738862252062) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571270) (lf 1125988427059118094) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727731871803) (lf 97865930522636) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1318945) (lf 6420241635954756255760) (lf 1318945) (lf 1318945)) (node (lf 12819226783) (lf 7822320306140008218676) (lf 12819226783) (lf 12819226783)) (node (lf 6376087631) (lf 17248337958) (lf 6376087631) (lf 6376087631)) (node (lf 3178765) (lf 135249460641806) (lf 3178765) (lf 3178765)))) (node (node (node (lf 24740957921293) (lf 3227987) (lf 11140628518) (lf 24740957921293)) (node (lf 61026049810471) (lf 9371846792941266337816) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114897932) (lf 9298140910026889052236) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315497005) (lf 1157559257941311558) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013707411) (lf 927848735286345744) (lf 16375513156) (lf 12013707411)) (node (lf 101716973740181) (lf 7896044218846057807900) (lf 101716973740181) (lf 101716973740181)) (node (lf 133605361377491) (lf 141296639967244) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028083) (lf 81372987424776) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10671595659) (lf 1144027568137027662) (lf 10671595659) (lf 10671595659)) (node (lf 138001394393259) (lf 9371765739143089799212) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564384981) (lf 1062938032678469652) (lf 14564384981) (lf 14564384981)) (node (lf 9372076526007534436538) (lf 7453160223793056235534) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 3691372583) (lf 9371765723749927010320) (lf 3691372583) (lf 3691372583)) (node (lf 1564833) (lf 9371909858729212428340) (lf 1564833) (lf 1564833)) (node (lf 14966972575) (lf 1157533967294447658) (lf 14966972575) (lf 14966972575)) (node (lf 3440925) (lf 93468420816916) (lf 3440925) (lf 3440925)))) (node (node (node (lf 918820095555379338) (lf 3539297) (lf 9076743931454231822374) (lf 918820095555379338)) (node (lf 105015105872015) (lf 9372026936926361485336) (lf 105015105872015) (lf 105015105872015)) (node (lf 43435743043599) (lf 9372081009808703979598) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856700463) (lf 1157560357721391178) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117108257235091) (lf 878304192388087836) (lf 9003074066341757288518) (lf 117108257235091)) (node (lf 65424633159703) (lf 8043735265026314502172) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632852) (lf 725160913396727822) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826975031351) (lf 7748434226463977652232) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 981871590655541386) (lf 6420151563962208682000) (lf 981871590655541386) (lf 981871590655541386)) (node (lf 8389107765) (lf 7600896323561772761134) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139091) (lf 909809593067249686) (lf 138003542139091) (lf 138003542139091)) (node (lf 2089087) (lf 93468018163726) (lf 2089087) (lf 2089087))) (node (node (lf 11342766217) (lf 6641530511643681980440) (lf 11342766217) (lf 11342766217)) (node (lf 46734412161093) (lf 8043735279319965663286) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105567) (lf 909824992068845618) (lf 2105567) (lf 2105567)) (node (lf 3522857) (lf 137448886583316) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 319503) (lf 3391803) (lf 909809593067536406) (lf 319503)) (node (lf 1053944578930204810) (lf 7895918115857467949080) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 118761216090310) (lf 9371873833230728282170) (lf 118761216090310) (lf 118761216090310)) (node (lf 892997) (lf 2105412) (lf 892997) (lf 892997))) (node (node (lf 113811198828687) (lf 3187075) (lf 11945934898) (lf 113811198828687)) (node (lf 11879702701) (lf 7895981168451274506268) (lf 11879702701) (lf 11879702701)) (node (lf 5436465229) (lf 725156514947497992) (lf 5436465229) (lf 5436465229)) (node (lf 13577380161132323012656) (lf 15972810785) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 100615582834835) (lf 900827139535339566) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 6715425577628246376478) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 9529729038) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955258445950812216) (lf 137448081276936) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10551960982613844549654) (lf 6420178585559972954128) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 4228309023) (lf 9298140893534214635566) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 91264028819489) (lf 8389369885) (lf 8389369885)) (node (lf 2105599) (lf 1107963581578117134) (lf 2105599) (lf 2105599)))) (node (node (node (lf 109962438312073) (lf 3162443) (lf 8781713111068560949270) (lf 109962438312073)) (node (lf 130303739125901) (lf 8043591147639215128600) (lf 130303739125901) (lf 130303739125901)) (node (lf 8043708269824413548682) (lf 9298122893429356281928) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846250187) (lf 1157536168196784198) (lf 16846250187) (lf 16846250187))) (node (node (lf 97316511015053) (lf 3441023) (lf 1071965570347876420) (lf 97316511015053)) (node (lf 100617462112403) (lf 9297969746852769595420) (lf 100617462112403) (lf 100617462112403)) (node (lf 16174948553) (lf 639588115115261964) (lf 16174948553) (lf 16174948553)) (node (lf 16846315731) (lf 1157562559563251828) (lf 16846315731) (lf 16846315731))) (node (node (lf 84628054252200188107210772) (lf 1080973874818842696) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16711622837) (lf 9371873817837565493278) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061472918) (lf 765700457271476244) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067229403) (lf 7748524300655548481548) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 270353) (lf 7379481334988652527632) (lf 270353) (lf 270353)) (node (lf 516153) (lf 9371846808334429126708) (lf 516153) (lf 516153)) (node (lf 8523604055) (lf 1157555957258895398) (lf 8523604055) (lf 8523604055)) (node (lf 3408145) (lf 9224470993237368012814) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1207006484530069517) (lf 3391829) (lf 7748524314949199642662) (lf 1207006484530069517)) (node (lf 91277957943850287122137102) (lf 9298077831044803428376) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121509793849485) (lf 8043744299713359953998) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104396091597) (lf 1126008769299300422) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14161207443) (lf 878287699444989976) (lf 1126029657402867780) (lf 14161207443)) (node (lf 134702322573461) (lf 7822320292945868685340) (lf 134702322573461) (lf 134702322573461)) (node (lf 8929188018558074372242) (lf 945832893064945676) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028021) (lf 7305586267904576503816) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14698127507) (lf 1135023667417153620) (lf 14698127507) (lf 14698127507)) (node (lf 12819325099) (lf 7896134299634698403884) (lf 12819325099) (lf 12819325099)) (node (lf 14564368585) (lf 1107974028952256532) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672658288700) (lf 9002686725987477143566) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 127005875364007) (lf 7600959357463881646096) (lf 127005875364007) (lf 127005875364007)) (node (lf 1548449) (lf 7822257256844736544822) (lf 1548449) (lf 1548449)) (node (lf 778321) (lf 1157540564364312618) (lf 778321) (lf 778321)) (node (lf 3359007) (lf 909808493555908628) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1171471) (lf 3309935) (lf 135251071254566) (lf 1171471)) (node (lf 7010555477762724118670) (lf 6346391615862070296604) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929432590) (lf 9298140914424935563348) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735783) (lf 14094180434) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117110136316053) (lf 981891931620196380) (lf 129755928952906) (lf 117110136316053)) (node (lf 101717107859607) (lf 9371909845535072895004) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206611) (lf 747686058359308302) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775538359) (lf 945830694041976840) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 981886983952547978) (lf 7822104113566684741648) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 12685107381) (lf 9297996778346138517550) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066955) (lf 1157540563022135318) (lf 122610245066955) (lf 122610245066955)) (node (lf 115457138711704186097745982) (lf 801718803561332750) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 828759099802173576) (lf 7526974227183351070744) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1630279) (lf 8855401025763917086774) (lf 1630279) (lf 1630279)) (node (lf 2105565) (lf 17248436274) (lf 2105565) (lf 2105565)) (node (lf 3309867) (lf 7748380190965030502422) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 581671) (lf 3375425) (lf 1125982378402545686) (lf 581671)) (node (lf 33538124898317) (lf 9297870665461944008728) (lf 33538124898317) (lf 33538124898317)) (node (lf 972891882211819656) (lf 8043744288718243676218) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040911015) (lf 130849266237473) (lf 16040911015) (lf 16040911015))) (node (node (lf 927837191354318991) (lf 3309947) (lf 108863597101106) (lf 927837191354318991)) (node (lf 11879686313) (lf 7527055294175667142684) (lf 11879686313) (lf 11879686313)) (node (lf 7583965261) (lf 747686057956655112) (lf 7583965261) (lf 7583965261)) (node (lf 1153054011731837136) (lf 16510099574) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 118209782161559) (lf 963877534318641198) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655833) (lf 7600878300367170224158) (lf 3825655833) (lf 3825655833)) (node (lf 119311441649815) (lf 1157554856136638478) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775554745) (lf 9002650696090946486284) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12819095703) (lf 7526983229984559317008) (lf 12819095703) (lf 12819095703)) (node (lf 8523341855) (lf 9372026949020989390894) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 891803996489564198) (lf 14832804045) (lf 14832804045)) (node (lf 3318163) (lf 9002902898769591320590) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13624254603) (lf 3293515) (lf 7305676356389798494246) (lf 13624254603)) (node (lf 12684992653) (lf 7822239225953552613400) (lf 12684992653) (lf 12684992653)) (node (lf 1679437) (lf 9372081006510169096264) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 13288874054) (lf 1941613) (lf 1941613))) (node (node (lf 97316510998665) (lf 878285499884830736) (lf 13556596804) (lf 97316510998665)) (node (lf 837769598330101906) (lf 7527091322972686172188) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 50033618231379) (lf 725162012774154252) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 5460875831733246869512) (lf 2007157) (lf 2007157))) (node (node (lf 101715094462613) (lf 963882483530252364) (lf 101715094462613) (lf 101715094462613)) (node (lf 1531963) (lf 7600842277067709333544) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 81372518055956) (lf 5973401673) (lf 5973401673)) (node (lf 140204578791643) (lf 111060070252556) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1319057) (lf 8043564121643404345360) (lf 1319057) (lf 1319057)) (node (lf 499745) (lf 9298077846437966217268) (lf 499745) (lf 499745)) (node (lf 14967070935) (lf 1125991174495322145) (lf 14967070935) (lf 14967070935)) (node (lf 3293461) (lf 9002686729286012026900) (lf 3293461) (lf 3293461)))) (node (node (node (lf 95118293049483) (lf 3359067) (lf 111061815083046) (lf 95118293049483)) (node (lf 97318524477583) (lf 8043735262827291246616) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062970472298815690) (lf 9371909873022863589454) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1135039063399416012) (lf 1157540566511796298) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1220629) (lf 878304192119652376) (lf 9002920943954426413126) (lf 1220629)) (node (lf 12685058197) (lf 7600977378459460927516) (lf 12685058197) (lf 12685058197)) (node (lf 64327135158341) (lf 1062938032141598732) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982863540) (lf 9224047651573859532808) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12550660243) (lf 1144031966183538774) (lf 12550660243) (lf 12550660243)) (node (lf 16845856947) (lf 9372026947921477763116) (lf 16845856947) (lf 16845856947)) (node (lf 14564270233) (lf 765700457405693974) (lf 14564270233) (lf 14564270233)) (node (lf 139105067245757) (lf 91268994875406) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 126456052383911) (lf 8043708236831480463376) (lf 126456052383911) (lf 126456052383911)) (node (lf 2105529) (lf 9371783759039157452854) (lf 2105529) (lf 2105529)) (node (lf 761889) (lf 1157555957527330858) (lf 761889) (lf 761889)) (node (lf 3227943) (lf 108861583835156) (lf 3227943) (lf 3227943)))) (node (node (node (lf 43433863553039) (lf 3457393) (lf 9224480013630762303526) (lf 43433863553039)) (node (lf 8781505959783715618958) (lf 7526983236581629083676) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532717255) (lf 9298140915524447191126) (lf 131405532717255) (lf 131405532717255)) (node (lf 131407411798191) (lf 1062964971585765458) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 954862087250813074) (lf 878296495940796446) (lf 9003074068540780544074) (lf 954862087250813074)) (node (lf 135802505322675) (lf 7379472335485979164702) (lf 135802505322675) (lf 135802505322675)) (node (lf 1098999269854716114) (lf 801729253887852558) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 135805995245751) (lf 1107960283043233800) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10478164998020239958036) (lf 5829873768000938803216) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 12685058221) (lf 7896134300734210031662) (lf 12685058221) (lf 12685058221)) (node (lf 16846119123) (lf 1071945232067444758) (lf 16846119123) (lf 16846119123)) (node (lf 140204578824415) (lf 97866064740366) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 163831125213227) (lf 8043483061248158040088) (lf 163831125213227) (lf 163831125213227)) (node (lf 127007486189767) (lf 9298140897932261146678) (lf 127007486189767) (lf 127007486189767)) (node (lf 1777825) (lf 1157559256599134258) (lf 1777825) (lf 1777825)) (node (lf 3506477) (lf 9076545764274534137878) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 1597587) (lf 3227955) (lf 93468555034646) (lf 1597587)) (node (lf 102815948431499) (lf 6420178589958019465240) (lf 102815948431499) (lf 102815948431499)) (node (lf 1035945575865442498) (lf 7822320309438543102010) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1990887) (lf 108860308766788) (lf 1990887) (lf 1990887))) (node (node (lf 96216999387275) (lf 3228023) (lf 9002902914162754109482) (lf 96216999387275)) (node (lf 7583703087) (lf 8855148809891132719132) (lf 7583703087) (lf 7583703087)) (node (lf 131406606491791) (lf 9298239996915272777818) (lf 131406606491791) (lf 131406606491791)) (node (lf 9372026984762366017710) (lf 1098993768604794962) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 30238650343447) (lf 927848736225869854) (lf 134156257230956) (lf 30238650343447)) (node (lf 135802505322663) (lf 7379481342685233922078) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269854716052) (lf 891790796242821134) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 9372063017957968363734) (lf 9002902895471056437256) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14832345237) (lf 7600761199080276983824) (lf 14832345237) (lf 14832345237)) (node (lf 16980091037) (lf 8043735274921919152174) (lf 16980091037) (lf 16980091037)) (node (lf 8389369947) (lf 1125982378402258966) (lf 8389369947) (lf 8389369947)) (node (lf 9445881521099197104318) (lf 891790796243107854) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 92919001391241) (lf 3178821) (lf 9002920917566147346454) (lf 92919001391241)) (node (lf 97318390292621) (lf 7600842268271616311320) (lf 97318390292621) (lf 97318390292621)) (node (lf 181425459003467) (lf 9372080998813587701818) (lf 181425459003467) (lf 181425459003467)) (node (lf 16040960235) (lf 141303619682372) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898509) (lf 3441021) (lf 129754318340146) (lf 44531361898509)) (node (lf 16174686353) (lf 9371729701549977747484) (lf 16174686353) (lf 16174686353)) (node (lf 14027448525) (lf 10805641224) (lf 14027448525) (lf 14027448525)) (node (lf 16577896691) (lf 1157560360003092588) (lf 16577896691) (lf 16577896691))) (node (node (lf 819742003801809042) (lf 1144021519950659638) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8120639513) (lf 7600959365160463040542) (lf 8120639513) (lf 8120639513)) (node (lf 122609976533143) (lf 1107974028549603342) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056315) (lf 93467883945996) (lf 2056315) (lf 2056315))) (node (node (lf 105014031999119) (lf 8855148803294062952464) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292335) (lf 7822239241346715402292) (lf 12819292335) (lf 12819292335)) (node (lf 16980353181) (lf 1157540564095877158) (lf 16980353181) (lf 16980353181)) (node (lf 3514795) (lf 129751902421006) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1663115) (lf 3440975) (lf 97867675353126) (lf 1663115)) (node (lf 1433647) (lf 7822257240352062128152) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 9371900864724097204300) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930605) (lf 1071965573770756166) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7674638256168252833928) (lf 878304191582781456) (lf 1108000964973576260) (lf 7674638256168252833928)) (node (lf 64324987412501) (lf 7527109337371195686940) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410953392339) (lf 1157522970164740108) (lf 120410953392339) (lf 120410953392339)) (node (lf 8389566549) (lf 78074452492296) (lf 8389566549) (lf 8389566549))) (node (node (lf 7969822190145161576584) (lf 981897981551394894) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685107379) (lf 7600842279266732589100) (lf 12685107379) (lf 12685107379)) (node (lf 5973385241) (lf 1157540562887917588) (lf 5973385241) (lf 5973385241)) (node (lf 9372081034555501002938) (lf 81373390077966) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1474732) (lf 9371756716550672252944) (lf 1474732) (lf 1474732)) (node (lf 1564861) (lf 9371900851529957670964) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 93469293445162) (lf 17114587351) (lf 17114587351)) (node (lf 3522841) (lf 91269397528596) (lf 3522841) (lf 3522841)))) (node (node (node (lf 112711552868493) (lf 3440993) (lf 9224281855247157641254) (lf 112711552868493)) (node (lf 105015105904783) (lf 9371909843336049639448) (lf 105015105904783) (lf 105015105904783)) (node (lf 1062970472298815628) (lf 9298239990318203011150) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1957999) (lf 1157555959674814538) (lf 1957999) (lf 1957999))) (node (node (lf 1243039680132481045) (lf 1144021517937393688) (lf 134153707094086) (lf 1243039680132481045)) (node (lf 30239992635415) (lf 9371864809538799108124) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135043605) (lf 1107974028415385612) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827109511255) (lf 93467615510536) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14698373267) (lf 5756068777307456864272) (lf 14698373267) (lf 14698373267)) (node (lf 4094124061) (lf 7896026214343152943150) (lf 4094124061) (lf 4094124061)) (node (lf 12765570287955625001034) (lf 82472029683734) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 9445872513900345000124) (lf 7305676343195658960910) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1333096279248805896) (lf 5829873772398985314328) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 1630403) (lf 7896134305132256542774) (lf 1630403) (lf 1630403)) (node (lf 1827037) (lf 141299190104114) (lf 1827037) (lf 1827037)) (node (lf 3424553) (lf 130851816718356) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 319497) (lf 3391797) (lf 801723201607843862) (lf 319497)) (node (lf 837765199746654346) (lf 7526983234382605828120) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 40136939708425) (lf 8043708259921224646714) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990851) (lf 115459526115396) (lf 1990851) (lf 1990851))) (node (node (lf 113811198713999) (lf 3449251) (lf 134151828045866) (lf 113811198713999)) (node (lf 3288670225) (lf 6641602571436743295004) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125297806) (lf 9372063014101892137072) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372022478413690945710) (lf 1157562557281550418) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3691241495) (lf 1144021518340046878) (lf 137455329034356) (lf 3691241495)) (node (lf 9076653869361651925158) (lf 8043564129339985739806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 47834326425623) (lf 1157536164438687758) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372063017957162926262) (lf 130851011411976) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 52228882882575) (lf 8855139796094808195088) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228341791) (lf 9150548926545760272430) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 1157518573862993958) (lf 6241820701) (lf 6241820701)) (node (lf 1056893) (lf 1062927584633323534) (lf 1056893) (lf 1056893)))) (node (node (node (lf 92369178460297) (lf 3457353) (lf 134150485868566) (lf 92369178460297)) (node (lf 15906218155) (lf 7527082313574408159256) (lf 15906218155) (lf 15906218155)) (node (lf 129207314784459) (lf 9298086864632337252424) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846282987) (lf 137449758998596) (lf 16846282987) (lf 16846282987))) (node (node (lf 82209907429036952849072136) (lf 3359103) (lf 945864778902454340) (lf 82209907429036952849072136)) (node (lf 168229171789875) (lf 7527082315773431414812) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027432137) (lf 1157559253780561928) (lf 14027432137) (lf 14027432137)) (node (lf 16846348531) (lf 1157560360137310318) (lf 16846348531) (lf 16846348531))) (node (node (lf 963870386419851410) (lf 927851487487967304) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16711622839) (lf 9371864810638310735902) (lf 16711622839) (lf 16711622839)) (node (lf 8191327264458147414166) (lf 1157562552718147598) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827243499579) (lf 891789696731480076) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 270367) (lf 7379472327789397770256) (lf 270367) (lf 270367)) (node (lf 17114325167) (lf 7896107282434980642868) (lf 17114325167) (lf 17114325167)) (node (lf 8523604059) (lf 1062940782329954342) (lf 8523604059) (lf 8523604059)) (node (lf 3293453) (lf 137448483930126) (lf 3293453) (lf 3293453)))) (node (node (node (lf 42333143965709) (lf 3277139) (lf 1071947978161815590) (lf 42333143965709)) (node (lf 61026049810447) (lf 7822338305145354944536) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306155323595) (lf 9372026965513663807564) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792233005) (lf 1107994370789785670) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161191059) (lf 963877532305375248) (lf 16509747268) (lf 14161191059)) (node (lf 12685058227) (lf 8855274910680699322396) (lf 12685058227) (lf 12685058227)) (node (lf 133605092909203) (lf 891801246301208588) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641320661) (lf 6272568599774962565128) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12550660253) (lf 963886881576763476) (lf 12550660253) (lf 12550660253)) (node (lf 16845873339) (lf 7527109346167288709164) (lf 16845873339) (lf 16845873339)) (node (lf 14564384969) (lf 1157554856539291668) (lf 14564384969) (lf 14564384969)) (node (lf 2072701) (lf 82472901722126) (lf 2072701) (lf 2072701))) (node (node (lf 1324087980348211239) (lf 7527109330774125920272) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 2105535) (lf 9371927873127721943092) (lf 2105535) (lf 2105535)) (node (lf 17114587295) (lf 909820594022334506) (lf 17114587295) (lf 17114587295)) (node (lf 3473693) (lf 801722102096216084) (lf 3473693) (lf 3473693)))) (node (node (node (lf 918828891648401546) (lf 3211631) (lf 129753513033766) (lf 918828891648401546)) (node (lf 131404458746023) (lf 9372062965723380514840) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197556239) (lf 8043744303011894837332) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438094895) (lf 1126010965704917025) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117110136283283) (lf 900827138327379996) (lf 9224471024023693590598) (lf 117110136283283)) (node (lf 93696104730989123407855638) (lf 9298113862040845713436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400518164) (lf 675618011645919246) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1684412239320891446) (lf 97865662087176) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 981886983952629906) (lf 6862873421732043227152) (lf 981886983952629906) (lf 981886983952629906)) (node (lf 4094009373) (lf 8043618181331607306286) (lf 4094009373) (lf 4094009373)) (node (lf 14832853203) (lf 909815645481811990) (lf 14832853203) (lf 14832853203)) (node (lf 69827243729007) (lf 8781415869095107444750) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 97318121824393) (lf 6715317487938654404632) (lf 97318121824393) (lf 97318121824393)) (node (lf 5167980613) (lf 9298113876334496874550) (lf 5167980613) (lf 5167980613)) (node (lf 1826977) (lf 945853789087875122) (lf 1826977) (lf 1826977)) (node (lf 3195179) (lf 6272640665065582018582) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 581647) (lf 3473723) (lf 10066886678) (lf 581647)) (node (lf 1053944579064422538) (lf 8043492068447412797464) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 972891882211819656) (lf 7896161328929044070458) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 958533) (lf 129749620391969) (lf 958533) (lf 958533))) (node (node (lf 783713206245908618) (lf 3219847) (lf 1062947375842623538) (lf 783713206245908618)) (node (lf 11879702697) (lf 8855211860285916020764) (lf 11879702697) (lf 11879702697)) (node (lf 7583965263) (lf 1157502079175065608) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161132188794928) (lf 17248927854) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 118207768879251) (lf 918841538044854318) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653868811560468630) (lf 7822230222052832739358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151126) (lf 10805690382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872528070710259286072) (lf 9003074032256896827400) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10551960982613844549646) (lf 6641539514444890226704) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 8523341879) (lf 9371927869829187059758) (lf 8523341879) (lf 8523341879)) (node (lf 14832853205) (lf 91270270189606) (lf 14832853205) (lf 14832853205)) (node (lf 2105597) (lf 1125977980356034574) (lf 2105597) (lf 2105597)))) (node (node (node (lf 9597722763) (lf 3195211) (lf 9003074039953478221846) (lf 9597722763)) (node (lf 11879686285) (lf 9297969744653746339864) (lf 11879686285) (lf 11879686285)) (node (lf 8634004080183119200394) (lf 9371909869724328706120) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 945864784204152902) (lf 16846250155) (lf 16846250155))) (node (node (lf 114908697059469) (lf 3473791) (lf 1098987168514752580) (lf 114908697059469)) (node (lf 133602945179827) (lf 9371756723147742019612) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027399313) (lf 725157614727577612) (lf 14027399313) (lf 14027399313)) (node (lf 16846315699) (lf 1157562559697469558) (lf 16846315699) (lf 16846315699))) (node (node (lf 84628054252200188107210760) (lf 1135017070347386952) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416524441) (lf 9298113863140357341214) (lf 12416524441) (lf 12416524441)) (node (lf 9076798001593970114710) (lf 801729254290505748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067229371) (lf 108861046964236) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1319071) (lf 7527055287578597376016) (lf 1319071) (lf 1319071)) (node (lf 516145) (lf 7822338320538517733428) (lf 516145) (lf 516145)) (node (lf 6376054815) (lf 1098969579348983846) (lf 6376054815) (lf 6376054815)) (node (lf 3440913) (lf 675621312529612820) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1207006484530167821) (lf 3424597) (lf 108862791794726) (lf 1207006484530167821)) (node (lf 97318524510375) (lf 9371864807339775852568) (lf 97318524510375) (lf 97318524510375)) (node (lf 130305886871693) (lf 8855401038958056620110) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091565) (lf 1157562556476244038) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1466515) (lf 878288798956634136) (lf 1108016358136594500) (lf 1466515)) (node (lf 12416622741) (lf 7896107269240841109532) (lf 12416622741) (lf 12416622741)) (node (lf 8929206032956583854226) (lf 945844441829752844) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905641074869) (lf 7748308125674411048968) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12550643851) (lf 1144030866671910996) (lf 12550643851) (lf 12550643851)) (node (lf 16845889723) (lf 8855364991469339918380) (lf 16845889723) (lf 16845889723)) (node (lf 16711885013) (lf 1125981278890631188) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792889672121417788) (lf 6272640660667535507470) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 100067236446375) (lf 7822320286348798918672) (lf 100067236446375) (lf 100067236446375)) (node (lf 2105533) (lf 7896044233139708969014) (lf 2105533) (lf 2105533)) (node (lf 778273) (lf 11408850977) (lf 778273) (lf 778273)) (node (lf 3408159) (lf 945837291111743508) (lf 3408159) (lf 3408159)))) (node (node (node (lf 3154255887) (lf 3342703) (lf 137450094542886) (lf 3154255887)) (node (lf 8781505959783715651750) (lf 6420178592157042720796) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858300615) (lf 9371927890719907987540) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192058063) (lf 14093918290) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117110136348821) (lf 1080971123422527516) (lf 130855440597066) (lf 117110136348821)) (node (lf 135802102669479) (lf 9372026939125384740892) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470319253) (lf 1157516373229092878) (lf 134704470319253) (lf 134704470319253)) (node (lf 140204444672183) (lf 9127362568) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1286173) (lf 7895891089861657165840) (lf 1286173) (lf 1286173)) (node (lf 12685107373) (lf 9371783754641110941742) (lf 12685107373) (lf 12685107373)) (node (lf 16846151899) (lf 10805755926) (lf 16846151899) (lf 16846151899)) (node (lf 115457138711701987074490430) (lf 7305712371992677990414) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1400875) (lf 7600761203478323494936) (lf 1400875) (lf 1400875)) (node (lf 47834058006599) (lf 9298122883533751631926) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810593) (lf 1062947379399721010) (lf 1810593) (lf 1810593)) (node (lf 3326251) (lf 91269531746326) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1122313) (lf 3408193) (lf 7453376400973216923670) (lf 1122313)) (node (lf 59926403964941) (lf 9371657641756916432920) (lf 59926403964941) (lf 59926403964941)) (node (lf 118761216090248) (lf 9298122885732774887482) (lf 118761216090248) (lf 118761216090248)) (node (lf 16577781959) (lf 130852689133636) (lf 16577781959) (lf 16577781959))) (node (node (lf 927837191354310794) (lf 3342715) (lf 9224263847445717893170) (lf 927837191354310794)) (node (lf 11879686289) (lf 7600842270470639566876) (lf 11879686289) (lf 11879686289)) (node (lf 5436448785) (lf 765700456466169864) (lf 5436448785) (lf 5436448785)) (node (lf 1153054011731837104) (lf 17248993398) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 100615985488019) (lf 900827139937992756) (lf 100615985488019) (lf 100615985488019)) (node (lf 8120639543) (lf 7896026205547059920926) (lf 8120639543) (lf 8120639543)) (node (lf 122609976631495) (lf 1071945231530573838) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153058410315284664) (lf 7305577262904345001996) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14966579351) (lf 7600770206279531741200) (lf 14966579351) (lf 14966579351)) (node (lf 12819325111) (lf 9372062977818008420398) (lf 12819325111) (lf 12819325111)) (node (lf 16980353237) (lf 1157533967026012198) (lf 16980353237) (lf 16980353237)) (node (lf 3350935) (lf 9224263827654508593166) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1171595) (lf 3342667) (lf 7453250308979743342630) (lf 1171595)) (node (lf 15906349229) (lf 7896026202248525037592) (lf 15906349229) (lf 15906349229)) (node (lf 51132458688581) (lf 8855365009061525962828) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389533805) (lf 17248600134) (lf 8389533805) (lf 8389533805))) (node (node (lf 114908697043081) (lf 878287698908119056) (lf 1098989367538040900) (lf 114908697043081)) (node (lf 1089971177462849682) (lf 7822239228152575868956) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1522266157846528083) (lf 1157507577001721868) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 8389599349) (lf 5534662808028219293704) (lf 8389599349) (lf 8389599349))) (node (node (lf 119307280507017) (lf 981896882039767116) (lf 119307280507017) (lf 119307280507017)) (node (lf 67623924949035) (lf 9371765736944066543656) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120901719) (lf 141297176838164) (lf 8120901719) (lf 8120901719)) (node (lf 138005018534075) (lf 115458116829196) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 12148121769) (lf 8855220860888101011472) (lf 12148121769) (lf 12148121769)) (node (lf 466993) (lf 9371864822732938641460) (lf 466993) (lf 466993)) (node (lf 14967070927) (lf 1125991177113255974) (lf 14967070927) (lf 14967070927)) (node (lf 3408153) (lf 747678906567671828) (lf 3408153) (lf 3408153)))) (node (node (node (lf 112710479093899) (lf 3490139) (lf 8707773021182350671910) (lf 112710479093899)) (node (lf 131403519221927) (lf 9298113859841822457880) (lf 131403519221927) (lf 131403519221927)) (node (lf 990906280989769868) (lf 8855419053356566134862) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1135039063399415980) (lf 13557309514) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 29139004497941) (lf 900827138058944536) (lf 115462009143366) (lf 29139004497941)) (node (lf 16443220149) (lf 7822338307344378200092) (lf 16443220149) (lf 16443220149)) (node (lf 46734814781461) (lf 1157554856002420748) (lf 46734814781461) (lf 46734814781461)) (node (lf 1117027414004367540) (lf 747672309497905160) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 14698143891) (lf 1135026965952036954) (lf 14698143891) (lf 14698143891)) (node (lf 16845856939) (lf 9372080991117006307372) (lf 16845856939) (lf 16845856939)) (node (lf 16711884953) (lf 1157518572789252118) (lf 16711884953) (lf 16711884953)) (node (lf 139105067180253) (lf 8707610878401625505806) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 126456052433063) (lf 9371873810140984098832) (lf 126456052433063) (lf 126456052433063)) (node (lf 1450145) (lf 9371846809433940754486) (lf 1450145) (lf 1450145)) (node (lf 729169) (lf 1157559256062263338) (lf 729169) (lf 729169)) (node (lf 3260711) (lf 111060607123476) (lf 3260711) (lf 3260711)))) (node (node (node (lf 3154370575) (lf 3482023) (lf 891806189405896746) (lf 3154370575)) (node (lf 8781505959233624260750) (lf 7600770212876601507868) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 113813078204559) (lf 9371927891819419615318) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773452495) (lf 1157554860700041298) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 954862087519248530) (lf 878297595452440606) (lf 129756465823826) (lf 954862087519248530)) (node (lf 100617327796375) (lf 7527046288075924013086) (lf 100617327796375) (lf 100617327796375)) (node (lf 990910679573217428) (lf 1157522970298957838) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 140204310323415) (lf 1125974681821151240) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10478164998020239958028) (lf 6198808649475800924176) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685058205) (lf 8043708253324154880046) (lf 12685058205) (lf 12685058205)) (node (lf 16846119115) (lf 1157555956185153558) (lf 16846119115) (lf 16846119115)) (node (lf 140204578824383) (lf 8707664921597154050062) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 163831125229611) (lf 8855139800492854706200) (lf 163831125229611) (lf 163831125229611)) (node (lf 127008023109831) (lf 9371927874227233570870) (lf 127008023109831) (lf 127008023109831)) (node (lf 2105553) (lf 1157560356110778418) (lf 2105553) (lf 2105553)) (node (lf 3359023) (lf 9224119716864478986262) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 13020315786) (lf 3277107) (lf 8707628897198181531670) (lf 13020315786)) (node (lf 129205167038635) (lf 6641539518842936737816) (lf 129205167038635) (lf 129205167038635)) (node (lf 1646665) (lf 7822338323837052616762) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 111055641018401) (lf 1892547) (lf 1892547))) (node (node (lf 113809185431691) (lf 3252619) (lf 111062083518506) (lf 113809185431691)) (node (lf 3288703017) (lf 9150296715071022415900) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297862) (lf 9372026973210245202010) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855513644349823500462) (lf 1157559258746617938) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 47830836387863) (lf 954870333990141982) (lf 135255768875116) (lf 47830836387863)) (node (lf 135802505322647) (lf 7527055295275178770462) (lf 135802505322647) (lf 135802505322647)) (node (lf 1761367) (lf 891801246435426318) (lf 1761367) (lf 1761367)) (node (lf 9372063017957968363702) (lf 111059801817096) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12684861581) (lf 7822122127965194256400) (lf 12684861581) (lf 12684861581)) (node (lf 1564735) (lf 8855392014166615818286) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 1125988427595989014) (lf 6241869853) (lf 6241869853)) (node (lf 9445881518900173848766) (lf 909805195021025294) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 110511187435657) (lf 3227973) (lf 115458787917846) (lf 110511187435657)) (node (lf 130304007577771) (lf 9371729699350954491928) (lf 130304007577771) (lf 130304007577771)) (node (lf 181425459019851) (lf 9298077857433082495048) (lf 181425459019851) (lf 181425459019851)) (node (lf 16846266603) (lf 135247849619489) (lf 16846266603) (lf 16846266603))) (node (node (lf 26939175854089) (lf 3473789) (lf 130853829984306) (lf 26939175854089)) (node (lf 1466419) (lf 6715425576528734748700) (lf 1466419) (lf 1466419)) (node (lf 14027448521) (lf 17248092168) (lf 14027448521) (lf 14027448521)) (node (lf 16846332147) (lf 1126029657402867745) (lf 16846332147) (lf 16846332147))) (node (node (lf 963857191877664914) (lf 918841538850160698) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12416639157) (lf 7896107270340352737310) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068439) (lf 1157560353694859278) (lf 135804653068439) (lf 135804653068439)) (node (lf 69827377979483) (lf 801717704049704972) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 122608365592719) (lf 9297870661063897497616) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819292319) (lf 7896026217641687826484) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 11140382753) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 130851414065166) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13624500363) (lf 3162451) (lf 891803990382641190) (lf 13624500363)) (node (lf 26941189349415) (lf 7822320290746845429784) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939109294114947140) (lf 9298122895628379537484) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722466349) (lf 1157555959406379078) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10134659219) (lf 900827137522073616) (lf 15838576708) (lf 10134659219)) (node (lf 11363716799950966136852) (lf 7600896313666168111132) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 133605092925651) (lf 76970377617420) (lf 133605092925651) (lf 133605092925651)) (node (lf 8389566517) (lf 9002650693891923230728) (lf 8389566517) (lf 8389566517))) (node (node (lf 7969822190145161560200) (lf 1080977173353726030) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 138001394393267) (lf 8855220876281263800364) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901705) (lf 10805739540) (lf 8120901705) (lf 8120901705)) (node (lf 9372081034554964132026) (lf 675618013994729486) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1368103) (lf 7600878292670588829712) (lf 1368103) (lf 1368103)) (node (lf 1564857) (lf 8043744285419708792884) (lf 1564857) (lf 1564857)) (node (lf 14967038111) (lf 141298653233194) (lf 14967038111) (lf 14967038111)) (node (lf 3375389) (lf 9002758786880050085908) (lf 3375389) (lf 3375389)))) (node (node (node (lf 112711552966797) (lf 3490145) (lf 115459861659686) (lf 112711552966797)) (node (lf 131404458746027) (lf 9298140881439586730008) (lf 131404458746027) (lf 131404458746027)) (node (lf 1695823) (lf 9372026966613175435342) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 1157559258209747018) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1243039680132513813) (lf 878288799225069596) (lf 135253218738246) (lf 1243039680132513813)) (node (lf 65424633258023) (lf 9371873816738053865500) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762974726248130400632900) (lf 1157560353560641548) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69827109511223) (lf 9002776794681489833992) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14698373259) (lf 5829855753602429288464) (lf 14698373259) (lf 14698373259)) (node (lf 8389107771) (lf 9150404811357684154414) (lf 8389107771) (lf 8389107771)) (node (lf 12765696389844770185298) (lf 891801246972297238) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 9445872513899808129212) (lf 7453250295785603809294) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11879653543) (lf 6346382606463792283672) (lf 11879653543) (lf 11879653543)) (node (lf 1663171) (lf 9150512902146787754038) (lf 1663171) (lf 1663171)) (node (lf 1827033) (lf 891810593559330866) (lf 1827033) (lf 1827033)) (node (lf 3457321) (lf 134150351650836) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 581641) (lf 3424565) (lf 97866601611286) (lf 581641)) (node (lf 1053944579064430763) (lf 7600770210677578252312) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 12101460473106039095304) (lf 8855364999165921312826) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 133056612319426) (lf 115457378631748) (lf 133056612319426) (lf 133056612319426))) (node (node (lf 96217938911371) (lf 3473785) (lf 137450362978346) (lf 96217938911371)) (node (lf 7583703081) (lf 7379472334386467536924) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125265038) (lf 9372081028500401651824) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974385) (lf 15839010924) (lf 1974385) (lf 1974385))) (node (node (lf 47832447049751) (lf 954870334661230632) (lf 9224471044914414518380) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 8855220868584682405918) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426781003799) (lf 945844441963970574) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372058511608756486326) (lf 134149546344456) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10551816850933027094542) (lf 9371648630159615164432) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 8523341883) (lf 9371909855430677545006) (lf 8523341883) (lf 8523341883)) (node (lf 8389369933) (lf 801732003941990438) (lf 8389369933) (lf 8389369933)) (node (lf 1056889) (lf 1071934784022282254) (lf 1056889) (lf 1056889)))) (node (node (node (lf 109961364504713) (lf 3490121) (lf 135249997512726) (lf 109961364504713)) (node (lf 103915460059277) (lf 7822230218754297856024) (lf 103915460059277) (lf 103915460059277)) (node (lf 120410282221707) (lf 9371873840927309676616) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943819) (lf 909835981346619425) (lf 16040943819) (lf 16040943819))) (node (node (lf 82209907429036952849055752) (lf 3383707) (lf 13288128580) (lf 82209907429036952849055752)) (node (lf 168229171806259) (lf 7822230220953321111580) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948557) (lf 1107974028146950152) (lf 16174948557) (lf 16174948557)) (node (lf 16577880275) (lf 1126030756914511905) (lf 16577880275) (lf 16577880275))) (node (node (lf 1253401) (lf 954873085252239432) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 7896134291938117009438) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571222) (lf 747686058761961492) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1702428837122097210) (lf 9395798028) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 270365) (lf 7600833256674315042832) (lf 270365) (lf 270365)) (node (lf 17114325151) (lf 8043681235024925491252) (lf 17114325151) (lf 17114325151)) (node (lf 6376087583) (lf 1157554857747251238) (lf 6376087583) (lf 6376087583)) (node (lf 3326221) (lf 9003074035555431710734) (lf 3326221) (lf 3326221)))) (node (node (node (lf 42334217707533) (lf 3293523) (lf 1098969576328691750) (lf 42334217707533)) (node (lf 61026049777679) (lf 7896125281440327368728) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082829) (lf 9372062994310682837068) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091627) (lf 1157560357452955718) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1237139) (lf 1135014318145765392) (lf 16778215492) (lf 1237139)) (node (lf 12148170901) (lf 9371783744745506291740) (lf 12148170901) (lf 12148170901)) (node (lf 8929206034056162730178) (lf 909815644810723340) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664576181) (lf 6567716504954852261896) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14698143901) (lf 981901280086278228) (lf 14698143901) (lf 14698143901)) (node (lf 12819325107) (lf 7527172396562072010796) (lf 12819325107) (lf 12819325107)) (node (lf 16711885015) (lf 1098959680723755028) (lf 16711885015) (lf 16711885015)) (node (lf 68727732084845) (lf 8707538820807587446798) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 100617059377319) (lf 7822257235954015617040) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548473) (lf 9372026952319524274228) (lf 1548473) (lf 1548473)) (node (lf 778333) (lf 1157536166317735978) (lf 778333) (lf 778333)) (node (lf 3490077) (lf 7305712375291212873748) (lf 3490077) (lf 3490077)))) (node (node (node (lf 918828892453707914) (lf 3260783) (lf 130853024677926) (lf 918828892453707914)) (node (lf 131403384938639) (lf 9372080980121890029592) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232104501263) (lf 9298122900026426048596) (lf 52232104501263) (lf 52232104501263)) (node (lf 1648379043718479918) (lf 1157562556744679498) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 99516339658901) (lf 927848736091652124) (lf 115462277578826) (lf 99516339658901)) (node (lf 101717107957927) (lf 9371900838335818137628) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704738771155) (lf 725162012908371982) (lf 134704738771155) (lf 134704738771155)) (node (lf 1684415537855774774) (lf 891787497708224520) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 981886983952629898) (lf 7526956208386795044880) (lf 981886983952629898) (lf 981886983952629898)) (node (lf 8389107757) (lf 8855274920576303972398) (lf 8389107757) (lf 8389107757)) (node (lf 14832853195) (lf 1157536164975558678) (lf 14832853195) (lf 14832853195)) (node (lf 115457138711704186634747966) (lf 9076563774274997141518) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 11879653513) (lf 6862891440528599253016) (lf 11879653513) (lf 11879653513)) (node (lf 5704884293) (lf 9371900852629469298742) (lf 5704884293) (lf 5704884293)) (node (lf 1810649) (lf 1157540564901183538) (lf 1810649) (lf 1810649)) (node (lf 3244331) (lf 747680006079299606) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 319511) (lf 3506491) (lf 1071939182068793366) (lf 319511)) (node (lf 1417261) (lf 8855148807692109463576) (lf 1417261) (lf 1417261)) (node (lf 114362699792520) (lf 9298113878533520130106) (lf 114362699792520) (lf 114362699792520)) (node (lf 16577847527) (lf 129753177489476) (lf 16577847527) (lf 16577847527))) (node (node (lf 927828394321764490) (lf 3244411) (lf 7453376416366379712562) (lf 927828394321764490)) (node (lf 11879702673) (lf 9371720694350722990108) (lf 11879702673) (lf 11879702673)) (node (lf 5436465169) (lf 725157614459142152) (lf 5436465169) (lf 5436465169)) (node (lf 132507192107217) (lf 16375881844) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 100615985504407) (lf 927848737299611694) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515577) (lf 7896017198347805163550) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 17248141326) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872528070710125068344) (lf 7305550241306580729868) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 86441664369572614550765582) (lf 6862900443329807499280) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228243487) (lf 9150666020136072118318) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 141298384797734) (lf 14832853197) (lf 14832853197)) (node (lf 2105593) (lf 108861181181966) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1155211) (lf 3244363) (lf 9224470997635414523926) (lf 1155211)) (node (lf 15906250925) (lf 9371756720948718764056) (lf 15906250925) (lf 15906250925)) (node (lf 8634058123378647646346) (lf 9371927884122838220872) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15772246187) (lf 1157540566243360838) (lf 15772246187) (lf 15772246187))) (node (node (lf 97316511015049) (lf 3506559) (lf 1107994367903711300) (lf 97316511015049)) (node (lf 133603213631667) (lf 6863008536317934354460) (lf 133603213631667) (lf 133603213631667)) (node (lf 16174948497) (lf 1157503178955145228) (lf 16174948497) (lf 16174948497)) (node (lf 16309182643) (lf 5460866824533992112136) (lf 16309182643) (lf 16309182643))) (node (node (lf 84628054252200188107194376) (lf 1144024269602144328) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16711622825) (lf 9372026940224896368670) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 81368424128532) (lf 1777753) (lf 1777753)) (node (lf 139105067163867) (lf 9002902897670079692812) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1319069) (lf 7600842263873569800208) (lf 1319069) (lf 1319069)) (node (lf 516129) (lf 7896125296833490157620) (lf 516129) (lf 516129)) (node (lf 6375989279) (lf 1157559255793827878) (lf 6375989279) (lf 6375989279)) (node (lf 3490065) (lf 7748308132271480815636) (lf 3490065) (lf 3490065)))) (node (node (node (lf 95117487743115) (lf 3539285) (lf 8781541983078813581350) (lf 95117487743115)) (node (lf 97318524510351) (lf 7896134288639582126104) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323533) (lf 9150548944137946316878) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057627309) (lf 945866977925742625) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1728659) (lf 878296495538143256) (lf 1126030756914511940) (lf 1728659)) (node (lf 16443187381) (lf 9298059818845317169180) (lf 16443187381) (lf 16443187381)) (node (lf 8929206034056095482002) (lf 1157540562351046668) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664330421) (lf 82472499068936) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14698127499) (lf 1080981571400237142) (lf 14698127499) (lf 14698127499)) (node (lf 12550824107) (lf 9371873825534146887724) (lf 12550824107) (lf 12550824107)) (node (lf 14564368537) (lf 747686058896179222) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792886373586534460) (lf 747675608032788494) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1035927981531660455) (lf 9298059812248247402512) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1515697) (lf 8043618185729653817398) (lf 1515697) (lf 1515697)) (node (lf 761945) (lf 11409825834) (lf 761945) (lf 761945)) (node (lf 3490079) (lf 9932668948) (lf 3490079) (lf 3490079)))) (node (node (node (lf 25840603766799) (lf 3408241) (lf 9224434977634488516646) (lf 25840603766799)) (node (lf 8781442908838841073806) (lf 6641539521041959993372) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405666967751) (lf 9372026969911710318676) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735759) (lf 17248698450) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 810733705035423890) (lf 1135014318951071772) (lf 134153975529546) (lf 810733705035423890)) (node (lf 105015642841255) (lf 9372062967922403770396) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704738771093) (lf 765700456868823054) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905775308983) (lf 1062924286098440200) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 51129237020685) (lf 8043465042451602014224) (lf 51129237020685) (lf 51129237020685)) (node (lf 12685107357) (lf 7600959373956556062766) (lf 12685107357) (lf 12685107357)) (node (lf 138003407855819) (lf 17248206870) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204578889967) (lf 7453286324582622838798) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 32438747504683) (lf 7822122132363240767512) (lf 32438747504683) (lf 32438747504683)) (node (lf 1468220762757857351) (lf 9371909859828724056118) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777873) (lf 1157554858552557618) (lf 1777873) (lf 1777873)) (node (lf 3391789) (lf 8707610882799672016918) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 22541666230281) (lf 3440961) (lf 108861718052886) (lf 22541666230281)) (node (lf 11068316686594672508940) (lf 6641602569237720039448) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1663051) (lf 9371909862027747311674) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 141303216980036) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 3375485) (lf 111062620389426) (lf 1187857)) (node (lf 16174686381) (lf 7822203199355556839452) (lf 16174686381) (lf 16174686381)) (node (lf 7583965257) (lf 891801246032773128) (lf 7583965257) (lf 7583965257)) (node (lf 9445818464107209818288) (lf 17249026170) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 118208171532435) (lf 918841538447507508) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825639449) (lf 7379535385880762466334) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164807) (lf 1157555955648282638) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812229816) (lf 82472767504396) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12819095695) (lf 7822131135164449013776) (lf 12819095695) (lf 12819095695)) (node (lf 12819325103) (lf 9372080992216517935150) (lf 12819325103) (lf 12819325103)) (node (lf 14832803997) (lf 909818394999078950) (lf 14832803997) (lf 14832803997)) (node (lf 3416479) (lf 111060204470286) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11476787339) (lf 3391821) (lf 93469628776486) (lf 11476787339)) (node (lf 15906218125) (lf 9150404799263056248856) (lf 15906218125) (lf 15906218125)) (node (lf 59928551710789) (lf 9298086866831360507980) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584194637) (lf 1062958374515998790) (lf 7584194637) (lf 7584194637))) (node (node (lf 7674566190327676371080) (lf 878288798419763216) (lf 14093533252) (lf 7674566190327676371080)) (node (lf 1089973376486105234) (lf 9297978754052024352796) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 185823237144659) (lf 747686058225090572) (lf 185823237144659) (lf 185823237144659)) (node (lf 68727597867093) (lf 639585918440816648) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 119307280490633) (lf 1135019269370642508) (lf 119307280490633) (lf 119307280490633)) (node (lf 11585104751533025091634) (lf 9372026945722454507560) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 5973401625) (lf 891801246838079508) (lf 5973401625) (lf 5973401625)) (node (lf 138004481663163) (lf 129751768203276) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 12081004712) (lf 9371729694952907980816) (lf 12081004712) (lf 12081004712)) (node (lf 466977) (lf 7822347327737772490804) (lf 466977) (lf 466977)) (node (lf 17114587355) (lf 1157562554328760358) (lf 17114587355) (lf 17114587355)) (node (lf 3424537) (lf 7305658332095684329492) (lf 3424537) (lf 3424537)))) (node (node (node (lf 112711552835723) (lf 3318163) (lf 8781559997477323096102) (lf 112711552835723)) (node (lf 105015105904807) (lf 9371900836136794882072) (lf 105015105904807) (lf 105015105904807)) (node (lf 1062963875027697804) (lf 9298140911126400680014) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1080994218401956012) (lf 17248632906) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 46731190542357) (lf 918841536568459288) (lf 9224317901636362715206) (lf 46731190542357)) (node (lf 16443154581) (lf 7896125283639350624284) (lf 16443154581) (lf 16443154581)) (node (lf 64327135158293) (lf 1157555955514064908) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135041812513849524) (lf 7748380183268449107976) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12550660235) (lf 1144034165206794330) (lf 12550660235) (lf 12550660235)) (node (lf 9224227824150620029098) (lf 8855247898978539700270) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9150562459341049888920) (lf 801729254424723478) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 139105067180221) (lf 9002758783581515202574) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1384489) (lf 9298113855443775946768) (lf 1384489) (lf 1384489)) (node (lf 2105521) (lf 9298077847537477845046) (lf 2105521) (lf 2105521)) (node (lf 729121) (lf 1157560355573907498) (lf 729121) (lf 729121)) (node (lf 3309863) (lf 9002920916466635718676) (lf 3309863) (lf 3309863)))) (node (node (node (lf 5301854223) (lf 3506545) (lf 11409063978) (lf 5301854223)) (node (lf 3288719405) (lf 7822131141761518780444) (lf 3288719405) (lf 3288719405)) (node (lf 131405532717199) (lf 9372026971011221946454) (lf 131405532717199) (lf 131405532717199)) (node (lf 131407143362735) (lf 1071972170840522834) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 954862087519273109) (lf 878304192522305566) (lf 130855977467986) (lf 954862087519273109)) (node (lf 135801968418983) (lf 7822194193255813709854) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002018649834406036) (lf 78069889245198) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204310323383) (lf 7453376393276635529224) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 85837127663781805736230924) (lf 6420169578360718196752) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091061) (lf 9150512897748741242926) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029675210) (lf 1157559254720086038) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204310388959) (lf 8781451897892126474254) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 102816082665643) (lf 9297861658262689251352) (lf 102816082665643) (lf 102816082665643)) (node (lf 963883583378350274) (lf 9372026953419035902006) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1712289) (lf 1157562555134066738) (lf 1712289) (lf 1712289)) (node (lf 3506479) (lf 765694404588814358) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p32199 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x128c3ab89cb06e201943fc511d90ce036c3c98797180217f42fc83e107b614f42a3854917ee2f7452181430a42104a5fec7950f261e5c60086bd18052fa62fe83e107be2ff2433c7890f2a1e4c6018797180212e43e68b3d0646219c5f44bfd80ca0312433c6bf0a86162c38b84eb10ce22225f4c7950f261e5c6008c0317de352427a8bda8f9b1e643ca86910cba1e5c5f486a90f992fa63c9879718021e546018bdb8d7a3a62453c7a70f891fe60c58ac08f9b06f436d46918f261e5c600879518061af43e686290c5618ec3c9879917fe1e546018789009208fc5a5828b06de08843fb87f90f3e1e8c43b88a70eae17642c985850d222b045fe8be902a644723e6c7cd17b618a4304863b0f261e5c3cc8bff0f2a300c3c485fd0be60f841ea818b1582164c1b8875711421e7c43b92090db246fc3318be1037a126c59e828f0d2948261ea83db05c2035472547cd97b618243c9879718021e5460185f307c20f545d486db0d821f340c592091c952f6e31d87930f2e30043ca8c030f12036c5ed8ba9038a1b041b583210ca20b1c5f0880f0b1e1e84452875697b7189c315879307aa0f34167835f17b648566f98dd9067a3a7a909c609240f1e5c3ca82df0db51f3690380db0c4e18ac024863b0f261e5c600879917fe1e5460183d5079a08fc5a581c505160dbc11082cf0ff20d7c3d18bdb0f9a484435f8bef01e603d45218ac10362164c0bf52119d66377419e8dfaa40f012431d87930f2e30043cc8bff0f2a300c3c485f90be608fc5a5828b06de08843fc85050f462fbc45386bf0b161d5a345d16111111a2634586030d112fa63c9879917fe17f42f583df079a199413c848d16d219ac5f44e4b8f2624942fe85eb240e001c725803d008a348c2448e6708d62fa2907c03f000d48269048ac0a41b17cc1f083d50192062a904c7930bf20f841ed83d501aa033c06482e1028635445d480dd1485481e3c98925000e338c904803d0c42481c0f581daa417010c00352099b6e1e4c1ef83cd008600f46ee8d2304e609245b452079a461e4c2fe83e107be32b406180a11395481635a835b2407035416052019caa11a475851298d5644a28ffc33d227d47f601e8172a3f71e643ca86250cb547e60b28006a3ef185c34151f586b605a28f9c619080947c60fe87ef109547be2fe85f9083947b606b8006a3d7148420251e981ae479e01e8006a3cb158c26051e38f321e54315865aa3c31e4c2e48600a3bf0e4418c83c2a3bb1e3c29e85a90bc510161f28404a3b7469c0bf415591aa05460aa8151000d476619a91d78662070a8d2c5e3234a13b28e8c5e323a21dc28eac4c909f9474e2f1916323a3468c43051cf82a6055c00351cd87d214b2406c79f101a0b1a456c8ad115e227a8e5c1b706ee0e741f151c9819203ea8e3c3a5039e46dc8d551c58d4e183a8e1c293048505be01b800682db05bc000816ca33f1e648cf4ccb9992332c1f151c18bd617b41f151bf8b361172351c7990d4546f606480f6a377000c0228489091a18642014b25964a01ec03c8b04964b2c9403b8b76a373052c003470d87ca001a384c7090c0a1c328dbc313236b1ac415f51b38c1a001a8d8c03700d146be8d187c6a35b0cf415751ab839e0c2a8d4c7a11115469e2f187c91146218a274c5810b5214e425d85e309d2469643188679146214a420c7a510ce178a225c36f08951fee2f384888897163c326822108961fec434884090370c6437583c322c6206c8d1c8af115946862ac8720a33f12cc351519d8c4e19828cdc35105ee466635a82c0a32f286c3608a18a32b189c32f5193837245e42fc83e2a3232234407518f8d5a183a8c6c6350c1d462e310860e828306e40a04d318c4e183a697cd2f1a620f8a6e1cdc31b820f8a8c4c77d0d09461e6c58d8d07c5461616a918383d2070a8bec0f722fa03f28c0c33522f945fe43887f0a2fb155c8bc517b859e03da892c423224a07ea8bcc1b9028945de3038006a2eb20dc42551738c32183a8b8c6370c1d45be1f3863708711dd63c585b30ee945b630b860ea2d71ddc30b870ea2cf18d48b35169819a001a8b3c35904294596316860ea2c71e2c3ba516191461f22410c7910d260f0c43d887d1041225e4258887910e225a8afc039045601a28aec6b10c1d456e8928424a2b30b7c0e251578f321e543c98c6b0cd231928aac24b049e33e25bcc7990f2a1e4c5cf8b9b0c862de28a9c5fd07c20f7c03280c0a2a3109c8a7d12503f9453612481fc8f3b1e743fa47e18f3a1f828a1c0d3000d20de443883691271ad4307484f8f321e548a147b991261ee23cdc6050f2e1e543cd84c109b21b6474c479b8c0a1e5c3ca884f0f36202415682c30db63a628a5c6c10d7e45261569147a27a13028a2c85f109d2136438884ca28708b432e5141818e001a89fc4c3055e44f6427885f101144ee1739136a27303846a8513785ca360a3d5c8930f5544d63cb879509ea1b62899c871100d44c6058912f806a0262896c6eb173944ae3748c68a2531e5c3ca82d10db5449e41d8426a24b1fcc41dc85f107520964498824a2471e5c3c9851f0e0944863cc879317222e543338426a23f0344003511d8c16446e01a80069057225441547ef910e1fba88cc60b0c12445e29084d6a22b1e643c982630d09444e740824b1b49444624f828f0d25) (ReplayFast.packedGroup 6 0x182435286d10cb6016c89c8139018e04948dc80f6a27317e42f5852f227244da917c7970f261874383522b806e4502910c7970f260f6c1e6830b061a1a9430e85290e09486627a80230c7a1e5c3ca85f90bd60f6c1e6922b05be44a40e186db03d61a94186852b00b60a2c74e91398f321e5c3c99220986b032400340238c7a008c7099139245617e42fe84150f2e1e5416f86e10db613d43528c34a27348646534c358bd617e42958793227230d47208e7d0a163a9289cc7990f2a1e4c61d86431871191e3cc87950f2644e43238c8ea45b1e5c3ca86ab05a61b6a5a5c56323fd016e6fb8ea507b60f345a540238c7a17f42fc841d2456008c02d820185be070a02dc3df079a0f541ed9193018e0f940f982df038a1884003840302360774100816f0485008e2fe85f9083a0f943cb87950bd60f7c1ed83d5004607cc16f81c50c421b8436d840309ea1a9429780c7000e03dc02d80430485008e2fe85f9083a1e543c992151d22190c61d8a6f00462d02915c2df10ed48a653686e914c9489e3ca87930bfa17e420e8c3b0042329a912c7950f2617f4911c5f9082a486c61d5221a43a190c646921f8dd231fa90ec7970f2a1e4c64886e91905102e3ca87930bd60f341f081a916721e5c64887890bfa17e42098d171c2638f46bb8c3b031a102c2f1871723522192323c64716b944e63cc87932271486e6538e132433103471e52158f321e4c5358b3f1872008e0118ca6a4130d7c0b451379bfa44dc6dc51e38bfa17e420951398c8619345ad511587b60f34067830e9b5f1b0489c4c4f85ca0a2a626c3df07b60f541e6827504f200d40ed800701da0acc1704c098f2e1e542fc85f30db61b8435484fc980300dc06c800697ff152409b4bfd8c6244525eec5fd07c20f7c01480c497b70d743a14b4b9b5e2cf6186892585ce0a2a31ec9250f261e64626879518a218f474849cb8a7a1c5a492c7930f321e541ea83cd124a196c8f1862722520d7c90a8c08924b1e543c98797189e2f6c62848778f321e5c3ca86db0c12196a433c7c911461ef2416c7a310f520362a488668f9b223c348c87d1059175e11f865c877b0524003428b8f321e5c3ca87930f1217e42f98c0317fe30043e68bdd093e151c9048b3d101a290c0d88325077a2d2c14586450d2a21e43d087bf0bae1ecc09b45d78bae01243c9880d14861f345ee85fd07c20f7c00e8021018a272a2ebc7930f322ffc3e68bdd093e1e5460183bd169619143c4828b0d2a21dc3cf87f706de08821dec7930f322ffc1de87951806175c34847b381b614122ebc793101a290c0d8879917fe249490c804900ce019456089cb0522175c3d9879f0f922ff290cc3bd242f17f42f984649c971e9c3f549258f26203452187cd17ba00740108be91395203690487930f2e30043e68bdd0a8e1e5460187892432249406d80f317520dac1908717101a2222492c7930f322ffc3ca8c03167a0ef490c8ea30c862f8490b9209124a17e42f983e107b613fc0a180d3000e017c7255219967a48243c9879718021e5460185f90be61b045d480f30a09485e3c9879917fe0ef43ca921718052fde2fc83e107b6447c0a14b3d8d761e4c3cc8bff0f2e30043e68bdd0a8e0ef43ca8c030bfa17cc74886450c862d2c5f084650092019403389cb15822cf45fb52179696191474852098f262fbc2f985fd077a1e4c3ca8c030f322ffc3e68bdd242e2f8423280490f2e300474886451696019403389cb1582482459ec32306422cf40de8ba8a42f190c1f58e18a3df033c00347cd8f9a00748f74bf78f2a1e4c60183710b2606cc3cb8c010f122fda904c7950f26300c1b8859303661e5c60087890d7e150c5fbc71717ee222288ec045000d2ff63ca87931806164c1b8817c8f9b0ef43c9879917fe1e5460185fd0be61f34322864316962f84232804900ca019c4e58ac103660a442c983710bae1ecc5fbc79f0f9205f22ebc04900ca272c0d985d68f9b0ef4748469197c2190c74845d7894602ba1dec6910c761e4c3cb8c010f322ffc3ca8c030f1217e42f985eb0cba196c3e683bd0bae177429e85430a922fdc5f78a4309f613f435d80f101e62b0436d83710d4a1d5c29788a102721e7c5f4887713960a4434a43bd8f9a1e543c987971802300c2fc85f3077a1aec35f84fb17dd0ef65fe80db0c761e4c3cb8c010f322ffc3ca8c030f1217f41f083df223a2b040d7859306e2219c3ab83bd06460c9445088a9167a290c3cf87a510ee1f3c34a817f093e128c0248bdd139600ac062511d97fa036c3cc87950d22196c32e863b0f261e5c6008bff0f12447438b8889111622443cf87a10f4a228443c87c32412290c0d88137003a2fa44e5829109461a52904c7950f26300c3c480f101de2fbc5d4858b237f0dac3ab511d864a0c8452180ef17512ff63e687990f2a1a4432d865d0f2617cc1f083d517fa447456080670315447631d87930f2e30043cc8bff0f2a300c3c485f907c20f6c2c983710eae219c45083bd06460c943cf8b3d148621dc0a386950056127c5ee4bfd8f261e5c6008795180617e42f986bb0d7e13fc5f7486786e2164c38b875711121fe645188a08f9b1e643ca86910cb6197431d87930f2e30045ff8c030f1217cc1f083d50f9a2cf4191828f10ce036c5fe911d0e2e2224445879f0f42228443c86950bb2)) (q (ReplayFast.packedGroup 6 0x1e5c3cc8c8d022a044c63f86e905151b4690380068d1706bc163880f0f421f2c0bd44c9864206bc2a480dd026508863ca87930f32323c3cb8c8d0092493453581b10a920c941108bcf0992499426487930f321a2c59b924d14d606c44b0803702a21b440038c23113e054c1c687a9190e1f4c2d781928da31e543c98799191e1e5c6468221179e1b041b589610f1200dc0a880071846054c64385850e561d4a264c7950f261e646478797191a08845e786c10d162cdc9268a6b064a152402489610f120f6c1e68101020e041463f828b09920c3c37186fb0e2622243cf87c90da22bd401b8181000e035c36d8dae8da306c42c980dd1bf513263cc8793249a29ac3458b37020e31fc0808c4f12c217e42f586d1180214ba110c221225208843c987990d162cdc9268a6b12c2132401b800701a20acc92f8d7e8993088426487930f321e5464789610f2e32342fc85f30d7e31dc60084fe8da31e5c3c9861f05fe1ac438344c9859e08821b7c7c1050f21f43f3422184421d443c98799189e1e5c646924d14d60c942a480490f2a323c4b085fd0bf217cc1ef83cd083a104c00e802d0c4202c40ed81d9050e1aec1b781c10456015c0308279000e2bd42c98371072e037c63b86d109fa183c264867b08090e5e0d88e4086df1e4c3cb8799191a4934535854903621e241ed83cd01b60dbc92486e3061d0a1e3c9879904422cfc3458b37189e071c3cb8c8d249a29ac192854903620f6c1ea82e101b60dbc09b92690f820e5c3d18b5b0fce0a1c0f04751a49a00cc90a4397989e1e643c9861f03b61a2c59b8797191a49345358795191e2584115823f072e041c63f86fb0c1e1d4463b86bf1d311d4662787990f26076406d8b3f0f2e32349268a6b064a1524024896101da3134003867b00ae017c63389e10c7a124c00f828d0f690e5e3ca87930f32323c6bf92510ea235e21b7c7930f32258491542218f261e643458b37189e1e5c646924d14d60c942a481b10f2a323c3c4924b01b606f45ad836f044204040638133024a1efc0e787a11736207c1cb827f0785088693781bd189e07ac110526987b60f34187828b020a35da110c7930f322d6c6278795191e25843cb8c8d0bfa17e42f983db079a10741108c390d7e486c63b86210806100427d92690a3e0c3a937c2df2497313c1ed83d505c207ac0de86bb0441487e3c987970f3232342fc85eb1b0614bc90f42218f2a1e4c3cc8c8f16b60dbc3458b37189e1e5c646924d14d60c942a481b1009225843c485fd0bf20f6c1e6841d1872486c3108401080649a40e78b9b072e09fc1e1881d103e1e7c3d087f71116088438986470dc618f4187924b0242001a934c7950f261e64647836f0d162cdc6278797191a493453583250a9206c43c4828b03ba04141c9926913c20a24010926d878604d440f926b911a1efa934c5fd07c20f7c04680c28d171e643c98961006e1a2c930c0d5000d1a2e01b87990f2625841ed83cd24c21a2c1879267823a001a345c0370f261e644b080070f261e644b08037186a1b8c3cb8c8d249a29ac1928549036201243ca8c8f0f12052406b8af51b5e164c1b886bb02fa1a2c3895261806e313c3c98799249a29ac4b0879724c2187c38386a50d5e30d46d7c7950f261e646478797191a17e42f983db07aa0b8427f8daea4c30a2c01b87930f3225849308006a4cb2bd42c980dd1bf6219c09952618f261e5c3cc8c8d0bf217ac93086e918fe047c06b852ea4c31e4c3cc924d14d617e42f580cf01ae360c2979260989f1e643c98961189e498e01b91ee989f1e4c3cc924d14d625841ed83d51aee00dc00380c9189e495c06a82e0a4af1e643cb87950f2617e42f583db079a44a492b830b0db20a2c0858c7f099214b4917852e989f1e643cb87950f262f3c93187950f261e646478797191a1b0406a8c4ea4c71b6c92bc7990f2617e42f583db079a1a9435483130a5e495a930c10b18fd497e082828a9b5f31dc6d78bcea4bb1e643c983df079a01cc12482731735496e06c82e08f6b06c409b80af0f7e22343da525998ee03d45e7525798fe042c1455255830203e2928c0db0f261e5c3cc8c8d249a29ac1928549036201243ca8c8f1afe04cc35f86c10f7a31dc5e7879f01ea1f246fd8af4a49b49340679250a4a71e543c98799191e1e5c64686bf0d8231dc0798bcea4a31e643c9896102dd493e1268db2a49b1e643c98961006e001c1f083db0bf203240a1524b806e481a8d3d1a702f9481e2fe85f3240d49261928713026e2244923c8690f8549166e38e1f0496365a921c041000d49063cc87930c3609bc342523f81da001a8dfce3d1cbe11a474a4dfb86e205fa6dbc6c1237d313e6fd8db707b60f346bf830b189d48f63cc87950cb921868dc8860a47717f42f9845d0192447291cc5e30f7e2234432522d8eae22a43d287cf02f5481e022845ca37322bc3e94e41826e219c0bf4df78dde200c441c8951105008e01187950f2e0b7c37040238c7a1e643ca87930bf217ac26c84f500460f94303860b12c2258c916865b0c86390473e8df7246a14ac752850b12b5008e903802323721b4491bc1eb038548d63cb87950f261a9438287070db6141c17182c3246712fc89e82aaa46335e46fb83db079a0c3c752921985d20a2a8dcd22d243213d4011863d0f321e54910828b240e) (ReplayFast.packedGroup 6 0x29602280a302021e4c3cc89610bf217ac1f083cd014a16ac2d785a918ce2cdc63f81a908fa47b429640a58ac201140ba87950f261e6464780a5184605c439580d5022902962b080a505120354190c0450f321e4c4b08006851301143cc879312c20f541e6835f0c6e10dc11085fd0be608264278464840b0f6c1e6830b0c3e0c3a08ac41f0f2a1e4c3cc8c8f06e2164c0d78797191a1e241ed83d50ad2216c3d487c7113e05ec3a980db0d761b041708bce814b158420f80a302021e543c98799191e0dc42c981af0bf217ac1f083db079a1c941ad86330ad21d0442d86ad0d661ea4187852f0f8e0a2c63f817b0216036c0a18a6a81471e643c98795191e1e5c646837101461e7c45085930f12029431d87570d7e31dc35d87c9035e17e42f9850501b605ea052c2210bfa17cc23280a481db011c00340a581461e7c0528115051218f411087990f261e5464789610f2e32342fc85f307be0f6c1ea83210d761b045e780ed01b613fc17086b701b20e4c66e874f0c8e001c6748243041208143a1439384421e643c989610bfa0f841ef83d5009a01441c940ed8f261e643ca8c8f0f2e323419086c1179e029408a80a30f3e0a2431e87c90b2606bc11089610bfa0f841ef83d51bf63524026805101da0e4e4f08b5b0182483c12143218f2a1e4c3cc8c8f0c7a0dc4051879f1142164c3c486490ead0a2631e88a10f2a1e4c3cc8c8f06e2164c1108797191a1e241ef83d518ee1afc2a187570c8e090c14488530f92164c0d78dfb088a13b2144c2210f321e4c4b083df07b60f541e680df14d60e4c013800713c2011c0268cd1087e332a08ac0a30f3e22843ca87930f32323c1b8859304421e5c64687890bfa17cc61c811518ee1afc3ab863b08ca18f41f586471c4a1b840de8320843f18ec2fe85f307be0f54021804504861184323863c822b0294051879f11421fdc3ca87930f32323c2c9822112c21e5c646878907be0f5408a832103d60a245e78db701ba18ec5358393000e00f4021821f04862d6a1c9c3e107b6036c2fc80cf02850c8605282210f321e4c4b085fd07c20f7c6bb803101820b4e01e91ee8513045406d80a501461e7c45087f70f2a1e4c3cc8c8f06e2164c11089610f1217f42fc85f307c20f6c0de81eb16b6087c14486bb0eae18ec323863d007a118400382d30c6e084410980cf02ca050c21c808d005d0b4e051879f0f921e543c98799191e0dc42c981af019e05f410e8d5c85131e643c989610bf217cc1ed83d505c213fc06c91e6843f1e543c98799191e0dc411085fd07c20f7c06089e100960a24660821f196e07d492e411581461e7c3e48114851b1b0419082c682ff17e42f987b2814b028c3cf85fd0f9217e408a841d0f261e641f083db0bf2036c0a38a6b01ba2f3c2fe83df044203144f08c39242a02940de804b16b504563c987990f2a323c1b88593022306bc0bd40a788ca18f2052c7930f3217f41ef83e1044203144f08795191e0dc42c981af0bf20f6c0bf8c9501b600840a38a6a81471e4c3cc81af04421e5c64685fd0bf20f841ef87bd014629ac2a48325026a007406289e10042107461c40a38f261e640518bcf11121e5c64687950bf20f841ed83cd014a050c92980f31afe31dc1698543014e0c7414580a9861e1a9436c40a787c20f6c2fc814324a635fc1e687930f2e1e6464687890e261b8c187828b243e1aa489a40a5911208843c987970f3232343c485fd07c20f7c08a8c7f0a7a02944f080c5004a2cfc1918cd90f461c52052c7930f2e1e64646811518fe14f443187d50f2a323c2c981af04421e2405383b306460c7459f828b0222045c09c8b370b6a178c0cb80a9014a3252053c8890f261e640518bcf0f2e323408a8c7f0a7a218c3ea8795191e164c0d782210f12029c92981390e261ba41458117166e16d42f187a3032202a464a40a7903a06bc3ca87930f32323c1b887891112029c1e1886307b61e4c3cb8799191a14f44b0878907aa0a340038bf70ea20b8435d8712851b1e4c3cb8799191a14f43ca8c8f0b2606bc1108789051a2cdc2da87b50bc50a363cc8793022e0a2c1c4815f184504461f083db0bf2051c3c987970f32323429e88630f2a323c2c981af12c21e240158c390942178c8ee85b5190e2cdc088818f82c2001a08ac7930f3220743ca8c8f06e206bc3cb8c8d0f12046408d8b3705160c741c983c30f261e640518bcf0faa06bc11085fd07c20f7c05389e1018201cc0c740a78f321e4c1468289167e06f45ad40a3903a1f543de87950f261e646478371035e08843cb8c8d0f1217f41f083df0d820c842648a6b103e174429e85430a8e31fc63b8c39022a0ed408c811b166e0a2c1c983c3032e01cc06089e10146029a1dac2210f321e4c4b085f907c20f6c0a18d7f0da2008a08ac5f907c20f6c08a80eb0285028e3cc87930bf20f6c1da828d01462cfc0cb802b166e04648bc40a78f261e643cb8c8d103e151c61c853d18fe17443de84c914d60c8440e87d50f2a323c1b881af04421e2465e811902362cdc14583930786065c14680a7167e00ac64a481f8f261e643cb8c8d06421e5464786c111121efe3c487168f6b1274903863c8f47218c3ea87950f261e646478593035e08843cb8c8d0f1217f41f083df0dd20a2c08b8b370b6a178c0c88073014a03044f047518f26))) (q (q (ReplayFast.packedGroup 6 0x5dc61d840923ce102a057c01d0f2a1e4c57c81af00461aec3cb8c9101461e241f085fd0bf20f6c53781430a86104c013802b00b6278c5a080490522128c19180af085e1edc2908869190622444e5454387c20f6c01185f90f261e545378143003a150c57c86bb0f2e324405187891876151c21780d30b562d0414783230e2e191e447887d0fce07922e8c03b000d16ae3c9879514de2f444b18025000e278c3ca8793006e33640de804b16b910be3ca87930bf217cc27e842f18f1150e01182c3181110be6a48e1309ba39da011c02322b1017e2bf842f1869008e02f80230f2a1e4c4b1923a8a7b1e543c9832080bf1e4c3ca802300be0c864b18c34863b1e543c98797192217e42f583db079a14bc1878c8305161ba40878d82814b164c6fd85ab0ead016e02d80a5063a008a052c0a507ca47bc19044458a42049a0bfc7990f2a05fc31e43218be6016c1ea83e103160c8418e83e107aa17cc0c587990f2a18f4331864719ba191c73e8d4d0f2617e42f984fd1c321374577805116b10c8602d80a50f321e542f583e1079a035c18e863d0cc6191c66e8e19088239842bc816b088a06a218ec5fd0be6117423286292479016e05286bb07ca1e5c3ca87930f1217e42f985eb07c20f7c1ed83d500b6090c31d8c350316001c06780d70e9e050c2a18a0114da29bc2c983710eae22843cf88890f420a2c190831d0a5e29942e8853d0e251e861f280a5186a001c06780d70f411d3e05283e5186a001c06b80cf22521e5c3ca83db079a35846b987a305160c3c102874e8f4744a46b082e3064244ec6ac862103b606f4604454387aa0f7c02d83e5014a30d400380cf01ae17cc1f0818b048618ec35d87970f2a1e4c3c485f90bd61e841458321021614bc6418c810a862bca3d0d1290f2e1e542fc85f307b60f3418787518d4a13f436c474f8d4a48d426c86d880b702941f28c3500b51b462c98371245916ae45488690f9d150e192880c814f1a94307405b814a0f942fe85f3225208b42a1922105160c8402d80070b56029a2e8c7970f2648a22d5c0cf01ae44e22a1c0a5045a44a41f287970f2a18842a1863d000e033c06b85ab0d4a1b6c30781bd040607622d5c0a30f2a1e4c2fc85eb07c20f6c1e6852f2462050c1878643051648746418a6f0216360a2a1c22d242d13fe067852e89931fe440e444587ca17f42f9847d086610e4218c62908c90f0e1f280d30d52445a146c7950f260a321dac8ab032a0ece3d387d884431e643ca863d0cc6191c11043218d4a48ba10fc1eb083907263cc87930c321a0a052c0a30f321e5c3ca87930bfa17cc2f583e107be0f541e6821f008a00f402180c1014a062c903863d0936088443b8663037a196c8fd91290c061824313848d04f20d7c0ec922105161c1c0e481b305220c840268cc1198a0b9c673432181461e5c3ca879315ee2be45678ae7154a0c741b383890cd620820e4c793135226fc0e48daa84431e4c1ef83d519ba090c110898f00a226c2110c04d009e2a5a08acdab1d3a0b9c6f940a58bfa17cc22e802281470f5411085f307c21e4c3cc80a315ea062c05281150045029611087930f32028c57a80a5241a1e546478961000e054410f815718463a8c643872b1d660a363138746822b48344b086d0814b0f5411085f307c21e4c3cc80a315ea062c3ca8c8f0f2e323435f86c124b1028e11087950f261e646478797191a17f41f083df07b60f541e680a302020454062919313c229ac052863d009a3254098801f19722cfc0118ce30d822f3c0de817f8cc6191c66e40a58bfa0884052817b8be6117208ac0a5044217f42f9811508ba18f208ac17f035e1e543c98799191e164c1b8801d022a31dc146817d02f629ac3cb8c8d0a920c9414480dd179e028c080822112c217f41f083df07aa013402889e116b603041908243007e44a40de800724ae09840ec820503a90c863c98799035e1e54647859306e2007408a8c77051a05f40288b5b087605ec5358797191a1524192828901ba2f3c0bf86bb014604043c483db079a18ec32d8757225206f430188a10f3e222438986e3061e0a2c0ed82e905d636420bfc7950f261e64647859306e2007408a8c7702f629ac3cb8c8d0a920c940bf8288851b1e4c3cc801d022a31dc0bd8a6b0f2a323c2c983710f2e32342a483250512036c2fc85f3051a1aec282428d8f921e7c44487930f32007408a8c7702f629ac3cb8c8d0a920c943df4289835e0a220bdc0a302021e543c98799191e0dc42c981af0f2e32342fc83e107b6050c07980db179e05ec3e587a1101e0a3208ac7930f2e1e6464685430f2a323c35f80a5014604041b88593035e08843c485fd0bf217cc1f083db072629ac0a180db02f61f2c3e787a10f4a215445484ed0eae117431e8023088a338a052c0a302021e543c98799191e0dc42c98797191a17e41f083db022a00740528c77072629ac0a180c906410e4e2a181af064a037c144c13710ce05ea052c7990f26029464385790f2a323c1b88593035e08843c485fd0bf217cc27e84fb01b61aec011817b08ca1f3c31d87a511521d5a08ac7990f26029464380450146040411089610bfa0f841ef83db07aa0f34062919313c229ac19080d502ba2cdc0828107051631fc18782050df6183c3148637086210b41218c67012e18f432380791a35) (ReplayFast.packedGroup 6 0x127e3cc879307be0f3434486830c3609ca0c5c5fb0bde0df40c5449b853a0302237c66f084620ec439443d8b7e1e1a217c5c50a5510665b3912d1719105e20b85f70831102e1c28766881312b42cb8600876b1e443494397896a03021c9c6d70b3a1d921c6c1b703150dbe14e824286db0dc43aa43238b0a1e342d781ad06ce1cac1c683b50ea902b608d832b01590c86312868c832f178c4308196851f477c26481c98f1a162c364875682ff1aa41f480cd09ea1352097c03b086502b62a8814280b302dc0f7803080470f541ed85f30bf20f843c9879512c6008c02c817f007e04bc537828f0a0a02b40e48c7903162be4071836d17a10a3e3c9879500b205fc01f8320825f01640bf803f0f2a1e4c4b1812f186a072602c817f007e1e543c989630646001a097c0230f2a1e4c1f085f90be60f5406d8505015a062c097417f82fe02b402c80350a7902b602c803500e61e543c989630146072400e80b1000e278c1b781b30522128c0568af90f6205440a48153115e309459c8c8b0fa60e342d781948393008c1ed83d50f261e542fc85f30a0a31e43cb8c9103921b0c5e882e100b200d44b1926083931e4c3ca83e107b617e40a38a6f0046258c6568d510262498c6bf417f8be617f40bf845d00b201040e4801d0f2a1e4c4b18007241a0a3c57c436f80461e543c989630bf217cc1ed83d50a0a31e419180e301be2f44537836d97ee0b82191c7950f26008c2fc85f30a0a31e43cb8c9107b60f546a88d3d0d86136c5e8925b1a890a3e01187950f261e5c64883e10bf217cc1ed83d501aa033c06481430a0a0b845378c7917a216341b4839282ff01643ca879312c60f7c1ea8c51051e090c5ae817f00a22be490691e6851f1e4c3ca8c510f320a3a110ce95049636aa0e4c7950f261e641f085fd07be0f5406289e3039231441108243051f196c3148e5f1c26110466c42218f261e546288b5d009e05fa0e4c5fd07be0f8406280590f2a1e4c4b185f90be60f3422e8465008218a4912847d0132072413a8621083a1002105c5fd0be60f7c1ea824308c208820a2c261042904be63c80df15f1047e30e836c815f00e400340598f2a1e4c4b183e10bfa0f7c02c80c313c60a3c0578d170142498c66c40af851e1e4c3ca85fd07be0f8402c80c313c604bc08f89630bf217ac1ed83cd028a06a45378b390042007c61d8b4106460fe463580af00f233c40828c032356073c06582cf04e6001c10591c686471e543c98c83020e35da147c059194d0636315884e80b304bc06d87950f261e5c648801d00b206341478029004e2d045378323081206c42a4836f026d0a3e3c9879513c606cc02c828f031a007409780db0f2e32440518789072e1994349887b110221f441187c10fd610245a0802b14de0c945ff4409864607921cbc11f025e1e543c9896307be0f341cb81eb0c42076413c804318690e5e74a8d170f2a1e4c1ef83cd072e36aa02cc01d023e0fcc01187950f261e5c64880a30f120f7c1e68c3b093e151c2078e99105e21a443f8d1700b2278c018829103d61a4c6d58665072f093c20440598f2a1e4c61d812f07c217f41ef80c1072e1e543c980230bf217cc70984fb00b231e21cbc7950f2604bc4b180cd02dd01663ca879312c60fac26d8c511cee01648b4412f80463a646a4812f1c250db63579122823f17f408f87950f26488a147c01d00461e543c987971922028c1f085fd0bf217cc1ef85dd0bb2128c24d89e318a20304014802700ca018c0248b4114de2d7457c832306da0e5c06f842e823f478c08f418d81461e543c9828f05222d0401489e2823f007401187950f261e5c64880a30f1230ec24f8547031a047c53781391d32345c71e8d49025e1044417886910fe102c349911105222d0401289e288171e543c985fd0bd61994238848f18d504be01187950f2617e42f984e50815047e3ca87930f2e32443c483251876151c00e818d020206c409a87c310d2224438a86e30146127c3e288231062103c43589630bfa17ac68b812f0bc610f42378511167231ac641811f223a122221ec7950f2617f42fc85eb0b6e16d42d78c6b1906322c244831d8af214aa097c0a30f2a1e4c61d849f003a1e5c6488547020206c419281350f8a208c41884110f121f0c43488910e2e04bc011896307c217f42fc85f307be138463c8505018e00bc00380c100b200ec628843d1cbd06363ca87931876007401183e10bd60f340d48b39063a29bc74c8d171aee0634271431d87c217e41ed81430f2a1e4c2f589630bfa345c71e80c9000e011418e44e3835a1e543c987971922151c051849f00461e242fc85f30bd60c940838c830a661b8c38a888b1122223443488650f86178c09b84e3085f036c205c50518f1102613d8b9e863b397c244846b18d502be3ca879318d6028c5cf866b0f2a1e4c6358799173e1a2403d8d1e80470f5401185f307c202bc0c580370f2a1e4c3cb89630bf2001c06b8149019e035459c8751063902be3c987950046258c1f085fd0bf20f7c1ed80af028e10745378c3b244e486c4f18d49085e329c02d80c3026200d48a18d76815f1e543c9802312c610bc0578177806e47b2057c7950f261e5c64880af0a920c9400e8af9035e1aec3c48717112221a43e181350202008c2178e131a92258c2fe85f900b633642098e3d01ae)) (q (ReplayFast.packedGroup 6 0x1faa3d4c7950f261ea460d47eb8fd60b02407c35704290946105860704a2150c8f787ff8f2e1e4c2fc85eb103d1fde6d98df905ca35f23e2cdff05ca3622128c2510c4516be393913e84a30f341ed830d1a2e08840fa820b0c061e642fc85eb0cca09a410a853d019e05940ad80d70a661f54145825107330e644078e4e87331fdc3e2425196ca2fcc58e8bf107320a140d685af032a09443eb88690ffd20866348b7f0cd2318a3dfc7990f261efc5bd481f840a14b4384481d97ca1b9c62b480f9c6e143c6b447f78a16144c6b9422184421e4c30286030f2a1d043a1820b0c0e47e23eac7f71ab244dc1748d90844308846ec47c59d1214346c147b38e62225c261449f9ab214346d2431d8fce14b2110c7b50faa127c10586070c060f7c1ed83cd0442188430e8275061a0c7440687a3879a0f6c1868d1f19ea349c67e876d12490c7630e86210416181c30185f90bd634b43d18eb508fa106421c87bd0af214ba110c3cd07b6088430f831d0fa60c3a18ec49f0faa0f541e6835f04423a7c30f85f90bd61f1440787b307be0f3413c831d1a4d203e24f87d507aa0f341af82211d3e1f1430f85f90bd6203c3d9c7b30a561e6c3e1c7c31d39203e2fe85eb091e33f419e880e8f8b187c2fc85eb1a3e1f143d9852b0f37033c0cc812c8443127c3ea83d5079a0d7c1ef82751d3e1e5c3ca87931be6088419e8b7516e62dc43938b6d0af239dc8a5879a863b17e42f5876d08320c7438947b38af21eca3e2cead0bf217ac29987c4901f17643cc8793181e19a4609480d88fa10e404e815d000d1fd63fa8731103222723eac61b0c2e186440687b50fa9203624f8d170f6a180c303820b08fe10e42b0861b0c32185c2bc8e9f1d3a38f408a8df31cee0cf4285913e8fef44dc17382eb1ac11fae18987e78416181c88f449f893e37623eccddf07be0f341ed83d5230e2cf46e147d59bbe0f7c1e683db07aa461c6f0835f1b860c3417387d30516372c6ef87950bf217ac6ae85330a262f543948bf4893f127c72f46e99cd638cc3c985f90bd61ef46b785330a262e3a24fc6e91a2e1ed424f47cf96de1ca45cc47c18f2a1e4c5c18b810f6f1ca43939150893f082c1ef83cd093e187c13a85fd0bd6187424387bd0f2e1e4c2fc82050e12150c29647a39d62092c6df46e9893e082c3038d170f6e18843d186e91d3a1f040e992610f9d19c63b686708f9f1f4c3e192010f9e37fa3e9c0cf0a791f3e72a85f90bd614cc6c487c98a260ba45f247c18f46188410585f90bd60f6c1e687bd0a6610643da830e88331e5c3c984188dd3188410585f90bd609143de85330f823a743da87970f260f541e6835f040a1f142ec876d051631a43748c5a8f8b391c6be8df90a260cf41748bd48f873a546bb8df30eda48623e0c5eb0bf214cc3cc87931d623ad472a92011b12144c3dfcc5b0cd2315220cc4190f7e1b9c3728b648f7f1e4c3cb841905161ba45c747bd833202723dbc49f1d3e082c3038e9d1d2a1db4930874e8f4f2254436474f87b60f34186811505151a4e2338426893f186424f86170c363a7c349874f0f4e1ed606a853c8f4f0f6c1ea83cd06be1e9a3d9c20b0c0e18142fc85eb01ae135c0b981990a651d3e3ca87930bf217ac19d833d0f42150c3a78de91bfa37bc295850b0f5331ec3948c7c8f4f0c3408a87a58f2a0a2c5eb872717b11e86396872b00451d3e105860507b60f3406a82c102e6066418946938be617ac2bf854381ae14f6105917689c71184630872918bd11863ca8793181a304c3938c1084170f7c2718073079a010c29e82790416376430187990f2a17f42f98037008a33443a88e65049a1a4c32e84611cc22de410e85428d27010c02283df0bfa00dc30187990f2a17cc34947138f26008c5ca872b16e91af63cb879300461af45ce46d78cce26f403c8b0e8a872d1c3338b448a7b138c0398043008a127a105c4e300e6010c6ec86030f321e543c983df079a107c3d0849f04f200dc29e820b0dae19743d287130e9e09342a18b8317021c9c5be47138f261c4c5ab420b89c601cc1ef83e10bfa00dc060853d079a010c20f849f04f21e846ec86030f321e540ab81670dae197410587a50e261d3c2a187a7049a2daa3d3c1f70e522e02389c5fd083e17cc230879916a22d545a286690e251e9601b85fd083e17cc30187990f2a197423083df09c601cc1e68043093e09e46ec846d0f4a1c4c3a7824916851e96236846b1b66188472347a38bfa17ac30d8621090d1e86021841f007a1d423cfc443043a17723a8c5fd0bd6127c24644e3807a138c0228d0c89c700f4271474f99be0874750471399be110c75044e38dae107c0218dd907be0f3424f82791a3e00dc30187990f2a197468d841f0bfa17cc2718461196e092c10e844316851b5e01b8043083e180c3cc87950bfa17cc1ef869387aa090c22e865a8bbb456c0fd45d98cda19ac05145ab936a2764040899a89c717f42f986030f321e5432e84610bd632dc6868cf51a36186c3108443091a347c684846909c5151e2a389a3010226ea2a3c07900f62c322a1cce90c061e643ca85fd0be619742308ea90886138a29ec6050c061e543c9874302ce1d02288c2cf01f9138e31e87990f2a30f43338b510c8a30fa24fc6030bfa17ac24f8619091113865bb8c2f0cd230aa264cb2513a5) (ReplayFast.packedGroup 6 0xe6442787a1808e0f9c8f7474f8f4221b43a7884f008e17e42f5852b0fa617f43d9821504c2123c44c879318b611c468b47b3808e0f9c2fc85eb0a561f4c2fe833b112a123c21c85610f6622663b680151a4d1ece3c98c5b08e21ecc688489580fe21ec439d115000d1d3e3e08db90eda1d3a427c86d0bf217ac29587250f821f4c2fe85f30dd3121c2bf884f0dd20e6402180cf112a142c4398e5a912b17cc2f587250afe39ac439c46910e6001a429c04304c21ef2374c5fd0fa617ac2438853041217642348d0d1cd6010c130876d0dd1213e2f985eb0e4a15fc2fc852b109e36842348852911747bc18747a18f8a1e84023887d87ce498243dc26103b91e862fc85eb0a561e841cc82fd01a2010c1ab8877a3660b023d0c5f30bd61c942bf83570f51138e09286fb024d118623087a109c521ce3ca8793128a2524393894a90e308cc22e486d8fa63a52430c0a30f321e5443044e38f2a1e4c2714861981e1ca4632481d81ae010c1f480068fff37e41738eac8fcf010c93047d380fe2ff43e2cdab0f83006c71e47bf87ce1e8e03f860e8ea31e543c986b50f451af63ca879316d62e0c5c08b630e521f146df4543963a01e44e4449f966601dc4ee43fd8f2e1e4c1fe912b05150ff637286eb17cd09467358eb50f82377a105c579087101fe2a1807e840b21c444c407f80fe187474e807f0c4218741028073079a0f7c30c827b04a20ff443d850707b61064186820500fe188430c83fd10f609442838073079a0f7c13d861d0416181c1ed8419223e0c4a1fec20b0c060814039807f0c420f341ef861904f6085412885070c3a18143cb879507b60ff46d5824f1d3a106418682b110c21b6c74f8e990eda1af2128c07f0c3a082c30385f90bd6094400384ff040a188430c887b00e60f341ef827b093e21b21f0c3e10bd60f3406781a8893f08140398621079a0f7c30c827b0f2621ec5c7861d0c0a180c3ca87511d2a3a743b688771d3d094612884670416180c102807300fe18841e683df0c3209ec10a833b0c3a181c2fc85eb093e14bc1fe846d1cbe39dc21c85610fce37cc08a913e893f0944102807300fe18841e683df0c3209ec3cc879307fa17645c58667171d0ff61fe807e84a3082c301820500e601fc31083cd07be186413d82150c3a1e4c12883fd1b563a741278b830eda0d7474f43fd8c323a52128c20500e618841e683df0c3209ec30e879307b60ff46d58e951d3a093c20c8b8f061a1db44308e9e80ff01fc30f853d0bd617f4102807300fe186c24785f90c3e14ac1ef83cd04a209e424f861b0f7e3a52128c6050c061e543c98bdb04a11f0e4df80791621127e71e84711d29094603f820b0c06127c10a81d304a2187c30d87d30f851fae3ca87931816316c4458c588b5f207462d449f80fe187c1058607093e47bc1cc449f8bf217ac03f861f0a5617f410280730c36123c10586070c061e643ca849f03a607fc32e85af041247e421c47c38f863a7a2d7c7970f26316c62b8be50fd61b9c752449f84a20cec2fc85eb00fe187c29585fd040a01cc30d848f0416181c3018211093e082421a843922a6058c436807b0102268224fc7970f2a1e4c62d8c5718b21efc7568df91d023ac437385ae84a3094403f431d8f7e21f4758407f80fe0c743e987fe80ff188c18e807f040a01cc1ef83cd04e60f6c18685f90bd614ac439849e90ef15f43a042219caa088475a484f90ee36e203fc7d300fd1fae3cc879518aa31643228b52893f106474e407f893e0c741e683db061a17e42f5852b040a01cc1f087d503520e641028b65163a19fc03f8be4893f1f4c24f453d9c7a3a742858e76893f0e6410280730bd60f841e681a9063a1f541058603048a08441ed830d0bf214ac2fe83df0a7a08ac060431d8bf217ac18e82050fd6185c427887b00e60f341ef827b0bd617f424787970f261c24180886d0026127a445c7291d3d127e24f8d9c90db1e643c98b7b17162e3c3338e94909f081403983cd07be1fac30b827b109d082643682091c8d1fae3f58e9c90fb1e543c98c5b18b21ca41ab8c0a90f721ec124824f1bb521ee9278d8c8fd71f9c3f548779b3a142c6d247eb8fd617e42f5852b07b60f3418983df079a08140398273083221ce6d582491bb121b623684711c65218630286030f2a1e4c3d1c3590e8514f64e48077163908862858e8c841311ac73242058416181c68b80070a7a0824310861b0442082c30386030bfa17ac1308211042a0594067815b040a027404a81d5090e10dc0f58be88a7b082411082518416181430180d506ae08540e982c08413088430286030f2a1e4c5ed853d04a2187430c8221041603543d1886102ba21ac23e80970416180c303886b086a17f42f9816504260194104486b8be617ac06b857e90c3082c430886a8f471e8c69647a58f4a1e84436486b8c32187443583cd07b60c3406787d5051621cc6df876d1b7121ce1e683db061a1f5474f828b0eda005c6c1486d8f2a0a2c3d2872917f521ae1e683db061a3ac46d98ead1bf23994173886b01ae3a02435c28b0f2e1e542b18bfb17f21ca4372913e90c311f48b747b58f321e540518c850e523082128c7b504a1214e3ca879318b2316c3938c528f531e543c987a90f42307c3938c1c909f082c301880e903f1db439847eb86ae18141ed83cd01aa)))) (q (q (q (ReplayFast.packedGroup 6 0xb445fe90a68fbb1f7400d875a839b0b9c0e647dd8fba2d125a9c2e705551f764ee8b528fb70b9c0e687db0fba1fbc89981f913760aaa5fec2e7100d2fee2958126887f110c21f8f26968f136c7e349b18d6a0b345a348078386070416182170556201c0fc475b8c761d6c4d84bf98aae050a5fac2d103851dee3bd8bf517ef184c85f4bf58c761d6c4d88bf38c262fa600d90ae97cf12a4200477b8ef643fc4ee861122011dee31d8be913622f9c3bd4bf1865e07ca5f4c63b0eb52f9e30c8b5a97cb0b4415e477b8492184c12290c90dc63e2c31684830f7a10043bd840490eb0b5c0e14747880e141c201466f861a0492325c74710791906320863f0c9619bc0fc879d10e92f6e12281fc97b31d243a183a908792f5e1bf876897ab036415f4bcf83f6201c156431581ae1352188c315078e0c425cfc4b30aa6104a5cdc6b309ad2e3e0598068952f2a5c2614b8d89521a7a586c8351072220c899884d161a1bb25c5c42722ea13025bdc0091e8d2de60b581b7031218025bbd175084d1906211846f107a19043a3c79d03f11d163a386090e892dce01e87bd0f8a06642ba80950956121a1fbc46907ed2dc623387bc8ef71a342a6877b0a5d2db62b084268d271f1434987bc961b1c445864b67849207e25b2c1eb037d2d7691b81eb05ba07640ed83a507c51d6e3ad8b5b8c2643225acc19901292d1e1a382be8eb71d6c5a24af786520c3a3adc62d16ae2d1c58e8b550c2642bc7098e11167e1d6c2b084c31092212c4418af7106e09bc213846b1f152cfe1a68b3e8eb71a9c316874b0e921df43ad83e296af0b5c8c14b558a162d4e30990ae968f27745a2c6130c22432a5a0c4b101852cfe1aa83e2967b157407d4b3985b6071259bc839226626d41554b338b4a0e141c6488991121fe43a94b1d8c360974587c1e703b12c3625f82ab09b20b0c36e4af78c3607740ec82e30dde1dac346868515eb12a415186a295e7142c287901e95cf109c283846708092a5e8ba842494db09bc0ec4a6b89be0b1491949e380123b5a4f0c2170389277631683e50c3247124e9c3750485272e16889c98d6a0d6c4dfc0d5057d26f60fd82ad1377085c4dac2c3038926c683689a98c26412a4b0c037019206040b8494b87ca498a4a4c6b501a20b02457c68d0d27158434948a38dde130c3b585610e95017e2cb805e90370e5440d488d835e476a36bc66d0dad02960d780a490d30ca48e346d1835e1b42432c03d2375217e1048dd884170114105436d8f1a0db242ec78f1b6d208e01b8c348f230ca48d547178f1e1c5a38ac78f0e2905f60d7817c82f306bc0bc47718f161dc23b9c78b0ee51dbe3c5876e815706cc05546958f221a5209bc1b1026d04ce0d88132826b06c409a47538f1a1d4a3abc78d0ead1d563c687548fa3208c3e8482f90d2217240cc869105d1f5e43487d69017206440547af90321eba3ddc85f0f751eb642f87ac90b3223442c4855911a2152408c88d102120fe451883e9027228c409485b915e216a2f1c8650bc5218e43185e2928b1e6403f87930d0506460d68190832706b40c94195835a065221ec79308790e4e3ca839291431e5c8d0440b8f2a102a24dc1bb09350e5e0dd8396825f0f9c09741c986d6072244cc5d922ad03160dd80c4817f06ec05f40c38376030a060c1bb018110d61f38434835306d40d446a18f321a8234fc7990d3d1a763cc869c8d371e6434d44d387d2134a268c3e909a1133e1f484ce912b1e44888440387ca100a1ffc3e507fd10061f2840089ab0fa426a44d787d2135a21cc3e70871051e0dc8146828706e40a1443387ce10ca21bc3e7086d1da63ca87688e471e5c39147878f261e1a390c7970e411c7e3cb871e8e3b1e5c38e487381a644623c2c7930f091e0e3c987828ecf1e543b347658f2a1d923b1c7950ec51d3e01c874e815b06e4056486d808e45ba3f2c88d0fc9214e157880703f5213e15781fd100f45fc40347fd8332025a3f5c619090610123e9c035016201b23e2c0cf033247f23dec03d0f791d4628586e98ac6124621391750985122e127824d207509f624885e9091509de13b83c904f90ff61fe85d9083116be354860e873322bc3fe4209841238f20a2c03f0289082610480151a2d0826104807f0f8a21ec18480191aed08261048637008e0f9c1cc85af087215f474f45af8bd616bc104804707ce1f4c2fe848f112a1f122d7c3990ea23a7a104c39900fe08241f482211d3d0c76069830e844318d42d742098442214c3e08399109e17f43e985eb090e1e543c985f90a561ba41048e9f0c6a010c1ae87430c1a21cc1fe8e9c84431f041cc884f0bfa1f4c2f584870bf21d4475a8e6f0442480435b80d906ae0b0417e85331b12144c3f5422187321d4442987c1109e17f43e985eb090e17e4295831d041208841ab87ea8ea318d43a8431d8bf217ac29585fd0fa6121c01f826122ce39bc11092010639214e3e08399109e1f4c75887d30c6a1d4437480151a3d1ba62fe87d30bd6121c374484f8bfa1f4c2f5848700fe17e41ed83cd1b6636e46d08dbf08d218d43a8830d07fa14ac3d9c3e90b5f1acc30743fd87fa1e5c3c985ae873320741cc474f8c5608cc1094209841211a468646e980fe0f6c1e6887b10a60c3a1ccc7250f821f4c2fe85f90be617ac295886d073218dc37443998e9e) (ReplayFast.packedGroup 6 0x486187872507aa0f341af807f0bfa17e42f985eb03b207ac20e84010806123409181210a4215fc8fe421f80fe1b8c3b6828d1d32077430a821e851b1f04146922105160a443ea428d8f8201fc1ed83cd051a0772266c6db2421106602f87c1245e01fc3c987970e0a141c171811f18721e643ca84191d0237bc19e884f10a60abc2ec82171012198c41d843b084510662b191ff1bf2130c4258837084e176489043e1972e1e643cb879310410a464a5805a80bf017c709428d80b6252c187421f9b2e0f6c1e6830d124a379208ac04306ba085204cc7291725017e08a87990f2a182432e865b0f820f9431d87930bf217cc1ea8c61083e1154406805f0e4a1acc27d8099085210ac23e9153186a0e3410f8b89170e2a7c5c289b90b0e0a442d6882f0ad1087e10f8e8709ba354210fc4db09ca351204cc05f18c2182404c873d17b902662be828c80bf06344068c630f2a1e64304865b18c2115408a87f70cba1f041f2807f0f260f541e6835f00be06f404c821f07c2101437d852903ba1af45cb84192422133401186c116c113363cc87950cce2e643638b5e88331e643c98b6f16e90f861ea83cd06be10a42158007241a0f840b6421f8c120f9403f86b9043e100c20084cd18b9087e2fe85f9043e0f541e6835f07ca0f6c186820b085210ac1fc80070832034c75a87d50f49017e63183d5079a06341af87950f32182432d8c61022a1f041f283db00be1ae40e182e1019a447202fc07f03b2017c20184010df614a42148dab1d3e37cc6bb82e50f49017e08f807f03b20f943cb87930bd60f6c1ea83cd03860b8402f8c590e12101462f830a98b318241fc8bdd808a10e2406cc630f2a1e64304865b18c2115408a87f70cba1f04406809917ba08b403f85fd0bf2315c0f581dd083a100c37d8c590a421ae25eec7c118c21e543cc86090cb61154406809918c60f9403f85fd0bf20f6c1e686ad17ba077418781eb083a100c200812118b92f763fb87990f2a182432e822d18ad026603f804108fa02645ee8400901b01fc0ec8c610fee18243e083e5031a315c020880c98c71f046308c630f2a1e64304865b08560f949304c5787be0f6c1ea83cd22aa315c8c34c679bba09346914c659bc21db46ef4c6398c2011435b85eb0bf21ac43e0807f080a14bc068870c98c31e543cc86090cb617f42f985d708b92dbe3338b6e98bf031c62ec42b000d04563ca87990c121a9435586a70cba085c03f8c5d05c6077408a4c5d9be63a7c61e87ff831a37623fbc7990f2a182432e82170f820f9461c807f1c3e1fdc3ff8df90c2a3aac0c691c51bb630f475847ff98721ffc70f47f79872387c3e0807f05c607743fb87ff8d56185475547f79b660b8c3cb87930ffe1fdc294870898b71e5c3c9802319121b0435f9147055531662fc85eb07b60f3418786b70a5d05ee32d85fd02f5315e126824b19e9315615881c498a710ec33148b5905a22d2627c0d506bd2e060f581d8913322643cc86690e4e21846278c5c96d71e545c0879317061ca43938b6b16fa313e4358b9d82ce001a5cbc5d90f321e5c3c98b970cce2e72626c627238930fe61c8e94987b0cf442947c19c7a1f0461e81eb001e329a61ec01b1b551f063e0807f03b236aa61cc07f0f321e4c31286848947189434142918522128c43f8694984b1a043c34c23865a1c825b9c38104852d5614c869e92af09dc13c829503b5200e6808d030c011cde00680171da10c56359857b06291a7604e8097052e0312349c00d1e01190600680171da518fe5fb8613184a412c5a286a70eb62fcc7c586650c76107c4e590930e6e1a4c5aa90af08d2190421182450c7e1a7430382d3202a0ba40058803128f07ac77a469d96ae384c70886e303b2079c34e8c23167e251c4ab8b730b8614d2349c613168a2fcc7c583e50c421a4c12d8c239c2638441698b57202a2d74586c00b1de91a4e3108e131c2207740ec832903d6079c59f8ef500161a4c80a47378c262d144e59093184a412c353875b0e6e2d548578b0d08d2003c17186411dea09146114737907a1e743098b451396424c612904b0d4e1d6c5f98f8b0c421cdc122864103f2119c10e84051e5e141c4a58b0d05d2405239bc3e50d4e188430788392266272c8498e131c221b8c0ec81dd03d2079c1718b3f161a0aac283850f0586100c80a88a10f8a1cdc36d4c258c261d6c125864108d242bc1f28b450d4e2fcc7c589cb21260b9c427833b184a30e421285610f8a30aa61cc6130496190423490af08863cbc4a58c2b802e4052612c2e7161a143c1699014984707ac0ea4c21883a17a42974c1f8382070c10b82c3179d30762e4848695e735dc6ba83e29147067c135809c9007070c16181c1042e201c42982ab048a0cec401880903b2220c8a286030c422bcc4514c1b848a119c32047af80aa1ebc41e4c138d4e2f925f9c46d049a19025adc551028d1d6e3ad8b5a867f0cfc2b3882f102d26a616192368eb726a43ad861917e530462bd80d717351d6e3ad8c0f8c5a1eca606c2e9055d302e4f081fa98070a6c12149a98eb626a45a2417787d205da4d4c62d07d2471430d89a898030fa48f44bff807a02625fec37b05260f8a3eec61908011d6e3ad8bf68fb7335c66a83e28ef718b413691888eb71dec3ee875b0c22442c5fe81df0fb6272c8534bfd8386)) (q (ReplayFast.packedGroup 6 0x89c108468388fa10e2325c5b90736474231ec2e30a0e29aa2fec6ad231917e617081c48be7035c2bd816a8bd718d41ae82128bb3221c39745d7910e1fbc0fd864d0e5d008e0118e910c26384a2dbc03d0ff9045631a81148a7b14a418644cd867a213a251c52109ad118617e812487bf00e403643d5807e08421e6c037030201ba145c181019203f2128c0450af210da10fc04704250636023821482f708ac0e04121809a469a02dc1eb0065008e0908e5f0ffe016c312817b04a2119c01182450f321e548fd853d0cb9016e0c6817b00b609442fe81210bd6123403fc3e505a5016e011817b04a217f409085eb091a02441f28007043e1824313817b07aa008c14581cf024201fc02d8407080609442fe85eb091a1e5c3c985f90e0e3004297428b85160484435802302f609442fe85eb091a024c0e0823f241a05b2128c05b080e01fc200417b84a213342518121237e05ea104c1eb038105ee01182450f321e5442f85b710be094401183df079a082426684a304f20914305862702f6085c0fc87f31d3e20ec213856108c20a2c8f3417b8c4e182412884cd0946008c122807f0f321e5c3ca87930cc610ec21188350f4e07040e787071d2a05ec74f44cd824217f42f584870912189492042518412008c12287990f2a0f7c1e682750c4a128c8fd865d08ce10ec10b83db10bd05ee3388e9c80b701fc2fe85f9031a384c26683e507aa016c23384a3080a100420e85d702f6001c1288609043d09463cb87950bf217cc36d86d9247e47520bdc02307be0f3413c8035010a05ec0f5921304a202b4016405b80b6384c2ebc6151d31016e0908e5f031a376402d88271c261e643cb8795043e182436c84d907e210ec2208663047e336202dc023048a1e643ca87ef106e07e402d8422899b13340908467094646fa266c18d1bb2048472f8023048a1e643ca84cd0b6f197432d853d842e10ec1ed44cd8bf217f4209818d1bb2048472f8023048a1e543c985eb0c4a189c2438e9f185e1edc616421f843e05ea251c07f0f321e4c25143e18c4a183a1edc64b08450f56011807f0f321e4c1ef83cd04ea09cc31284830d050a2e1ea83cd189d094603f83df079a076c13a421f8f321e542eb417b82421e643ca817a8243384c30a812082c71fd40fe412182423a6431483e7004601fc1ef83db079a48f40b186ab0d4a087c4a28251041209e413a8041186a30240de82d3061e076a128c21f02c61a94354807f0bf217ac202852f04a20f9c16942518c52251401183df079a063413c421f831a008c1ef83cd043e11ec23e8278843f18a43ca87990cb610a439283d5079a058c355835f0d4a1aa42fc85eb0a5614f43d441218c520f9c74c81211d3d058e31487be824301fc8e2405f86761d0a011c0230c52017c3e083e50f45047e40482ae8047017c3e083e500fe008c315860e814718ac11980390421026606c84d68047008c3e083e500be01fc30786271d3d008e61f80230e4a1f041f28c390bfa17ac051848d0132176444c40998f82008c2fe8c390bd6028c24681210132035410f876d0e4a1e643ca85f304a2199c5cc8727172215fc0b1811f0dae349a128c7c10bfa30e42f580a3091a1c941f28b6a82431db439285f30bd60484145866708c2094408f857e85171e643ca87ce824317643348860814702643e083e50831016e10b8c528047026402f87c1187204840118c01023e0f3406a833b00fe17f42f5848d23d606a402d82b103ba0a2c10f80a319ea349c1758cf0843f0f942fe83df02de030202dc5eb079a06a403f85fd07be0f6c15e82e30626076420084050a0e016c05180290185028e3c980a30f862e0a051c7930bb2127a02dc7970f2a17f42fc85f30bd633e469388030dde22143f781fd0c2a1b6c63340238e4a048404c821f056217cc2f5857f01aa1f041f291e701aa008c3e08c390c7601fc3c985fd0bf217cc2f5848d07c21014051852f05fe315c1468b9516c22e0c22e805b0d8218f42108e6681470f8401180a30f261e2417e811b0246315c5138b11172a2d845c181b10a9216dc2c2885d092a0ff63fc8862843f17cc39285eb0afe026406a805f0f820f9461c807f0f2e1e4c2fe85f903ba1c1c10f852f05a6123462b8b9517060a3422e863d0842397a10fc05f013203543cb807f0f261c1c3e081dd07ca30e48f3821e851b0f940b7421f8be61c942f5857f0f2617f42468c5707fa2e5473585631d11048604c805f240602643e083e5187201fc2fe85f90bd6048410f82fd051a14bc202848d083303548f3428d8132087c02f8bd500fe07640bb87990f2a17f42f9845d037a198a10fc12107b60f3418987c1187201fc2fe85eb043e47ac600848c843f1c942f985eb0afe1c4c3e28c568243048404c8c390e4a017c3e0807f0f2e1e4c2f985eb023e1c1417f857f0a0e1c4c2ec824b248a444c2308da10ac60fe454b83ed186d048604c812122523772090c6151b8d026639287c1187201fc1ed83cd043e026463287d90242077204cc3cd07aa0f6c1ef821f1b86373c392835f00be1f0403f87970f2a1e4c2f985eb023e48bc382857f1ba60b8c28385630f6a44fc261885110160aac161809918b6133204cc6690131087e10f828d1d390a4689387f2851b1c943e085f30bd6047c2bf84191cbd087e37187c118720f6c1e6821f061a) (ReplayFast.packedGroup 6 0x1e8e19c87a28f6f12dc3db45eb808617aa44cc0d911311ea619c87a88f8716843e1418d8c6e06325eac6b717a9102e2d2840a9cd70f9c8b84e67800e00bc06480cf1ccb0cd40a14e618956030272fc047086d396e27e85f708c939561c18e4f8b3a1d9a723c3e52315390616e81be869718d41a54e3d87920f5c1854e3781a20af2719c61f06120772712c6b106020af270fc6ab0db938661bf83330eca17bc3914e13852609ca6ffc5550e4537f61bc87350ec937ee1518d769bf308fc0e04df38cd60ed26f7cf971f4e11a47cf4de9852a0e940e78272840f1cfc103835e9bcb48e409a43258a920c949364de18d5a34c26efc5930ead377642a84ec9bb71a946e74dd9893a0134431883f0891083e116820e9733187c3074b7d8e921d143568b98966306d40db816c93b706ec0da8b3113b601dc5be4dd38c2e029a6e7c61707c1372e23f8d609b8f0f741e582730c3609e26e1c64f0c1d36fe3b686ee9b7318a401d8455086d2b160258ac49b6f11b412683da9113222438b48598bc6145642c851481d703ac0a14db399ae18026d7c0d5068a0afa1a1c343057e00041094c8f9b12323a6d5c60723cd29e60d781b3035a25ec0138a789b4b16ec2964da184c20762616c637185936760338c5e8dab0ccc36a87229b2f0a740624d918aae13ea6c6c63104d20852204d1f308121f726c4c403094e10126c1c49b095612dc3444d7f8d5a189c3a54d7d886e129421c4d798c4e1a9c3ac87489aef19d425486a08b5f0fa42d74d738b9a1e0a6b7c2d10d561b7a5cdc3e701ae082c2bc860909ad2d86132825707c520361ce81c516c2070a3cac4a50d661e543598b9b101a13526b4c4dd098135863178438912f158c26088970e5d357606a91f49ab308fc546c5ff0bea116c6864a1f836e06e450f80df151914f61ec81b5079606e4092853d024d35463bb91f69a9b184c7474d49836a06e417182e5025633ba6a2c6151a412cbe0da81b9141e042c5974d3d836a06e40678309024934b60dd81b5012d349e74286151c19348e2bc8e349a3f06ec0da8d1b88fa025a68bc5791a1d295e06a8a569a2306ec0db80689a1b06ec0db806a888b06d40dc80d308891f1e3098e7a832704440c991b90f8d06562dc839b0329342619581da811b12ac0464d03865e0c9c0ed4cfd8c120dec1bf866099f308fc0e24cf5807a06643e280cf19e305a4674c5990719339e0168033096a126a175cd9f05d635b229ac327038514c629a85e70a61338e1f483e507ce170c24485f70a55337e2ff85fb082533761f283e7094e122266cc5cd0351335e2a9854b080533562f285f10919334611e823707c5331611a823b07c52f9e1d485c50e021e1a1c9c37f07251f3e020847d08691a1e20286870d1218b43e744b389662f9c3504cc1a33e2f9c3514cbd8c422184202854d083932e614c886b09662182536c61b14d932de30f918e995b18bc23f8434994f0c0c0ee4c95853a0702648c61b03d608245c08b1d038609b4011805ba3ae00b41cb805a991f10742014c8d895603123ffc61b0ffd32263b386de990f084c10a82290446097c1f14c8184563202642c22d0cbd320610882130f2e3182046c297011a030263fc22b045a119263ec3ad173131de1d4878298d70a64351486d8c6e30b44368c6988021014204c5bb0811319e116866098c308ac0bd8c5318c207125c5c5631715318e10982110382071462d837318c531861b98c6098cb18c41084c63873e318614a83e298bf168c1c64c5d8b3e0e3262dc1c5065e070262cc1f10381315e0f881c298a708ac0bd832f038912ce25986a0989f07ac61c4c3f8c3609bc0ee4c3983820dec0e14c2f8a5204a2616c047086930961b981c49813158c2614463894a123222fc4630be2117a5fec025028d2f76383870f0a9e1c8a5ccc5c918492e5e19a8124972b18840ee4b938aee2e6a5c8c26304212e165c285a502d92e26318861b0d1910262a68408970f11b42134b85808618d41ae87450e96084c0b681730d4e0e0c06487690e9e0e325bcc45d0cbd2dae3108b6a96eb308c379860e86970d2c1094b6f8b2e11725b5c1d9042a08441ce8b6186522cfa5afc215167e0842091c3a70246171c0d44b5d8b961734346421f8c6e087a59fc29b06ea0f8a588c1d903aa180c1ce821495eb079c11181d90c06084254fcc99144f06ec0dc8a2688c306d40dc846094af06d40db835702d1289e0f5802c937306ec0da8944935b06dc0dc80cb22f5251613080948f4b18743d24925837606d40dc8a5712ea01e450948998d6e134a442c65d0cbe0dfc2d0876490d712a433c82990d412186310840090bf180c33088278cba208625786a0901b152c401c5c30c011ffe342868d15ea07623fec577086d0f5635a82be817f031405f829707a91fde2a787208feb0cdc39147d981ba14fc09947d5822e050a0bcc04d02f11f3e2e283a90e021e0a3e1c3830cb21d9a3e0c55d0672051a3dfc7bf009a01444d647bf951e013c4c147b7854a03123dac54d0ab604a23d4c55d02851e9629484048f47157439147998d5a45b23cbc03904220e7c10947958b2e166c26a479380de01ac14e80c28f1303f407c833122f1008e0118bfc8e27008c5ae46c780462de2360c023167d102601184088d7b008c8e54601804618021f1c02307c5089e350869b0532))) (q (q (ReplayFast.packedGroup 6 0x3c1c352921709ba036c30e8f131dca158c5c5833d08ce225c8a48405197a1d3416185190be213f436f522f801648b65c0922b8c2a3c3a910c61d2442072a914c61320d91e3e30e81cb0f1e48869138ee38016184c771801724413b8e00b8ee2a44f2e040059224a1fb184c87e4c638c56318a912c6131e15488e3099104a4432e04836521f802e00447ae521d9da60b822b7c47508f21804228856f086d486e30a8fe6a42f032490b81cb2436005c7e2521b8c3a2e0476552178016072a90ac66d0e6148463099028a1e313948785103847e1f4a0e5c0cf0395402e30a91028397072c8134c63800208b4631478f800a37820e5d211242a1874002921b0c1e1a940e5861d000a183c35291ab0c2a004c7a941cba43a1e3c90b8b850f3a072c06d82a70002402c1168213038a316c1a482e08f1f18543c7521d8c2a40da90dd211242a00143048b851b9e18a4315903123e2452a805c6152015072e405833d055e072c0fe51f1a3ea40ac802856304960cf48f88d68a42b033c7fa80cf22de18740029215014e486630a902ca42f21446b486150ac6409290ac61322f218a4908861d170a18ac8a59031200a0cf490a88511ad2158c8fa52158f3a202c15782e317b60772909c22d0425484630e80050d5a183c3138b858c2645e25bec63706ba15f45c28b7c8f1f033c3c7520d81923fa23a3c747097d481e0648fea9f8303247e04fe581923f928afc8a7117121b6436915f185948061148b38a3ff00447ad51fb819e3fd28fcc0c91f8947de76b80091e9940060679000a3eb033c81051f38ac60cf42ee510b8a1e442c6064b81944e2e02804c0cf20110ece1d988b89ea3033c7a8518f8c66463a8f7c22b038947ae31a8214a3d31ad48b24e559caa1b6a8f1c3e316c20d4c10651df9ce6419c5c08f08912718cc449518d8d6a46325c0cc4f170207ac10481db03860a4c1d28d0307c547762568cbca3b7340c01151d78c6a47124dac9b505591c4e8228df121521c4c77651d587520c2a8e8c74123970e8c3c3519380023a3c23d91928d0f120c1378687187d471e16e81c49d1f18bc74751c18e9a0b0c36f4fbb8bba085c8ac471396ae08245c082930e251e3e0648fba864b1e3c19251bf85c62e523e6c7cd081d116622b8458a37715f46dc4e679cce00c28dcc57d086d3a0663e857d1d0137662c88dd8a357000463451a7897218fa5ffc0b100d500a6241826f14da2ffc0148400a343002c762519f874a09ca634c7cf08fa347c63451938bfe289c65e518b88fa347c436515f8bea17fc0db81bb22be1192634cc690871462626f84c0a3070cb4391517f81ae428a806c0d5019e40328bdc0cf201d45e60679028873303247e542538732094a8b8c33d03f945be06b80cf204d452e064914aa2db03247f14fb781ae3eda73ac85509d539c67388e750bc53ede06480cf1f6d45ae203803290031ddc3a547b98f7220028b4c3810425456e01683970065455e26e84db1fcd455641788a8a2a70a7c35148ab914e22aa8a5c0cf1f71451e00780191da144fe2be84389dbf006c0078ede9d9f003c767513d802a006c7ab513b83ba0ca40ec5139816200b289bc0b100d144d60f58a6ca25b158489f512b85ea0772767c0191d9d37de1748df6913b202c44e4e659cca00c2894c5e50be2121a893c14100593b5600780191da9448e14b83e2828305040a1855b006144862f285ef0a5944661128212a22f0f8c8e085fb0a59116622c8600a22b141c73d4f4581923d12889c4a508b52d062f8859b0f2509760348b4100dd075e12e81d69da70df41bd8ed307a20df41bd80c300d144462a5850486030c04902510ba27a12fa865c15300dd432622b80bd00d9429e182903b84da07727e3c5f71e4f116c3c94f01875a1c1a769c06f096201a275ac39d07c5114e22784529d670e741cf8b949d63123465e4ead8be2335465e4803887235f44014b9785e62e5c0ed4eab873e0772754c5f10bee1412752c7770e812c4e5d38b13020e28a2750cea1162e04145184ea38656050a750c10f0216281a74cc4d31d32135a23bc4770d2e1a1a74fc1b9036e03da74ec29701853a662ca85049d2b061c1f1434b80720d2a748c4890b7a170c04c4241848208e41f14e8f88f610e420484349d1b0bf471b4e8985fe035415e4e8781b20af2742c4fb0aae03da3fec5950b3610da3cac5770ffa1e5421c45038a52100a280c5030bde1402740c35d0e950d2e117834a88a7114c3004e5b844a09641084dd98366376240dc78b10350c960d883248c9706b432546c7806e1b1a6f9c59b1cb5016e0f5805a8d0f18643434c91944e3242630c39f18c12dae5b58b94814b0dc40524285850a37ca103c375040d14d619485348f3318b43cc41798b2205e23ecc31f0fb12c4612f8b10817f365c05f4af584aa2bd2368c78d0da1083e315820e9c331b4c70c4dff866e37fa075c55701d5026635b80989aa318b46a84d1b8082346a251c0d309451f5619587d48ffb18cc3fe49b9807e26e2230c0d108c1251601f89449cfb1ab48b54b8984c62e223bdc61b0ef5203e021880e84170fa4105436d8b260db23c8c3a50f21397e31b8e5e9c4b03447124d9d8702367236ac5550da9363601f8d8c9a3f010468f4e7b8c4210126b9c3af1ae533661d78cd89cef18842014a578086295a737c5590fe9) (ReplayFast.packedGroup 6 0x18c40678f5e8bf3400431585f897d726a47ae86370c52184c1134b85970a26a25cccc0b23e926a60678f511eba2fac19e8f610c2a1374002801b1fea40b45cc902f0a1612fc428880b001e0ab44d48ed69ec33d7463ec0cf0e26407a5f5cf5d17d6033c3098f5d18f93d7e8198d7b18c53d7600c8f5f00323d745c2cf51170a184c7b04fe5838607140f48cc49f830c1413581dc9ec31c4c7b08c0b21b13d8631490e0970b184c3898b849ebb00647ae8f5f81aa1c4c84d4f5d803218543098f5109ba1c4c0028017170a0cf488590e71eab3d548724b85970a420a7aacb9920a93d468a580191e892c4658883e29e8b1c4c0648fda9e3f1c4c8744ee38ff21d5a740d1af22c536fe30a90e49b7344cc10282ad23821cba5ccc6a5173131f66ba8c6320512e1671d8c6321c11c4e25c871296fb3a0408a4b6b8eb2196a5a9c62b04620d241094b49847e4562389c0d50e25225e309908a8e271c4c310889700be005c82244559b72115411f90ca8fd70a84061456f8c5215ba389c05f112e185400580170e2500a624187eb187e09bc01484010a9a11dc20e4af58d56183a50fc6050eb235e43a1885f087b0f2421e489d8eda058a44bc0d500be45ea3f0c89d0e61017e02f80170fc11d3636d8c570e9921b650f8b4880bf21b402f906690db18843f0805f242d20a630a91008fc3017c8b74747875e1e1a1ccc7610dc10736067903083970014626405f8732005c02f81cd0c061864310874703950e6602f81cd0c06186431081cb07322e123a3d2290733318c68f87468397073431086190c06017c0e583990fc2005c26e906f000241cc174850f097e212444191ff1b7e11f489f90748fc30e640e68621002e47e21ccc0cf07311e3e3ac91d11af10e660e686210c32180c02f81cb23f64014910884705ce092c1cc847d00263d321ccc001087215f4266903083bf1d6436f41cd80be072c30981cd0c6e462c0ef878f02020e6490f863723160a9c0e58e6b03be0e64436847900022e0457a83f116d6097c63e81a916fa1ae45ab8c8706920f8a1ccc1cb18c61d1c2f683988f1f072c02f81cd03be1e3c41443998bf62e041cc478f819e18dc8c581c70e8e184c0098f4e8e8f0004631822d07960f7413d821089ff48048c283e287e317b42fd83998a5e323a0efc0011d1e11ec2f685fb09fe10120e6c1cd002e073402f81cb0c26077c26e839905d2143c53584bf10a2202c60683f1211618a48d5874700223d523a3cb810016225a1f8c613000a004419e83f10e8e18a48d5860f1ebe1a9c7b047479eba41dc31991aa87e300149138629245e46ac6268fac8733184c8838629235600447d541df873207340ef82e900be184c8b68629235647e47a291931fca0934427833d0c2a1d1a0efc1cb2419073602f88290f1e452c5c2862923560fc43f0880b16a60b0c0e181df039a004c7718f5104963daa771c0011a2a3a3a5bcc633238920a68fd805f16f22e121f8c4dd000221444148d69097e15842838437080610ec20383f096f318a48d58b7897d7033c8024b79819e2e048fb4847819e40aa3c7c1cb24411d362aa87208bf3033c8114227819e401a02fc1cb0c262de43a685f90c06181430c801723f241b4113905b09ba41cc174850f14d612fc81f907110922144441880b24721bbc60687590ed6017a2fcc5f9002e1d323a3c005240e31340648fe68bf31d345bc81cb0c2600142fc8d9f20c64174174850f18c640f47e084dd14d612fc8308851189a202c832833d181917e65bc82a70c262fac06d87470bf241b23a3cbeb09ba2de415381cb0e9a04041888ee30f1e0ba42878847097e119c428880b05560b0c67c874708823c8a3c7c0052082302c83d8c4d0f1d2fae5bc91f8904b03242fc478f8c2a41e23a6c78f0c262094301861922f2089e0008c630e9a17fc1134be38c26441a412c2a72296036c3c78b850bf30014000862b18c608b48ef85f88f1f1e3c8fa47df8c2643ca3c7c61522962de40e58613104a18648fd91792442033c173902b200a40b48f8824b2062213c403833b03be35e40e685610f1e1f7a412c61522962de40e586131fda488406782e703960a9c1889211108e119c26e80010e8e10ec2208f1f047e33e403782c302ea2d4c3dc80e68e8f1374211883310722094426874707e1211e26e80db0802101420385070a9a14bc25f85e50b76211c27e882517c62fac21083f09fdb033c0028ff71fda3fe46268c0b1ff94886067902ea3bf183c2fa85ff038a344422e86cf0cc12de63108b7923be489c3108b81000a002c91688971e0e302c6268f12a3bf18845bc8b810192002c765474d800218ac631822d0e992de630986212296185406790291aea2de4631900496f30014810902d18163134818474d8bea17fc6888b788397072c002861d0e9a488431480a72356185483880131f51072e3a681cb2476477a846c615211948ee002861d0c52029c91751df8c3a489c0e5474d8e9a18740e5800b002e477a91ac22d0381485e0e3800b23bd2e46312822d17211e3e8a28d688e9b1e3c0e5921724421d3491a9239002e36a4631903ea473302c00b9074981713742b1833d1ad2452442582c30fde302a91ac01720b548c630a90f68bf3318c11683d307b217e244bcee5194a318a3a6c61d03964884005878f1702001491780a70c56)) (q (ReplayFast.packedGroup 6 0x89c30f86090f0a1c12018c32b035e06b401885570286044c256834b11ce482a152c4b7054913961fa8e388697167c1a580390176018400386bd0c16084a1a5c38d00860ddc003860b1f7909860d981ad0b4616644cd89a304bf0fac25d8e0a806306bc0d981ad0062267c53f890704be010c19580070226050c2f785f7071a05443f383c507a20e04106830b04c2030212fc1ad006206cc4cf802502f500c6018804300ba02a61f491ec80bb01747058d4309ca3a0a02ec05d1a6e137c710405d89b613746a74031865606bc0d6803104be0f141a588e70c8e001c08987a900ba0acc1bf80a88c8f06bc0d68a7f14f629e41f581b312f60f440238039007e21ec7038cc701820dec1bf8443096e198c70a434b84be0df41c286df0dc21a942ae8c2284bf06ac12f834b0c8e21ec1c685a5008646cc36f487b835e06cc0d6897b004a070a323c1ab04be06bc0d680390c8e239c0034647865606ac018864707c60e9435e90808c8f089405d83de869706ac12f832b0c8e1aac158887b1c7a00e43a7834b08161b643d482f9223e0f8c24ac60b092921ee0d781ad11ce1f9a323c1ab04be00c419581af036606b4323887b16a60f8c75a83a50752420471e897b11ce29e453f8a7b14ea009490783eb0382360c67f8d93049e386a840c0390456083271ecce9008605ca5a9c223162307bc0e0487b860640cc1f146478656097c0a187a90bde17dc323887b162207ac104803909360502323c3111c7a0c2c3528eb5074a1b6410781150ecd097e19580010226050c3d485ef00ba0acc5888c63062238f418586a51d6a0e9436c91eb0ecd017600086dd1c3e18243528311061e097c1a9821480631aec19585df07820efc0d781ad003a420408981430f5217bc2fb8031004a01745388a870c8e1c5a02ec06318be2d4c232403180ba420408987a9000a00040d781b3035a25ec0188d9d21160acc3c881510419422e36e8e1f0c121e441085081835e06cc0d690810072001c4738063117d420607681af035a117c31584ad096211742d185a111ce483c24d82a50cb912b60d981ad117e482a02ec32b036606b42038027005612b453c88bf0282168c089800701da017422e50318d560b44818507987020f8c14d9078a0f70a6c5b95079853a00b283bc621170141a61d38172a0cb00ec8a05063836206b48cb8a06a05f0df41c6500989e640ba75ac3271d692c3e30f882d84b62c3a1a5c63506b200e41a584952012459a338c6710eda20b2830c26d194d4176002860d057a0afc19486bca09f04e46734ea18612076a746c6ab057d2c4e74682fd0c0a076a133cea1162503ce079814284b3099c12c4db39b66123a804c3a507c53f0e35b80d909a938de3fe900898cf18ac633486f808e18dc108483585a206fa416c731040a21ba177c2ef01a22e5c82e8e368f4f20d43d38670902b20b440a4fbd808645a40b44b47968e412482784df1f792d1e8308b471f85418627284dd20d1417617890418662049281ec5310a5e1534200503383ce40ca743c6b71d0d38de3028e36854b0a94060503384460702818c80d057d40be35484d4a0570e9414c83e281cb04c407250298a36051c09250238c0a180c21b84d509ae166c804c54b10053a963168ea4a00f16542a585bb0c01400659e86dc9ffb13d42bf4ff9888210927fbc18100d53fb66be91e108710ce62ae83390e413f9e1af83a102d53f060b485c102e13ec6840824f20713e6619e91489ebb01147ae4f61839603b25becb7d0ddd3d7e23e86ee9ebb072c1f380069e8b060412e4f1f807a478a40dc5b310352df631a8b7c8adf01142b7464b8f16192a449c3e711251e56319879480b70f5c02d40a58f1a02921fbc03f07ed08861f48220892b00e488c4285892a0a1272dc0391cb51c4e02287128ddf01143774b5380862d4a281c61d0a0536860c081689983092c7d840ed87ce03b243dc03f000e181c305887a99030f9488d4af78c36076243dc87b1b4205141fb839d15ed31f63098f9898d30f9c8c7425984b20f8a343c6151f5100a6310868714da00a41518cc093731a9c3138e4690931d643a043f78c3e09844dc912b07ed211e1169158905700e464045fd807e084a1fbcda104c23f045af43ed808231a20e6c3e72485072e78f85fd039a31f47a2861323ea452c910917909ba142c00d84bf23f62124425882b106e003c1f688470c36072c91643ed88d20fdc1f684229e8b31f42fe81cd000a184c8bc86271e893d563ac919c9ea303548bd4f1f8bfa0734309861518fa3c7c8bc800f019e2a7c8168ed70afa2d5c1048d7906aa334278fcc7d0bfa3c7a7a2ccb71e3f006c8fd4c7d8bfa31f222ac00108a9302e0098f488ce7196c339874097d708b45ccc7590cb92e1616b8c5683bf1a9c0ef4b11989e289c0f5820904462c422fec0190bf91c4e31991b88ddf18cc89f45fd8e262e140e687131e8a13742fe86130c2a439c28782e9221612fc19d884911061bbc3b58b990c0618143a190e50eb243825ccd0e5039643822fec1cd0e26184c30a85fd0c4e43825c2c0d5213526a611685ea8bfb001400b8f548bf3184c87042278c3e17f20e6c227039a006478f822781aa3d748bd8f5d1ea226a41138613173218a48bc4227970a26a47ae8f5109ba2fac30985f9044e11a45c542279816402431282269817) (q (ReplayFast.packedGroup 6 0x28240338a0506de23540de81eb239e28543968145022a0b4c1528e611b06285c50781578cd63a4a0a2c0d5139247f46dd82491a5104561888d7f1b76005c6c240e9835a06c403188d5006207d408a8151141205146f491cf05a647f406a879080c7018c1a0806301de070c1dd85db00c603bc0d681b3132a03a44d380f1133e1b241df80db058e464445287570c7622fc0c0803103ea07bc0a88b7304062642074c06301de03a401581c281d306cc0d6815704be264403180f1133e22fc0778139030203a401881f51332070c14d81eb0b3205445b9803d10d219644c982271335097e0d981ad02ae22fc0a88203842e06cc03181ad01de04e40748031132e07dc4c98869037d055e1a0806280cf0e94891406380ce00940e18067004a018c195803103ea0df4817818b0be2050c0d581c106de056c668839d19e9045610b81c080cf018c056832b006206cc0d689a100ce264c0ab838106ee0e141be89970406155c0a181ad036622fc0fa82d30229080e0d681b3132a269c45f85db0776267c36491cf13461cac10191550ea5080e2ed85d50e5612ec2b34157874a06b40d989a103560e3462f8ce920560f8c2cf85a51336268c4d28293133e0c744d386430405019e03180ad065600c40d981ad04be0e342f781430226055c4cc802b00cd097e1c08377132207dc4cb4157835a06cc4d0838d19d2167c4cf84d104c1019e0d681b3015a268445f832b0bb60eec2ea81510282265c08981f70b3226440228157070236744d1838d1336167c2d2899f09a2269c25d872b19a6395c2b3844310b6227c3aa4063865602b4033825f006e00c40d981ad00c622fc2cc926302a203540a089970f2207dc4c94063865602b4033825f030e00c40d581ad0162009c05d80630d7a0f8c1d2840b11fe07dc47e440b835a00c4267840b0656156c25b855724c6050a2adc3eb24c6358c0088cfe84bf00dc0d981ad132223ec580802700c6498c0bb800715f62bf40a980eb1606097c57f40a987d6382a033c037015a0cac0d981ad00ce01844cd88bf1342498c0a1855b0aae2664054899f07d6358c705850f0a1a389c700861d080516660d981ad117e001a2b4c907000d15764808006899f2c7c0fb8b04896f2c8c0fb8b0a895b0d2c8da82bf062618140ec440b960e07dc5904341804a03bc0e1432d91fe001a18ec89909a2133c357831c844f0fac67f82491b25080e33184bb1cf1056e030849a828b07dc50241159bd206fa018cdd5008604540d781b10062089c4698006822b089c1018145074e00c46ea85db07760edc2ea81b1035e056c08e815d13de27ec08a8123035233644fc85cb140227d43968341102e204c41788b10ad2159c3b987710a1e11b46764115836206bc0ae89fb02b627bc0d989650112022c05b80b90342363408a89f50d3e1e144fe8a010cce1cb47574227865a05140188dd5035605340a4822700c2084c1fbc60b000d089e1d383f7052e02241cb80070066182c1948226865b05140188dd5036206cc45d832d0292483a196cdd5006205141d3832d036206cc45d9267036206cc0d48cd90bd605340a785cb12f2084c4b6821f12ee25c439686311a5239b42368eae865b05141d38031035608c6016832920f1080e0188145074e3754101874f0c5608541098231052606ac1f18329065a00b4044849b0be217a41c6904f03510cb614981b1035e06cc4b28089072e06bc0d889f1024639844fc89f507fe1392101c145006206c40d7814d11a605560ad8006828b05140d88031035e06b40aa89e4828b37540188145036606b40d88967035e27940d58a0907ee12b4196855d0816286c25b863104061e1450185e90b7e2d5450a8a170e56191475344b7806206b40d881af13ca37540a281b312ce06ac25b455d9baa00c40a281b3035a06c44b381af13ca06ac31a84b6865b12b40d98031035a06c44b381ab1baa06bc4f2814507ee28242ef85db077e0eec31d862b0e9e084c113832d064e28642cc87250aba286c83188888b3306b40d88a07143206cc4b3808d035e27942ef85db077e166450d906310ba22948d487168b330e042d287c30eca0e340648173185a03ec2df8ffc895b3754256862b242515760d881ad0c7617841e083bb076e195450b8695102a0d02256c1b1035a00c450e81ab1baa06bc4f281b312ce05141fb8a09095a12de1ab8226895b06cc0d681b112ce0a5c0d789e50c6a18c4101840b1406286c3948ea70c9a19145068a1709621a7a1fbc20d053a0e041f18357864e315a0a2c1b1035e06b44f283c9074a0e741d48a05042a47ac5048a1d0c5618c42058a1b0e523abc3368669141e2e3450b40319baa00c40a283a5073a010c10a860b186905166ea804302890d2e185830f0c3e0762113c21504260a5c1c083e2828b375401880c9000e00c406481ab028a04e419581af036606b4303860b11ce22fc1a583570306448a0a2c13906560e9c0a281a9008603242e08227000e181c305835704aa0f8c0c1834902e10d5e5af81d8844f0324021832b06160c4c1ab91b501de05c20a2c3a702720cac11380c90289089e30580c9241d00c619581ab015a00c41d387d5022e179c2ae81a9044e0514305920e828b00fc1a5814507ee0d5c187434b86160c4c1ab880f236a008c1094227874e06a4002815b01aa3634185830f028a) (ReplayFast.packedGroup 6 0x740a48155111e1c54543812f1062392c0f1824b22c611cc54586f5023904be207812f07ea1bdc5404155850e1a440f1840f025e092c1fa916315021c04545414b835a06bc031801d006606cc4bd8025024629c20a2c0cb05720acc06c87a90dba0172091c7e5024504be207811d86560fcc1fa8a8102361544299853106260c442dd839d1f8603cc5ea40bb835e06b453a85e10bbe0f041df81e50fd21f9440c8879081e0a1444a83f314fa19943348a8b075217243c28c1d0f0e1bfc63440838066018c01885e1078206bc0d981ad003a02ec041897b14f200941528a71150a047453e8e61011a0a7453a8a7302461f9443c88950d2a093410e8cb282470f041df81e4823b06cc0d681af12f607d42f085df07820efc08e8a8b0752048c142889514ea199414b827882470ea4195887f11022064725840f03c60fd40e38a8102361c04189411d8bc20f041df8667076a2204074ce4b03c9020e05d803300c600c40fa85db07820efc1dd83b70baa06bc0d9801d074e045c09181a919b217a42f385c10b961f540648083025e260c45e8989130a263c4c5802b000e25f40af89810e5a051408e80e9053209e48cf8665038e1dcc0f18e4b117104762f083c1076e175433383b5116a1dca041c033022e0e9c0d485e70faa032409185cb010617a466c80bb00c600c40d781b30296009415280c1093603a414b868902aa04744778a9d1522001c0fb815f158d04761fa811c82ab23c45498aa1000e07dc0af8aca823b06bc6828e43023a199c552414b8066045c1d381a90246172c0418063035e06cc4c484e5130905164c0832b069612b415380f3067e12ec4c3412f804e030424d88ed052e2a3c0038a9903ee057c56140e9931a23d4060849b000e0a5c54a815f154607dc56640bb806603a405d83a7022e172c0d440bb835e018c0d68033036625ec01280bb017a29e4074803103ea007409781c7233e29d41248d12825f06bc0d68a7111ce17842ef85db07820efc2ea81e30fc61fa43f2885b103221e4208840f07e604bc13e848f083e00ec2de80071506072c2b2412f835e06b45388665112a2a1433c867503b2369a074c0e9035e06b40318033025e2a040a280ac829306bc0d68a7503b2186c3508157150905160d681af11ce208a097c3a7022e048c0d488f10bce208c3ea40e98a0e020c0198063035e06b40748a7909ca29f208ec245049209346cc8af71c8503a6283808300660cac03181af035606cc1d38117035233642f385c10faa258441188f9117a23cc4778027017623b41f186c107ea0de4728872711ed020e019832b00c60ffc2028e7b080e187453c83a7022e0c4a019c063036206bc0d981ad11a627944b283a70106048c4fc80e9035217a42e085cb13f627d408e80370066279c03289f3025e10846b581451c5e101473d80070c3a035418841458a1a05dc72b40338362018c0d781ad13ca020c1d380e90062048c0d485e90b96047401b81b312ca02ec2f381f5028a27a41398e7b1bd2104c0194145836206bc0d689e511a607dc0aa89ee823b06bc0d881b312ca030424d811585420702074c063010606bc0d881ad13ca048c4fc81b312ca234c08e800701d2279c14e8057018239841cb84b113ea0ffc4f889f307ea01140b08e2f084227ea074c1b1035e018c46981ad13ca04740188083000e06cc4b28115096a0514060829701d105160d781b100c6234c9314115836206bc03188d3035a279408e80310106001c0fa80331bd203a64f481f702be27ba041c1af0362018c0d98965035a2794469808324ce0d5c03181af036206b44f281b312ca020c4699261035e06c403181ad13ca0e9c0d9896501120c2c0f5834a80c7018c0a48063074e03a41be81ab064e0f8c08a814b00ce0a74018814d03160c7208ac18b00c60df40d881b3006205341d381ab064e0f8c1a0907904bd03a61188b6500c60e9c0748115029a06640a841158462062c031803103ea06c408a83d106ee467c0a58260822b018c074823103160e9c01881b1035605341f1814b022a051414b8341852a00b2074c231031603a4031803107ae0ca48ad814d005a0224041831d8362098608a8145828a001a12fc96b12d207dc4b642318316018c1d381ab06ae41e2113c6030cb5062e0748063074e06ac1958117029205340c58151044e0e041f181ed052612b2113c06301d2062c1d3832b022e05240a68b6502a1062e077818b0fa9080e257845c82a346dc18540e980c60e9c0d580e90656054405d8e9482a3018c0748149022e0cac1d38031035606cc0a881a9029a061c0c0911b118a0f8c0a0829b052a23040fb88c282a3018c07481170bce060475140e980c606c40d980e9016200d445d83bc81d3018c1d381ab01d202ec74a80e900c20c9c19481be828b235c0fb88d8822b236c00340e980c60e9c01881f5036206ac0d98231005a25a46f4896b03ee05344b640638362018c0d681b312ce03a40308a03017602c446a803103ea054450481f7140a0e94104827281d306cc0d681b100c6259c46a803103ea06ac29a80e914060e041b7829d07c61af41d48a09143a04540e1916b14160e5c8e7803d180247f450a8c3501aa1cb41c682e10b3e35e45088e2b1d1613746aa4115836206b4031803103ea14d40d9896701d2280c14e81ab07020f8c1d48a1d0d7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33dc6798cfb19de090c1728625187a183c3598d2a877f0efc01e8d14877f007c1de8217077e33dc68583bf1a1e33ec67983e5036a06dc61a8ceb07aa0fd46a48853067605a402f8d0087eb141c1fc83c105ce0b94692850319dd0f5630c84050a0e0f0417382e51a4a1e9467743c1969629ac69589dd1a410efe0dd81b50906025a1dec1bb036a0f741e582751a3a0bae01e8094803f007c17583bf007a000429e83bc877f0f741e5866504ea06ec0da83c10a7a0efa1e0c0cf078105862f681b5036e17d40b5857f02c234c21e0c3dd0796199413a81bb036a0efe04a83bd99e6005c67743b78bda17d42bf8230867f06d40db83d30796035c2f9920885d70bac01e82eb0002085c00f89ad0cca17b40da85ff0372123467b8cf319d6092c00b81f919de1fb43f984450f4a049c0928883228a343c692850705c612fc37684d909be1c440798d2085d7007c1ee83cb0cca09d41f281bb036a02546798017223e33ba00fc5ed0cca17fc039848d003e1e9419f42b19a62090a00fc5ff0cca0f7400f86a105d5093e2fd85ed0d6e14bc202401f8bda17fc3328073091a0f741e58275036a06e422280cf024a14f400f824f05620e141ad80131b3e368c2b18dbc856317b42fa835b0afd093e2f685f516620f542bf401f849e085c0dd81b9037a00b400f81f90fe620ec15880131662367c2b08b8685d70f2c2f686650f0e093c2ff8073091a0f7413a82170bf60f640dd81b5036e06e418982eb144a26dc54e8b0917062d8c0828d6d035636046ab843b009a1b9c3b682e719762dfc6c38d5f072e304c38f424f87b20f4c1ee83cb076d007e2f685ff0cca01cc24683dd079609d41ec83d31b9a32748c3846d049e007a175c3d907960c4c0dd81b508da1b5c73482eb16d10ede126824f230d007e0dd81b9144a26dc00f8b3a876b06d45978b1a872f06ec0db800100d50e160dd81b50a8e276a1aec46908da341a148c29103f10d5e2f681b5036e17d40b5816906ba15fa1a3c5fb0bda06d40dc83e5000a0fa40928127061214aa1a0c0151bcd0cfe00980111aad0a9615285ff0bea31fa195c5ff0bea21c422d43118d5a3a92152c5ff0bea07dc22e83e7054a0c4421580070396033c06b8d710016328a188c2a507a60f740fb82430ca217d42ff845d037606d41888001039610e404b80d71a2e0024651431d85be3a7a188c5f50bfe07dc018845c857334540f1c1bb036a078a152c2b303ee0f4c1ee8243054a196432885f50bfe11742fd83d9037606e4017802d037a104c01881cb057213f402f8d6f1bd90ae62d786a90c3a228436d42a5854a0ace30a8e96854b26b42fd81bb0bfe06e416f8e9f005e072c06684130533017c6f64231966217ec2f681b507a617fc1e58230850f32c40058d86850b17ec0db85f503723a7c07c82df09f509860e587c683cb079412f83dd0bfe1a8c2fd841509c234542388e3a84bf32942068e3a84630d7c06a86c683ef08fc6a641e58bfe17b424785fb082a06ec0da8e451952347420681e3964a078c4d980811331078e0dd81b5099107462f681bb036a17fc04a809704de121a0d5cd7b1ab636dc677418b9cfe37446db8d0e82c317b40da81b70bea15fc39e816882bf17ec2f681b50bfe1b1a0abc73d0bf617b40da81b70372391c0b285f31a7a2fea0aad14510762b9c261414b866e052614d81f2828b1aac5f2414196b60492097c1e90592070a091c5c30a5d04762aa8b3c822f18140e882bc822703140ee83ab07c503ce1688e1e81d71d8c3b4856b0b3a3f0a074c041013903160ed829503b902ee3138bd88173155c07940b785420312056c6a11bb61a8a046c37f0ec902162d987290ee222b43a94083894a117422f85a10cb9018e2c8858d127100ce1a383d480630f9c88e4027804e0e9c019832b022e020c018830b01aa06cc03181af010a22f48f340858356009405b8c3907c500c60198027022e0e9c041832b010a00c40128089069500c60198027022e0cac0d981af00c6020c018808d000e07ac0648140811b00f40414085836606bc03180330106009c20c80318c0e22f4012808903b1009e04180330656018c01881f50bc2177c1df81af036606b400e897b11ce29e40128027016202dc05c80bb074a02340428a7d000e044c0758a7f01d2071c536811d061e032c15980ad0f5229dc5408a870d860fd43e68716823b06bc0d68a71023a1a84542411d8dc606bc0d685df07820efc09181e310f20a1c44a888f0cce1c5454586f5150d03a608981af035a29f41d2832b04ea0c2c3ee80cb015a139454040bb835e018c0d68033036625ec0128a71010602e405b8a7911ce0cac2f085df07820efc00e80bb150a04bc37180e90292047453e8087000e044c0758311028a29fa0a4ca6d0d410516089832b01d60512074c40f01d220c2097c14b114a22cc0d681af00c600740188033010629e40d9897b016202e40128a7101762a1453a88e7065617842ef85db07820efc1dd83b70baa04bc53e8087000e044c0758a7f029210440e583eb14f605540668e7082ab1ea47518a870bde119431d865315121afc3ab414982260cac41888191c9622440f18715038e092c54391630f522a2c06591d4825f052c42288b300c606bc0d68a75006606cc4bd802514e2020c05c80b714f201cc01885e10bbe0f041df83b70baa) (ReplayFast.packedGroup 6 0x90c0af84390e76078c0f28d0082c306ec0da803d012d055e00f80750c3e0f4c1e583e502ae0ac40b0835f1a620fd20b0cb31003e01d40c5851f1cf6055c15881608317375c1f2807502ae0ac400f861f07a60f741ea8d31048600dc2b08e5d037606dc035843b084a20f43ce8799042e17b40da85ff03f2091404a848d031639ec2838a9685631abc35683d4850f06d40dc80cf0a52049a0b0c157003e01d430f85ed0bfe300419f840b0919055e00f80750c3e1ac417f81db037a3a2203ac0751802007c03a8a2702c200f40e881570c420fc20b0c07502c206d40db803d1ab905862f681b5036e17d41ea857f01aa04c601e816a80eb007c51382170bf617b41e985ff0bea0f7403a846102620f9431082870a5e39ec233848d02c22cc419d91e9076e090c15b82070c4a2e543558dfd0cf2196c21d82e9224a0ac2174cd0b001232820b0c5ed0bea05842bf42e58816001a143c0750d6e036400f81310c420f9451385ed0bfe001c2058eb08263007c03a846102622a7c0078d66826301d44d6801f08c20a1c2fd85ed0a6617fc2448a270032327c6838e4d1a7e38d4098850f12490a1e03a89ad0bf617d400f84610bda14cc44c8099050e14120d5c1ab1ad90a1e06c83e905a22e7474642078c360f8203ac075050e055e00f8421036a06dc1e580cf02d205ac1038156850f01d4210801f144e0f641ee83cb061e0a1c3108b9504f218b43d983f0850f0f2c03a8421003e085c1ee8287048a09e46e3862d0f660b9400c800f153d0b962fd85ed0a660f2c1ec830f037606d46f38d071c9a37247188d671c6a0ba4287854305c90a1e2f685ff0912007c513825f1a2a0a1c2358e5c850f17b42ff84890bf614cc1e583d9061e37c46ba87c91d3501d61ec83d307ba0f2c03a8af31bae39740dc81b50002049c283801f024a0b8c6f88a27042e17ec2f683d30bfe0f74143803707aa14ac12189b9197a119c693885306762cc42b08490850f007c14385ed0bfe11142448a27088a0c762fd85ff083610e415c425f8bf617fc20d8d0703c6097c70142879cba007c5138287056333dc0048c9c850f0a1c6e383dd079609e41228df100ea000410b81b5037207e41588d0719de111409281271a1e0b8c283831d078233aa158cdc707ba0f2c13c80750002007c1ec81b503720ac41878de9024e0c740e183d907a60b8420586a70d520f5218ec5070fe6451400081b703720c7407c84d9097e349c263840a856306d40dc812500122a7a143c0151a2901d61ec83cb02020c3c6f881010006007c51382170bf617b41ee83cb00ea0ed417480111a16341c3108b95056209e4143852e876b007c513800b195d0a1e080828700163272143c85306760cf4598828709964592158c2e90002289c10b85fb07b20f741e581b90c422e5473d81db048a09e43408467037a3a7c39082b105ca34cc0988c9c85cb214c0fc833b0fe62cc441d8b6c856328fc51e86e5148501d608085fb0bda06ec0da85ff07e6122429982e500ea11ac73482e90a26150a03ac5fb020217b41f98533037606e41da87c9195e00dc67280a112e204144e3401f803e01d4158840f1b3600f4208c01519e50ac62088075000600041ec81b507a60f741e581b9024a049c186852309c61c0c01b82b107a9117e00d8d668857006c6f344118856007c03a8001037206ec22f802d037a11cc2088d67002e366a208c45f00ea06e40dd802d0856007c00081bd08e6006c20844738bf617b40da81b9024e3894295445f803e117c6cd800f1935117e03a801f0036004c01e8d068873097c708442b8856300468a442b803e004c00a8d9a882b1054718835d1c89105623584711cc5102e00183d307ba0f8401b824280eb06ec0da8075082a02546968467048a102c00f83d9036e0f4c1ee83cb019e05a40b5833b0ac245448c3801b1b91108619f83d4882b007c2078d9b082300646ab440f803e006c00b8d668817007c718801b1b3d0f6e067816a80eb01d472e43bf8882340203ac01f0796384c2f685ff0912375c03a8cf30036341a172c00b192d01d603a846b0026366a03ac217077e0b9403a83da85cb101c21d8d0d05c9101e0da81b7153a01dc53e43bf837606d44db807d13390ef62208d9485cb013465f801b19990a666cf80131a1505861f28160849f37147148e17234e38320b0c61923d1007e00f83e5036a0f4c1ee81b9053226b406a83bf077a186417282430c4a0f848f4915d0d6e1aac15b8161024a00f41278d0b19d634ac68784071a410b9610b85fb0bda06ec0da81b70bfe00dc640806b0d8e05a467b82e51a150efe14c80d5003e0f9410b85fb0bda06ec0da81b707a617fc1ee83cb00e6384c0098d9f1b1636c430c840b048600dc03583bf0d8d102e1e589ad07a60f741ec8d2f0bda18941f091e922ba1adc35587831b7a368c6da8321080f137c2338b8a856f0f942f685f50c3247a41f0857f056e2cc21fcc3d907a60f741e58af287eb0f4c1ee8243006e2a321dfc16905cb10ec2b0833b0bb90a6600f82e50532004c6d8429987a60f7430c8299067e00dc12186250b5e3a5c30a8e1085330a64000853d1b52005c6ba42999ab20f9430c83d307ba090c0b08e1103960a62172c01f077a0b941df43d58bda0f4c2fa83cb06be15fc59842e58c320f9410b83d307ba111419f803d006e)) (q (ReplayFast.packedGroup 6 0x18c3d080a08263072c6f640a1819e018c05081bb036a055c67d89450a7a04c20abc0630086093c1ab413180c617b40dd81b50bfe00fc6968091812a09a4243407b836a06dc09840638142018c2308df080c701ec00f80cf00c62cc40da81b9024a31540508d8f0a7a10aa03dc063036a06dc02283da80c70744068803100c501d60dd81b5036e01d42d5807b1686012c54d407b80ee01ec594406383a2034423085ed036a06dc2fa81b900c615fc6ae803d006e049c28382990ac202446d18cbf077a2a5a048c5610026343c65a83bf152d018e0e88461088a018c35b83e907ba0f2c0ab827502c202440af867f0c1d055e0da81bb05d5018e0e8801f07ba0f2c23082731a2a0fa488f85ff088a3a442fa803708ba337c15b81e300c6055c00a8c9e83a3028406781f703a2378a0fbc5790afa0ac20e8c0a1019e059c6618561036a06e46f58441084a20e442681d1007a049c67d850703ee093e0508445068107de6f682851a6a137425e41d18bea17fc0b3845d1bd6007c6618dc10ac206d40db816908420cec39c82e90f3e19846fa4167806e03e60fb8d108143028451382ae8143093c0e8844501a60a9c0da81b9055e049418481270142132c2638347057102860da81b7063a028419d8b3102d215ec0218e53067a3722050c073193e0a9c2f683d30bfe0f2c1ae833f008a00dc7188489199a028407c8b3106be372472683e907ba0f2c12f81d304f234c4332875b1c7d03e60dd81b7037213140b380f9139e26044b680df1a7d0d760398e4d097217b40dd81b50bfe0f2c1a385611a4615ec2448e530f062e2472284150eda127c338431d854e06ec0da8d07128a0c3601e833e855f074406982a707b206d41e581b9055e049a127c1d107d2034c0da81b9024e148c00385ff0bf6111420982b7061a10e42fa800f049e0c7401a801f08ba0d74649430d83a215e4186435d837606dc3df8ad113a2012c5a7431d83a2034c15383d9037606d41e581b9128a19ba186c1d1088a034c2f681bb036a06dc2ff81b902d60114021803d0912337c017830d1b8e0c72186c1b5036e0744069816b03720a9c1ec81250796049c291830d00860ae42638b3107a60d7c01e83e907ba0d740ec916504f10d760da81b703a2034c0b581bb037211140928cdf005e010c02285ed0bfe00f42448de906390d1e0da81b7008605aa174c3d307961cfc1af42b987a60f2c59884d50d660d7a157c1250a460c32127c00f002a325a0e8c2af1a4e033c0e8824f036a06e40928309036a06e409282e3024e141c1ae803d0036104215bc1bb037200ba127c1d107e6033c12742af83a20fcc067824f0d4a033c15381b5037204940938703055e0ac41748e6b06ad0abe0e88e73036a06e40678125024e141c1718d3d07e617b42ff835d0006011401e879909120abc1f98cde855f06ec0dc802f08720f741e5827b05710a1e0e58e7283a3033c0e8424f8bf617b40da81b917f5074612782e303a1093e0da81b90249074612781d1036a06e41ae8507024d093e12782af054e17ec2f681b50372000c1748125024e14ac38180311c620a1c71f8627014d0a1e00191d70f3200f46e48e4517e6341a127c2af054e0f9429e8621050e1c3417489b9056e00c470491d7049d0ade15782a70a7a074415b82870e1a0ba44dc862107ca0ed426e834705862de402183f503890ed615382e91aa6352c0188d410c7e010c699435d836a06dc0b4816b067644b215bc1d1018e0d7415b42af83a206dc0dc82af018e03e41aece9f09b20b0c1a3c1b50372049409382e30a0e48ca157cd4703a20a9c0da83d30372033c1a382c51c92252c1f2853d19c204940938a2705c6141c655835d097e214440582af067633d40048d2086bb06ec0db81b901c2038c4b280a105a634821a3c0cf03a206d40dc8347024a049c1718507055620248a284bf09ba388a1a3c0cf036a06e4092863d024d07460e88e3485d3010c15841d183a2383402f83e5000e00f46878009144e328a172c5fb0bea13ec15bc1b7037203e2158c1b5036e0f4c1e583d506be0796022816883a30a9c067853c82bf17b40dd81b50bfe122433d809482af06ec0da8075014216aa03ac1bb036a01d40ab815f00a2264404089aa82bf06ec0da81b712fe02044bd4157836a06dc0278079009a29ca03ac075009a101a03ac1bb036e26bc028898480c70f641e983dd0796324c666840d1995007e00f80750c3e055c0af8063187e074417f82b10815018e0ab85ed0bfe12240af8075003e018c0f2800101aa10820f2c1ab02be007c03a861f03ca1abc17241e582be007c03a861f0bda06d40db85f507aa15fc358840b02d506ae2f681b5036e17d4001800507d215fc0b540638bf6289c2ff841b0c3e1b8c1ec81bb036a06dc1e985f507ba0f2c39287990c5a1ddc6a8800507d20d1c3468c6b050a13f421c91170cae24b446388ed120224bc49b893100c6125c29c864a82bf0f741e585ed0bfe055c243816104f2007c51385fb08361a840d5815f0f0a10e40f18d0b1a3a0d7427041ab8bfe0f7435085fb083610e449689131266078c3358d1c82bf007c51380750c3e055c2f685ff090e05841ee83cb04f2077417f82b102be38cc10b83d31a62001c1218397087606ac0c5c0111a29057e2fd85ff08360f741e5827907a60004001860f1a62) (ReplayFast.packedGroup 6 0xc3625d8e0f09d101b6252806c826f038409b42eb8b5212ec29c8e750bc50ba629f886285cb0c7c14442b987a20f5c170418f87d21abc1848523025a063c26b42b78272413c02b802c856705ac1bb835e856311b43d38426855f06ec07641638496058a152c0c70272049a14cc6ad0c5a2002143c0cb10ed0a16495860e803f007c8184269803e476a033c01f00cd096600f825884c7007c8154261803e38da12fc01f1fd9093e00f88028483007c8114231803e401a110c01f1d69087600f8db28227007c08941f7803e3f920fac01f09fd079600f845883a3007c2b741bb803e318a0dcc01f1e3d06de00f882a836b007c3ca41ab803e114a0c6c01f1d1d062e00f824082cf007c2044165803e33120b0c01f190d057e00f8cd082ab007c5b0410d803e2032084c01f167d040e00f8c608047007c01140f9803e1b02050c01f23c1024600f860080f7007c1f140758ac62a5a038c0411b9501960328d9680c700f40d0869c80a3189c65b404b8192479a00fc5fb00f6059c1ec861d0e4201c406a86050796018c3108313057a06d40db801f008a35741ee804b1c220a9430c85f50bfe0144232885f07261a8403a80f3110901ee0388075003e0f9c7088af5056501c600f807b00e207da03dc01f01420a1c7084075803e012c2ff85f50c6618a431b842d04621192038c0ed003d014600f804501f23842027c6ab1c8d007e02581bb036e17fc2fa845d23620cac00f404b80f61c4c03d804b00a205840da81b71aba00f4134404b80a201ec0b0804b003e0244134404b80a238240388cc900ea013c0868dc500f605840848e231eaa385c2218103009504260288de300f617ec0db85f503721aec08491bd1a721414162886c82131aec1ec83d305860b84084857b16620cec5e7407580a204346e2807b07b20f4c10e8e170c4e3d540e081c50cbe0b84084830d07d21acc6808d311b8e37ec03a410d8bd601ea038c1bb036e01c40358039003d014603d871300a201ec1ec81b5036e0f4c1ee83cb021a010c0af85f3072e0552086c05100f606ec0db801f00e2184c66d8f550219057e0da81b7008617cc1ab410981920b92028c05108820422028c07b02c20144048801f0096040c027c04f0319012e0db81b9009627ca028c18b02c1012e0dd81b91442012c4b7404f837606d40db804f14f6012c4cd404f837606d40db8051009e25ea084c1610016005c6508a271b3d01ee03d810914ae375a08fc041195901ee03d811f021206ec0da81651c12035412f815f1a0106360dd81b5036e2bf4539804d132105960b0829900f7047c0848165031a06ac12f807b0832342a03dc1f5003e110403d842303ca20f40e8879d17b501ee06a81bb036a119c110807b01361584122914f1ff108860b0800b192e289c00b8cf283cb06ec0db89d916a2012c56d41d183ea06ac00f81bb036a119c892821d05d617b41e985ff0bea12242468d190c3218940e883e083c718bc0ab418d82c200440c641d18cc21aac3b2418d9a2a347c0b3c16102ce002c0e88a27193d059e00c816082cb047c084816104be059c65a8165003233320b2c1bb036a347c66780d502bf00f403d8097012a1584233824522a1055e0228434823f042419d811f17aa03640f1828504be0b446a241318c4a45ca08fcb310bda06d40db85f50afe03540f24109849e010c084815f000d0426127811f021208840b085ed0bfe17d406b8165039615fc098805f043e0634616801704c2055c6d14221808606d40db8e5f02d6035c0e58e5882ab072c3ed410d8c2a3382084c24f0086042408f8161037606d407c8017197e25141104109849e047c220810902c200440dd81b5128a05840058a27192d042603183d907960c2c0b081b503720554084810d141905560b081b503722c640818a38823f058408f80171b29047e71682b11c12058412785ed037606d42ff8945023e0914131848d1c3a0abc0dd81b5128a34042368043036e188420285070dd2383406b851f068e05a47148561067619c208fc2b11c12093c71681ab1bc617b42fa82b70c422e5417182b90afe383459885630676055408f42b9808647b215bc1bb049e06d44a28d010562382471681ab008617b42ff8489056e47b470642b78bda17d425c85630afe0e12158c161053309a40b08d1f055d09860b081bb036a25143098017045a36b2127c24f05620f540b081bb0372098468f8cdf005e0a64157c0191c050a6603181cb1daa38d2142c26902c109860b0826104d30044680426182c2072c0088d0e826304c46f1424f87a60f2c1af8161036a06dc06b816903ee0c3401b824f04c2004467d4261803e0584130801119ed09860b08261002234aa130c1bb036e0cf412f8d011a1611045a68ac51399097e0088160849f0584110c0111969028606b80a083ef06d40db804503ee05aa050c1b5036e02820f1c1b5036e00f40b44091807e0242050c579008a05aa048c1bb03720284696809103c60fec0174091844202440f183e5241e017c70841e3837606d44a281d183a236a2048c1bb036a25140f18091112610ac6c741e387ca347c907918d1bc6209413041d1802e018c22f40a18142002c0b0c06307f1057e1f3800507d20d5a048c5ed037606d42ff8091012d02860dd81b5128a326c03180171931018e0508a5700c5055e131848e8143))) (q (q (ReplayFast.packedGroup 6 0x1a8430381c5066e155439082851bfe021427c85e507d2001430683e50c4a1c3c890811917fa0494191868d075602240c5849a86470f941f3808b0911046604283e5066e155439082a30d461a840e282850b2a37fc27c8b9f02310a1619b878102bd046619b85550e42069c0018005016e000c002860d0c0e0a140f9802f17f20c1c387811902d50a1630390a6816f04240b84085866e0a8c35081c50d4615541f28b9f0e42069c6ff86bb07d20014056809109fa036c07b8085004a33e405b40858cae189431d8337050a02141ba8190810b0a8c03d8085073e0642042c3870efe169c371860d0c0e1894332863b16ba0c842e185bd0e1e0e7418281f3004e021449f88c9122a240c49e892700ee0c8a042c48511d223cc47b88f111f223ac1b585830109121624c8591090a0134052895912c614ec2a24485919e231446688d106e20212142c60d0c0e0a144768543009a231a0d3c3e90c0e0e042cf807b012213f407881a702b600bc85381f2834f000c24281a704e202722a1c8ed014a24d21d9c60d0c0e2f7438e42ed8c0e0e747554197853e19543514191800a000c7e040ad815a0bb40e180ad815a0dfc1998e190daa1b4c2ed87a30e4617bc2a7855917ae194c32a81c1020f14dc37187250c1a0f9430583e70c0e0a8c350807b0cca1ddc73e8387074a150c18383a70d1a07cc178802700e6041c0c8895b0b6a24320c8c5d30b9e192c2d98908820f001400183b3032e041c4a6856912aa06444704197800a000c498855d126e064446e41078b1212641f5854512b6243447281071aca065a2a2c78b23a50ece49d88df120625040c8c1070baa0ecc0c8442b8b7a05ca056c42b015904de2a2813689cb139477a43f9893216241fc442b8be610ac2ed85e1085617cc2ed85de8be710ac2ed82ed85460bb435145db86661b4c38e442b8c2e1a84151829f038102b62ed80ad0d5a10ac1e883d70be61c8c2f78dc30ed117ce05685db0eb21e6434d442b815a176c3cc86a0815b176c70c80ad0d4a10ac176c65503890aa617682a915ca27cc55d80e10be50bb656c8ab915860bb44f842a98b1212641f585ed14022b0456780e105523f322f6c78b0b66474c1c78395156d0bb618c85ed072a042c15488b310220bb2300c1af148e297c5268a4509321e2c2d98591071e474a099c0df026517fe5178bb5155e2e945e28bab036216441ca85fb8f1616cc24c91d28beb457c2f645f38bda457c09945ed872a1dd22f1d26b026502b60568dc308571a8c1e88762815b38642ed8719015a10ac2f0c29f037d176e2f087210e3a17bc365860f0c9e1a8c34d83d10c5a176a2f0c3d706660cdc2efc6a30caa06fa186c49907d6038418645db8eca1d9c36583e08bab0e6c3b845ab81aa007a296c5e90bee14b22b9c6a70c4e2122218c0450ae617a42f2820b086210ca0a5c2df22b208040a586dc81e7051461180f28b4b03140ee8d03076d168611f84571ea9100630286dc8247100c09184008b3b04e409245998af213422c3c1290f821c2a2b7c59b0121159e28584be8acb167c27d455b81960b3c358853f059e46d22a3c5631f31150e3c0830517b90e5e30283968a830b3c15f853f821a0af229ec26b194d147e1ce83a702d114161db83ab02d113fe065801e89d309b43ff83a903b913960e58f0889c7060407b44e1867a2f3a267c035171d132e06c801e89930c4c0f3807a898f0f2417b81f2897b0c3c1e282e0896f3e347c98f87234e3e2225ac6151ea50bc62fb87fa85970bc416582ba8083010434144ad8c3a147c26b849f89a610146c485bd0b2a335c04844978bee17bc22e41338636042c0994491873e0422174c1b105d108861b9822082431274090448381ba0da43ec8867022111ce2de84a50121039615587b901c9118612d81d484e70f141e882728843185c210445f87ce41921bbc17302d60ddc62f438588da110421141d383a60e1222cc62103b5084e305821288a7010c222c62b045a48d4109c2130422071462d8295076d110e62d825918c910e667e81c4885b1ed4647421d812a087404e41a982d606a40b842558086084c10883530692095403d436589ea0c520c9c365020e064a215c2a3015a1fd2210c7770c5a1a1220dc3510e960ea4160417d8b260dc40be4293a3860a4c1e28278882b16f42464411873a0422207c37900f5102e1f480051d0a03f2204c04d01ba3ada00fc01f0289101e19b807a87f70dc46ef436d835e164c1fe836c87f315041f591a487eb1f4408843f1a1720cf483e43e387c60fc456e858115c10fc62c1858915d50f8e2c685910b0e31021eec105063604d21edc16902da01142bf43d9897616a442c41a9874206a2032c4b100c90f562da810f03250f4e0e480e10b161b241e5cddd114904de18f8136878301146b043bf8e4607cc14d9158877b07741d58d0303b604940968551059e07ac0a343b786e60e7c03d4117838a070c15d81171d5604221dad133109a081415684c10d921cba1cbc1d903b6070c0e08385874a09a210ec4ab016d08361e883c504260834318827a831b09046be8521031a11f423c84d10ffa08721aecdf718190d5e39881fd0ed6091419043478ac60cf45c584c110961fbc443921503f90bae2c281b101c21b2417543418332049219fc5bb02d50cae7f88ffb0a163fca18ec0df0511) (ReplayFast.packedGroup 6 0x9c0618793022213e4010916311621fe441f80b701c207244ff40b7955a02dc5554111835e0482013c4d905d6007401381110243038c06f82e51461044626c82eb09f215742d9840922c622cc935812109322ab407089f28217042c1d3815e821705b4054d1c9070202a2043c33700ba02b415186a309b21b7c35287210bce17bc3fb83390d5218140ef86570d42189404387830cee35cc1d183c502ae15fc0b691c9015333e41c640878bce17bc15186a30cae136435086250cca18ec043857f083e047c022843510d602a407f810b1fd20bac08881af076604cc06f8136826706bc2c4849d009a112442187d102fa05e40718132826f06bc2c48979088e25d2088c559036606c44b2410b85461a8c67c80c081530e040ac814f076201ea043c6650c760c7400e830d0222021c05482a9050a04da054c10b015216b40e488ad22c5042e09b815b1796042c5d9413794ca292c085c4bb07d64312043c30d0222021c0858a69179a0f4c61b410b8152072444f88a5234649ac8b181370215021e18682a91915017615186a30cae021435086250cca18ec19b80ad0f461c743918dff0dc6185c8ae85ef0bce153c6e786ad0d5e1bc4379858d063a007402e838100f60e1c04381ad061b16042c58589189506b608881ad055202a40e4889f114a468c935876f22c604dc393810b8b662982054c10b146228cc51584bb01520b92085c1b1061a174c24c9163175a2e845d788b30976042c28a430d8f1610248e985ad178d0aa61549163116649ac18681b1026e151424c8bb0861b298c0d38a67149212ec0548408855316b42d98c7a835b06b46458a6f050b2f4461d8c8303620c320d6c78d035a28dc5e68bcb17662ea40d8849902160f620d6c1c90d922294935813714ca29a452584bb07d6430a088c111177a29540ad8c50822304445dd8c4714a62f7c2fa8136822304445dc8a5102b704dc45581c8822316b43939163116222cc3fc926b0eaa07241dc8bb7145a2e8c0858134810f0e0403d83870cca18ec0438c41188a310c5da85850b5a1c9c8b1836b115a1d52043c38100f60e1c00e86650c7604440d68285092612640ad80611852021c61a838c835b06b46378c6d18e229643c685ad0362474a0d6c1ad18ea31e452f8bef178a16a43c681b10632042c6f241ad8b6610248b181b1077622c452d8a5d0ff21c9c3aa41118b06163c639410f835a06c4508405d85461a8c35086570bde179c2c6831d003a199431d83e301fe044402e810907420e1c08782a9072b2b745748aef0bf62b4a154c4f90aba16cc2049163116649ac0908499157627cc1ee8a7a824327c409b8aaa80bb03fc090805d09f2157415485ed155a12645554121824227dc56e8ae915de2b4c0d885fa82230a8c351811107130e1c0af412182420e241c78bee824330641ca8bd2822306bc07f82a30d46195c2f785e70b1a0f8c350831d003a199431d812119f2126c039815f04e20c840458087000e044418d819505ca12141b480e314360f5452042e5945a28ac2fd8a36832b04ac06f819504ce3edc0e58fb4832b0da417241118a8617fc1b481110a76297a088c3690b66458c45888b722c21f5c088819501ba2842090c65707c60a8c18e801d0cca128432b82a3063a0074332863b02410c760f9903b02bd048618d812106d2038c2b481110b663a02090c121065a0e6c5164121835e0c742048bcd17a227142d4878d06e204822c6c2a30d46195c35086250afe047c022843510d607740f9823f093600ba2b4c48506d2038c1728a6e888f1e2c2d984091bb2126418e848513ad0ece1d9832c863b1264223431b8ad22f245d38a3106e20c6c18e4569890a0da407182e514c5156627c85590abb2ac456f8af113f20f4c56a45598b6610248b188b10ff2156419681c91559156624c849d130513e65728a0115b22ad457c83d387d60f4a250c2eb09f2128456e8ae915de0a1420444a185d612842a1cc6f178229641b8853a894313e42ff8369094214ee18f80dd0511128652f8973148e128420444f9836606bc4c340b7893202da099cab3176204cc5e444479766270424e840882670fac24c84470812210c51b8ba9114e04ca242c6c901c61b42204c5b30a890ece1b8839b14aa293c51c8a2312de28b4141881a87370dc406f86d102221b243e58bb70bc62e8a196cbbb14a6311c5718bdf0216120a175c2eb065a162c2c68ae2865b0bac56e859318850bae2c4858f0b222bb2142c499093a27520d3ca5309322922087c1ad0362017450840218b6616e45098b17165626845408b2700421022083ca5518922f845de8b2d15ca043c24140b787d6111a042c2a30d461a843128665066e02b41f3860d07d2071432b80850dbe1e8c38e87231cde0a142f785e70a6e153c1d980b70afe041c08cc34d0e8502de0028003016e0e0435e906900f502de371800501f6183436f83e9000618ec1f180b7023201740d3895b126e258c490894112be23943c6849905d5069e002800309f2069c8b1854511621fe419681c9126a126449f432d923a126448f41a7870e0e3c1cd8109065904660028003125e24e44a98955129e15a424c87270c95021615181c507ca1a8419b8555173e1c840d380850b2a046419b8003000a02dc24244f98b5a16e44854485800a000c0b540b7874e02da08cc2a30d46)) (q (ReplayFast.packedGroup 6 0x1b7c2aa8c2285d3169416042e5a05204b2165c3c90a090636069818c858f13dc800402781ae009a154c61b09d10a7e19484c8852f0c9c25e4289866e0efa031c5e900c50a1e3138bea832b189c0ca40df81a2037a142c3c7098d084e001821284cf1ad420d418f8192063a131d135192108e606484e280770f9c01d42318b960c8a0fac0d10595077e3158c8483930ca420841b38b2e11ca0d8c61b20c106be2e68746835b18c472d41a78c4e287a0cac6a70f1d064e81981f4824f033c093418b9972021a0c1c52d046105f63878707224214b42e3854f012105e613b82970f2e09ea0adc619080505662e185c50d19055e254868c82a7170c0488519090d04de09b8f8e829f153c2a88707024a40f209bc24b1ec5047e195811f20b21434835411f8a1e144c829410f84920934837410383be040c08f86a70eb21b64199837b021d04ce1d6839f0e8504ae2e291ca8143129423980a10ae504861cf8022823f1d64313865b03be1a9c36c833302421c8408f86ef0255047e3ac812103be1a9c36c83330e42189c32d811f0e9210a4095c103047e125a08fc12b0d4e1d6436c81df0666048439085e7023e0e8c3c3867d07c104ae35387590db2077c19981210e42189c32d85730eb2189c353874303be040c36c83330afa03e411c849682431d6431381df02060dec35386d90666048403d877906aa1d0a090c2370205047e0ef8103037a1a9c3ac86d903be0ccc081837b0c4e043c32d811f02420014001820102be37e462f83a3075e05a2090c3e70c4e1d6435387430ae60d542cb818b08b9047e3ac86270d4e1b640ef83330206047c3a1835502bd047e2fb833302be0ccc088c7790e41043e31387590d4e0a7c07c807b0e861df43bc86a10bee1c82085c2dd00f5041e2cb85bb0121040e3ac86a70db2077c19981c11eaa189c3ac865d095e1a9c15182dd0d4201ec07fc77d01c703e43a140e1887a1a8206fc2fd007a066417780df050e0d3c03d846104b60a8404a40df83060d140b440dd860a0bd403d40c58fc23032060c6af09ad02e619880b8807700ec22a8006816f1d3c08180a2815b0b7c07e40a987ca017c003408b852a0e940e78274810f18840ec408585fa03141de807a80bb06048d840278af2011412884330c1211e423a84d509ae06a42a5859f012100860e2808505461a843518337004e008429b87f51bb61c82013c3371142376c737402185461a8c32b80850c761a8419b80ad00ba1aec01080e30dbe077c30286a50d521c843fb85ef0bce0ce4054808701fe0bac0138bc3176a28bc5d58bc1155e1e341b887570362126445488410b6616c45e28677177d009e15186a30cae1a84312863b01be02dc0138a5f14ba291c4fb8a59149a29143c587290b6612641b6402785461a8c32b82eb0d42199431d80e106c6041c6218c3118f22bb463784990f160e3c37585b301ba22345f68193009201340138b3513be0c8404580c0820f0d8c3ab889f2346041c6388ae90e5203747f54107820e2bbc1c787290b661dca083c0dd0da103861758ac91832301c60a8c17180a0da43c585b30eae12643fc82e881bf195c3128665016e195c06f89f70c02296206fc65705d606c406f80dd1fd1037e5778395071e2b22043c0e30dbe0cdc084838707420e8c35287210bde1fdc35d866501be043c07080a905d60e540438a5f148e29642fd8a4c81c70cdc36685551b9e1c82070cbc3176a2c545d58bc50b1e16e424c854481bf0cdc208810907461aec37187210fee17bc2aa80a905d6037c070808717822f143758ba481c3297c52c86eb1475037e55e8ae90dd62bba043c31f06d20374345402180ba1aec15186a30cae021435086250c760cdc05684d90dbe077c30286a50d520ce439087f70bde179c01080a901be042424883a30642219431d84d90bde02a408483a30822021c1d082eb01fe001c18e801d032a0c6c0708a370dd628a2070c08709b20bac07f810b01c1021e2ae84f90dd6021a070c4d905d604ac083832d0dd6121455d40df89b203fc17580e101be0484071848514a5038e06f84d901fe0bac090812b01c60da418f811f0222309c144840d08063f6a095ca4f023e311a090c0e306d2042c08f812118660fac09584ec8243038c1b4812109d604ae1fa88568243143c241411181c613b47ea88570a1e229c3ec410b81c606bc24281a71492298c1f58d3b234a14247ea40df835e136417580df145a28d45158a310f1a0fec24c83eb114a22a442088550a12139a06fc4d901fe037c08581110da22eea088c6d117a22ec46b98c7707d604ac1338fb48217037c0d7878b02162eec5d88bc90b660fe2085c0df0da1038626c82eb0aba042c63b84f90f1616cc0708aad15662aac4f58aa909320d9c77182e881c31e2c08881b101c2047c57183f915ad047e070831f03920dac4529191058d04463c584d905d627cc4f889ff13de12641f581c90e5238ac1fe410b8aba021c37584f9016f19dc6b981570afe05b2043cabb157227b455f83d3154d008619b82a30d460e2419b805d015a0a8c35184d90dbe1a9439085e70bde1fdc19c86a90d56077c0428021010d009e11e82628043104415186a30cae136435086250cca042c2bf811f02ae011433b888b0afe011420f84d90c760f141d3802102a633e407d838c8043136407f82eb1fd2) (q (ReplayFast.packedGroup 6 0x202418691708057033c2818513061200ac61741ab8d6630442bd83150c4e44443ae84c8804f3004013418d8c520fb20add2112029041e44b907e8133423483f402782b6063401381ab02b615e4083809884171db41ae41ab82b60f940d58047228606ac013c15b008e18dc2bc80270482035c1058d7d08f206a42d180910a2e335c2cc41ab82b606ac0c6c579008a21cc0c641ab82b615e401380d7008a041c5cd84d709a211e435483e3035213c46ce8c5b038a0df4170410782b6011406b80270af2145c28e8107035606a42d1824f0c1213541b6858a82b7056c1fd43ff982215ec23d43938c2a184c87d40eb99f203ac6fc415b8026056a186c2450619056e1c9815b20b612740ad83b707f90e4e0ad83ff0a42416c3108b810c420e4c73d449d82b6103691890ba87ff056c82d815b20ee40840058f0687fb1f7c85d43fb82b63e7a1e1c2a104b90e4e6c48545191d0ac683b904a82c71854763415b82b61abc30e840d0b09056e0b180d9083e0fec2c2801f02b5058e0b1849d0b09058e2c0858f0aa616147d586a90a42034c26983fd0b020ffc15881c702c63e547b982e7072604dc2668f62872708b40068ebf16a607141c9885e82c70f0c2b0858107fe0ac47bd8fad1f4e0b9c3b685911ed60cf40b14591816e08b478c8b371ff116162c085851e99163e2c08f8b0b02153a2a9c5811f16160434343ff8b020ffc09886a90ab90ffe30c85850b020ffc1fe847487ff16045a28fa48293070c0a481c482b7036435b852111323a64754855302b60ffa2c6cb45218d162e0e1907b0389161600b82b08b070b540e1458180260ac22b7cf0f001640b2019c0d9006515b629a83128ad712b484945698022278a2aacb45220a1854863453ba14a184c84942b18a760ac42aa90771d891556310855507fa15767d485598c2a3e2a2aac01d063d153e3098fa48a770024158853b0a8515162f3848c8a8718842a0cb811de914ee15880090022188429d83fd17023b5a29dc0090c4248b2256c61521510ac67ad82b101ae12b2158c2b1002212747fa42b180220ac215bc2b703810ac61f2907520e63fd406980070a6e0ff41e186190ac20ac4021903e8a6f0e6c82540eb865e33f417040339822272c2bd835b006603aa0adc52102b502160688084822f04bc08b452d806e3d121d0c0cb0a810b2e1e382ca831b06341d0451981924952191c629064512b635784ac880f187c20343d38c560f4a1dbc3e9076d0ce606483388a2b031c2ce44c58c4e2e620c1c4c503050db61be836c846312ac11845138c3e3a820a7c5e7029d0ac6837810f0561143e58690148a1b2dec768450981ae15b480445058bd23c9a27cc03d0e1913b61f482d289d70b4c81e44e989b2137c08190bc89cf00f40c08bfe89c7166c27e44db86b6272401e819919ea0df46ae44c98e8204ac3a444c78c2643aa25ec00d1dcd12ee2cb845a8947142c286901889433bdc8d38efa88df085c23744838d5a120a24fc0430e1912762908c10893333c40b944918c5a185c3bb88af053112161458d91047111be3138f55173210ec347846e89071874307447b9af204ac2b941338c4e1a9c3ac813288eb3d1c3098f4e82af18b43bb861702ae10821b1c5c306c511ce1838e7c88c312a4244413187ca04c222ec4dd09b63f7a22ac0c900611126022887c888f0324386443d819e00c20bcc179042110de00680131d7d10d600b80131e8d10ce0068ec088530034777441b98fa3e12201c40318110efe2df83be882b0ab48a488050d8a1762208c03f2281103e234875087fb14841fe440d8a42128c069849e881304bc0af8834880f1ac417f82bc8807119c88a4401879e45f21fdc2cf07f504860f58209024207521fec6a901a6127c1e143fb9d0e04345ea42bf85a21aac0a282eb050a0bf414f8379057d0fe616a8c5687eb15ac80443eb9cca00ba010c4a900410f8e252856e87c337bc1f090f508d6438a1f0c47108da4362159c2b302e50f761b9835e87b3005c76b43d58b8602421d9c5c307661222130c4a90d09030635784d504c203021cac5c907290ede30d83b6832b15cc2e4819487a708b42fe43c1a2ea47921dfc70523061c3a128c3791c9d009e022857904a210cc4398026800300045c9415b8806056c302841509450eee30283bb0e420f3c1998c888777181420083bb0db10ef62588e9c87770dfc3b3437b86f6090a1dcc29b13a5090606b8240804f11f40134107808a041c314804503a210d2083c62908a21134083824e876f1aa41f040418f9e165c02043b38a3602421d0c4a30a421814202417d99b205f2120c0450af209021cdc61520e10e5637c8c76871f184c88743898c26402a0f1cbf72181059e23d83c108f6059c23d81e2870f09a4709437183ce07a403d426583ce07a408581f684af0a6c203402384ae099401183b70bf90db607a8c5c81d71ad416087490e8a18b45f3403381b203ac1bf803283db07b423041b5808a035c0da43698c2a3d02174c0450afa05ca15ec2e905790d9e1cf840e86c70f948e64345804a0492106c22f0072083219cc0371b410cb61f385d086571d7c32e43239afa10dc22880908643005c0098f4a863f46847a6431d866a342218dc3c9061d0c665bb9188861b46fc8d642f58bd63bf209bc2f5026e3d5a17acfb10492093482642eb8db6) (ReplayFast.packedGroup 6 0x33e416182cf217e012484981518ac60cf41568bcf1012201441d87ef110e15b421391710e5e124c123844a81ef1054414841501ee054430a80171e41054607b8415076a031c30a801308ba3c6a07bc49d097a10541da82cf038a085c0e180cb018e071c22080f703ea158c2b686150bba20cc41e833b0f561e7415d805300aa2d9c434853502a2027c0ba8017074e14447a991fd0b2a13420fac0c70c2a005c81b40f7897a1054220849d076a0b3c0e282170196071c07b84f50ac618542ee833b03ea0aec30982f902be003478a44f5818e1854009845d1f6512f620a84bd0c2a005c81244bd882a0ed406380130c2a11747d0449da11a105620a8c2a88bb0b3c06582d3030a183429f4415876a0b3c00980cb038e03dc2ae81490a6a04ec1a040f7859e070c2ad80f708b90ed620a84ad076910561da801b097a105441484f51e82110428d85b1067a158c24e856c8b63031c15890ec8a37004c7cd810f001a3b1a27ad0db00260ac47d044bd8c2a421408784bc882b18541dad093003613d41da82b121690ed628d83b5056242b21dac5b1067a16e42b183b50fe207ec10b81c5058610522dcc2b1215516c606382b12171146e158907c89eb13d40098f9089eb006c83f84f500263e2227ac249067a13d42b183b50fe245347c2810f086d13d60098f868493031c86741858f8a00f40cc842d030a15fc2dd82a50a3503361248cc0815b033427a80ac888f009c2a543a1804e0fa47cb82d3203d038e01390ae818f0e840718447018e16c423781c7051212b22d8c3e5009616c22dac07b01f216ce0cf83388b63184c0098f7c888f031c1d090928643006c84842b187ca012a063c0e307ca012c07180c7054e05e4009800d1d89031e063844701c5031e07180c70562017c27c83208b5b05940e040c781c6031c01883e505a60a9c08785808b5343f40f145a7905242fa2cfc4530aa9049e9008b5307f201ea071c1c70b46038c144812681c71ab42d18627024e456410082df0eb208dc11e86db0e36095c3bc80e28a9736fc8574127803636fc5f440f7818e0fe409c81c501ee03ec0af859f09f6152c0cd812685131a9c10082df0eb2040c36d84f70e9a0a222d1c01b0b3b17e485744218842055c8a945998396400a2c9c271034a0252263c4c70c2a18448584591846a059407c858f83360ce22c3d04f03810a8e15181f287431ad41d045858036005c6054581802600347614433802610ca159c03d056515e67d6833d1ef513468fe84d1013515b62b184248867006c219445d83de0b3c0e280cb0b160ee412180f70a520f1409c856c88870964318804308860854111c22306a601ea07ec00501f90afe0f582be8247009c091442d819e11720d9c5f70365037e06780de805700ac21645678c4e2daa054c027015111fe00c847e8acb00f445140c1808a0302288c0cb0a2105e620f810e80bf009c02f4039807205e2282c5e50a09155e06a828c8a53032c15d440b8d2e19e465e44078816406a1dbc0d5080d03a63bb80e8831f0fa41db852880a31a9c1f3857d0dde155c02881948283063c0a0455787ce186c317860e8aa7003c75e4545888e043a127c24f0807158c41d91450806109a299c1cb2121111e0228446876733541d9452980a20ffa074c62701d1148e1458557047114867bc81cb1ee513a677581cb1dd111fe008800b1d8111760cc816882bb186c607407180e2073205dc0bb03a9046626c810308ba13a47e940e98ebe0462038c26f00e211fc0ae80e88817404c80b840f203103f607e85950815147689484d088030d7c1b984008a3716f403145178b2e15fa281c0b1224d13c61508b58814f0f9c05344d585ba1b7a269c15f0cbd12ce0b986bd02d50f8e2eb884a835701440d5414181a605020c5c62103160a8c259431d99ae0f8a094c621063a146c179812889a316f42bf40c181ae15e406044c98bde179c2bf41ab87fe06aa218c57909aa135c2a585330b8610c2053c629014d0dde02287130afa0dda105c33d04150c2626e8566843b08740ec42ef96b61e6a0d9c4b1036616da0a0c61f0d5e0c24291858681bf037c17e81990f360bbc0a0442d8c3a033c2818529061210b223dcebf002214321fdc467013e16da0d3c03d03320872087c10f004e069c84981cb2145069e0d3810f07ca001c01e835d80263dea0d3c10f20ee4112087c10f004e069c1ae810f07ca001c01e81a700263e7a1aec05f019e0ac600b9012834f043c83b905a821f009c1f2810f0562017c1ae83fb000e11ec22081a7007a004c7d6833d0ac63fe424ec5dd1072085c89989b4834f0f94013805f000e00f4309861500263ea47d286a713ba31343ac846f02063e9c3a68fab04960b9c0d3447b87ca009c158805f000e043c0b7803d00263c62237c3e50c3a37821fdc0270562017c08783e5000e00f40098fa287db20dc7fc435d804e0ac402f810f07ca001c01e804300263daa158c10f07ca004c7c582d31855069e4278807067606f40d3410fa0ee0ac41ae83e5004e017c0b783ed021e3c8c22090750a6e158c19e8ff90bba20e410b884d22b235a47e2410f87ca009c02f816f1e46110430983fb0c3241bc29b906d1b563d6c236810f08de36da1fdc3e50a6e313483643ed804e419a1aec0270562017c83b83e5241640fa186c0c901f615948de424f8fe6))))) (q (q (q (ReplayFast.packedGroup 6 0x39c309843b002600348758f9b22063c1214dc035016209c4113424b8446092c22e86150446092c00d90aa849702945f4921b0c2a0ed407b801b1e6d09061648c56844f067c04a422383fe169a10acc03038507fe00d84cb088d07ee1668dae824f029490d411580f6057c5884109873e036e03d81651621027e029809f00364244056d0990396004c0e68f74813f014c04f801b1e51027e05280530036424484e8fcf213203dc84b4053820e027c029810f002e009c018843d0b323ffa04fc0530036420a029c10700a6043c04f843d1855027e0838053021e017c01840538036014c0568107014a004c7c280172022036c10b811519ea027c1aa82c30386315c0844115807a0d3411340db807a31640e081c503de03e467a837d0859027e05280172022004c5e781151f09014e00d8f3500a6004c6008f9680a7004c09381ff02fe014c19d8017014a027c6df901f05ba33d204fc0a5038a17e406d901e80a7005c04f82ad0586071410b805321b1027e40287ef03fa092c8714053888207ec89287f308ce1eb4029809f0b6e407a093c107015a049c19d801702fe088c10a4227870210b210acdbf0bf2085480f86a7020600f4216836d0e99088e31686ad0eee1d0c10acdbf0eb217e2093c013024e07fe86e81cb039a3e5a093c017014a05fc09390e705ce214c6df85f9042e040c0fac0cb1ea905fe0098f96824f049c16182ad179e2024402821710761fbc62c81c103fa07bc12290d901f21242093c7770d5a18b40e181c518ae07bc10b80f903f60a643a187f30ac20e0c41d8ff919ea4072056c0ad0036005c00983a0815b049c7978127003602947998f391e3a072c19e801309ba3c5c0e68f31007a02b44f082b0824f2fa40bf8126835f18548864183888204fa0bfc1cb02fe006c0098f97039a43620bfc0a50882006c09fd0e901ce3f6a093c01b21b9041e0068107002e3b440098ebf003601fc777411d8e9606bc0b64115867633d2083c107001a006c781811500263d7c76241158c26009c1f280a50c2a3c3c785801302061d643138c4d1d8a032c3308227002e08dc3db8ed71aee16da083c01b001a3c0c08380271eba3c22083c01b001a3c0c75c8027014a3c247898f071d9603de22080e789ba038e1e0856c81b708f467a40cb892e138a063c0272105030612085ae815b0b0c1569149101215843dd80e702ea05c40b58373033e0d7a052c0ad0036038c05240ad814a009c00d80ad1b7d00b60e08c3906de00b205fc629018102b61f4817f239e02b2052c0db014a02fc16780cb003e0714116858c817f036c05f854517d102fe05280bf01ee041a05fc0c701b602940838455017e1cda083c0db086d03f6235846d2165036e06d80a501fa211c41440fd81b643f207dc05d022a14b206dc0a50396127c06d40f784560604267920118a606e206dc0a501b600fc222801b0bf102fe9008411030a066430580bf01fa07fc62d40db88660fe4052920101b6031c229844301ee17e42298be3020e0ff41f0875081ef3d8405240db8396036c0529201024e07d410a83f900860d4c07b83ab075a0e940b980fb0d4a0b1c6d291770e1d03ee07d813f0f46369438440fb81f60c340c1811d0e1103de02183f701ed085609c830703360492108c8850d4220842f8808d18cd07d616f80a508a6006c263414b8bce16ec1df40fd807e055407b40bf807e027404a84ab017d03de10a82230421036e0e380c7014a03dc0e2822d01b602940e2822d0aa903de16f859f0149036e16f820122b21a9407e40a588aa029427f80db014a456407b823f0b5103f60a4814b066e395206dc0a522b203dc11f80fd0a76031c8ac823f042e0ff406d82b1020f184c88440dba2b2085c35d80db046a433a07ec0a522b203dc11f810681ef03f485180a501fa456410b829b002603dc0fa833d03f61fcc3d690bf1e7a3e8c2208017224a014c1fd90268537422407ec0f701fa02948ac8217038e07d42b1829b03960ac41b583f91e56456410b84410576177429d835d02ea0cec0af803d033e05a21b5c20122b2085c16f8149066a46f40ba8f2b057711043d78ff88563158c19e81fb0bba1fcc8a283ef09810a6e0fa80a501ee03f48ac82170d76036c84982358ac60cf40fd8bcf0bba1fcc3f89145040a1304604872f0b1214e4324836b07961d5a0fac1f5021e031c00d90e883eb029400982df018e071c0a483c7079e005c1af800d1d92061476d40fd81ee029407e820122b20a6c16f81c720fe072c0fa84d901f60cd40f98139002e40120fac56323ca212c1f68f2481fb031c84740f7a10e02948ac821701fa427c009833d01ee005c42982e31f3e40840cc851481ef160415880f681fb031c87c40f78036003477f40a581ee07d415d82cf19f20e241c98615048e031c1678cf90ec6071411a81c30092036c009838f0ac6184c7d78017006a40d488f905d01fa257405288f287270b3c67c839285770aec41481f4857707d415d8415089603dc30a922319f20b0c25684938ac60cf41569149101220ec1f7856c889707d40e582bb082a03dc2258cf905861854850833d055a20143f7914d1f42320422ec01b21b5112e1c981f4882b07d407b80c70c2a005c81b894b076b006c87642bba11a07d2124c181006e3f9c4b0424785b608ec0e241f5a176026407b82490aaa) (ReplayFast.packedGroup 6 0x41e0f5858702720c0c0d2812481ff088409040ed8c0a180c33940cd80123d62056c0010c36412c30d80ad019a072c069c0151b563d6a066c6190c36415205fc61308a641b2056c61b20cd029e0008536814b00540088ff08117183430383c7074a0eac1d681af012e2f74387871906c501fe1eb82950a05014e1f38822807f13ec28c403b87c601d2000c01300a600fc03f80010076153a029c251007f01fc01f80010116009c6408053001a1392045c07f07ce0b4c03f80010076167400c815a80a711f4058814d22620eac68d40418a664262000c07f00820abc04580530002004c00b808b00fe009c05285210061029603f8f510399000604580530001027e2b983a31af1006e5c281fe80030004020807f07ce00fc0e3801b013e31343118041007e027c08187590d4e01fc0838b850e9a0b7408a877d0afa15ca00dc00100fe00fc35480d28003022c020807f007e029405f8001003602b2000c1030eb2029c3148577026213cc2b9825f0dfa000205fc08b0641029604f8041017e01fa020c5a3019a01fc08c804100be03b2020c07f019a04fc01f80ff00fe033409f85a3007e02941288637004e462c3e780411be611942fb83ba827f01fc2d18119007e022c352861d1cd6014a066c0cd023104c6352871909de1b6207fc6a716f9034e21e80d7086101fe03f80d3014a3f72069c08b01a6043c013813f0372071c05280b7009201fc01f80ff02fe054409882c681a704fc0dc8cf90586071c05280b7009201fc01f80ff02fe034c0a88feb1fc2124c7e54151814a3f247ec81511fa9034e052807f05ce06e406980a500fe005c7dc41b98372114c09f41b9819a05fe052807f01163f4209fc07f014a3f8c052807f027d054601f86bb02a226ec11a413f8c263f5a03fc00d027e022c087817f002601fc762417f827e022c087817e82c7058c79f417f801a0f6209fc13f0036436207fc0ff02fd06be1d28f00829b2e140b291c701b504fe01f81bb027e071c00d814d02fe16720a6c01b007e06ec09f81c70b3a03fe31686a70eb233e46fc814d05ba0b5c0f780ff01b505fe313875919f237e411f817b0cba0b5c151417b8c4e1d646fc823f0b4219740f786a082ab05945888274829b18b43ac8cf91bf208fc32e82d70d3207ca09fc13f003605fa09fc1bb007e071c09f91ef18a605ec16e814c827f006c0dd8035007e04fc0aa8b85016230042ce8cf9047e432416e80db033e025c04a851d090e0e7c0b985e7000a104c7334155806a071c15d815519f2083c6fc413f8036080c0dd803f180204fc111859c827f00fc05281c702aa33e46fc862505860b7416b8bf10792026421d9083035e06e409f90de837306bc249824a82ab17e40d7414d837207cc0aa9081045602dc15084cf07be06240a681f484a3004c7c54223970a33e416e829b01b5083e5f8829509e106e65a98c53045606e20fad113013506ee00d90d9040600fc04580a50376168c0fa80528377080c00d90af1e6a03342fc90e9037603dc86e41bb83760fa4009920f1f2d080e00d808b213507fe0af91c7022907d6116810303ea06ec116828707ea080c7aa41638c263cba08cc08b0a7503360458052807f0ac4066803f055e155201fc40d011600fc00d800d023236fc0bc8f0e823342d40bc8ef8807f0464066808b0c2a006c0b182c50aaa08b4006803f02f23bcc21b84df07a60cec8a4856305e9058e045800d026d00fe009803f1f0904de84881791dd1046640e80cc81a70fa4069911a819b033404580a50aaa33e46fc823f065e0b841be8119024e004c2ae413180be3202093c035226d046667c808b014a37e415c81c717e103f631387b2819b022c029856a813f027c045c1c7024e1ad41ae86271396022c1ac8313045a06ec1e9820f233207041d28329052a096413d408b8892022a04cc07b0d32134a045c35d0116090409386270d6a03540fd9205022a0e9417c82670aea0264066823f006e1c34864848722621612066c12706ba022c06a82fb04821ad40fd811505f202940e382c9086a004c00b84b48133049c06a835d0c4e022c12086b503f604541338575240a0ea41d281310132049c1ae808b01aa0bec35a8131048207ec08a82f9014a071c1648584813308fc01b829b21921224346860702dd022e04c830d06ba058c6fc8127240a022c01b822319f20b3405281ff0a021ad40e38bf1050a0a84128829f1296188c6988b5901fa18540669157123103f613e81371f16246448b80fd02310946093835d08de0c0415d4163814a049c0e380d504a20b24009800d02c5094609380a506ba11bc128430d824e0d7435a813106190b261ad89b119ea00f416442fb848226c417d811486270b341148342859326c490289c906b6126416483a706250bee1a882fb23310d7609389cb0aa90be61a882f912910bae3bc8bdc84a3006c21984db0c8103ce1688e8d028a1aac17582510ece17bc079403f807e111219bc5f702850c3600d800d1e050b9e00d80131e850b1e009800d1d75058e0b184368577006c32041278892049a158c0a524363f5a125c01b0d2506be00d8428824f16ac0d78557024d06be0d790f70c2a42ec0d7c223014a092c90d8615035e03dc7a0424b824e0f9400984191f15049e15882230496049c91842b18446092c85d812797d2049c00d861521da)) (q (ReplayFast.packedGroup 6 0xfa400b8f5b000a0f94001860b07ce181c29585bb02e604240ac8127832e245c46580771209025e00280b1034a050409681450aa20492036c003029602c40368593012b059406d8127038901b60a580b1000601fc036809503fe06940ab406d87ce0f940a5807f2252119c058860b036e000400b8005048a01b404b8141073e04b40a984a50fa61f1410b856120b60a4481f40978c1606dc00b815480ff02c430581b7000644c404b807f0756055e12380da82970f941f3814b04fa005c30581b704ee00040d88f5a8297055c1f4860d00060f9c303822d04a605340b280db04a207141be824b0296145c03742538c1a0f9430583e70c0e0c1c3c0870f0d1a1a140ac846084a3059461280da849708b400280030496059406d81c506fa05c2125c3070f02066c1d8422d82ae005c30581b7000a1834001860704e6042406d83ad07560c1c3878527031205ca0d7cdf90d4506261f4800500060f9c2bf818902d1055e306860b04961ddc0ab8109035e1d2a0abc24b0eee0f9430583e70c0e08b40ab868d05320c44244837902b211cc06d424b8002005c7ad860b036e0f941f3824a8213182c0db801704e604220d7c60b036e005c0d78251045a09cc1d580da84a30f9c0008f5b07ca092e13e82770363065c48b8015036106be1f3801700023d6c1f281af045a09f403ec197120a01f448b422d87ca182c1f386070eee055c34685bd091106be2b083e9002e182c0db80010c1a181c122827704e61ddc06d8743035e0c1c387850717ba1b4c83381c5042e130c42587ef03f240fa0adc3a902b604b409e842e82b70ebc1d4812481570fa400b80050c1a0f940018607096604b43878ff50286047c0ad409387d20f94298811f119a248c14180ab0722094c3d8406d87ca000c1f383ab0462024c2e58e1300da12220ffc3e507ce09f40588003012a172c24385f7094e2d641f5407f802e000c0589131012e0eac13a85b700fd077e05883e500060f9c89880950b96121c25284e68363122c82b4197832e41442369056832f11c4235905e82a30fa41f28150828b0fa400283e50006025c09685c30a55049e1be81268283000c1d283a70129005e3038b808023004400b8f5a8243016c0f5923704122e04131829306f6187c18d81d481ff04bc17b8c9500f503460f58397025e034417e8b1302420b0205dcc8f1842048a023c7f7114239da010c0ff017615640a080211372011c7b581b1028905ee7568621197a12342f383d5191d05162ac814113723eb42ac81410176065c0a2801f01a2072c0bd4145832e02ec010814500560c7a0a2cf7b067a3e9c7cf81451f5506c601880bb032e072c75f800b019e14320cbc0271f4503fe07f8f96808f062c31580470232077a0a2c4030ac6226c40f4133845a18ac0df825481ff02ec12540c18ab216ac0a040bb8ab2050401081eb20ee2e0491b8209189e006c5fa88751bf2080491a86030c3e0b0c10b823701fe04fc05d813103aa09141d580c1026605147c18f7f1ef23e04207843d1eed05160a28f6d1ee23da47b7840f087a3d9a0a2c579179d04ce7ba8f6509c23e72060c0c10a120e340b685611f4e3e5c7cf846905223daa046c08d08b10466310825908c6170c2f38c8e81e7044c17240a983d2189c1b8815f0655023604383a504f208dc0e04021804203ca041d18502be04640e040218aba1894723802119f204cc0a28b95056a186c5c0802707ca05fc0d8816f006e1484054817a80432c740b386251c8e009c1f281330c362e040418087172a44ec23b8cbd09020e543428021011a125c18e8b75191e1bec29782fd03ea1ae416e839880432e0465e8027047a057c0de8131032e037417b80210d721b8466b841d02450236041861b0c4a04cc5ca8e47170211dc65e84810cc2023473b86fb0c4a1984723802707ca07fc0e2852f19fa1b3c2f78764811b020c5ca84770c4a391c099861b170210742f781c50d9e0232041c61b1702189412880830816197a041c16704b219e40414259a3ba21820dfc1e91a0606fa128c26d0c3609a410f417b9d7e002c7a341459bf208fc67c86251c8e186c5c0826d06e2099467e888508ae21ac65e413381e626e42ae40f39f2e186c5c0824a81771a9c3ac817b003607ac91b805b079204cc07f80ba81b30364354814505a236bc17f82f701e60afc204423585fa0512111c12f03d648dc10482cf027d05063438f908237091c12440b9844605040f58209246e046c11a8ce701720c5211ac11b028207ac6fc8235004e106a11ac01908e9046e0a082091702187c301923702ba05dc0f586b300b6339c18a8c110af60db408d8121023905060ae8027046a05042ae83ff004e106c125c00f1d8908d623f85531e91088e0008f5a843f070c0e2823d06e1084626c8103168d083e26e90f0840f181c29e4203836207d408c8c3883ff07d4103823d087107d658e81b100f60bcc30d81b106e2076a066c00f0199051e06780f900f60c0c0cd812502d204b42a8814701de07120f9c42d04b907be067834083770c9c82041b98f7a32345ac417f96ae09942d64047a066011c5c8822d10de087c0bf836703d206fc16b821082ff08b44138c6682a314040a8415b9246238c082890882a314c45a3811f129904fe8938ce7066e126a098c5350606057a08cc37102be2ce208ac15f0411) (ReplayFast.packedGroup 6 0x68c29880ef01ea157c191408b81060d5404080770122024c1aa862701161d22049c57d21b1024604183550102181404580910afa1032048c3550e8a0ea41d681dc81171964389840c8103461404186270d4e040c3ac82df09ee020203bc627083e01dc2a586a702061d6401c8083230a0b7c27b835501031b6c08887428073189c35387590206063c11b823f0196159c5ab815f01f2027c3a185710ef21df401c80e080ff187c06e81db03d202041b84077883e012603b8049215e01fc8ac854a81031ab430f830505d501fe03f807d1b7d01fe1f4815d035501f60818f5522b2032a03bc0530c4e01dc796806d1bf233e41048c5b03ce03e403c8eef004600dc1708187001607cc808407780ee3cd43138df918b6079c07c8dbf00f31a9c3ac817f098a1d0c3be882080ef3cd4036c05300463d543138cf90cc2316c3af82e080d7189c3ac85af1af215cc2e286fd025607940764067a30a03e2032c3c5074e044a030c6610cba12bc5b7405381aa26c44e49205064e014c8cd805d82be0dc40e040539396029a01fc5f1007317dc27e402f867a07f46dc87f08047060401b80c900ba00fc0b5819f0046059416a91d90471008e01f89610192060402e803702d6067c0118025005e0664200834d02ee0f342679159007201ec16a8484807f01740008023005e00fc2ba85c10b7a0ce40299159048e0d7c2b2853680a700fc2e083390b7a16ec2ba80c900ba00940008023005e060401b823b06be0f1c28f85650f36019c8be403f819201740128001030201941e6823b00a617bc2ca851905161e2419882df05a600fc0b282ed0a6d014e03283cd00ba01ac059806100a605dc2bf80910a460b5407c85b302c9019602e806b0166014c064802502ee165c032857f048e316c2da406b80c2014c0c08037236201ac11f84ba80c3032402e802502ee060401b85f10bee02d403581b3094a1e2403084fb04724604100406785be14da030c1812362017401b80c905aa05940cf82cb013501760118177005e060401b80c900ba01848d8806b0476092403385970bd2113c2bf4067806e0604030806b004600bc064805d236208ec1248597047e0cb422d406180a6019c02e80c9005e008c08d85970962116c6fc80610fd5019e02e802302ee00bc06483cd00ce08ec1248061018617c42f485f70afe117c03b405d80c2060401b80c900da01f42f785f70f2601e40d4857d08b608fc6fc83c300b901f6036807700f301e42c880fa80f304ec16a823880ef05dc0c0803701921e240d4859509f60b7c1008239066a45f2036c177030200dc06485e50bce15d40b5819d0b961e2437784fb16921412011c02300a60604064822b016e0f34036806108b600e62f7859b0f11008e03b8023032600e2011c077000a014c0bb8181006e146411c8023044a08bc119807b064e0b640f78b411f8e13ea011c2390a32001402980c900ba0f34036859b08b6028c31583bd00460c9c1a0403980ee060409d8079069201ec11281ad00ba133c01c860b104501e609d8077030200dc064842d041a01ec24a80ae80ef0d4c2c7403f80ce00140bb8181006e0ce4216819b0f2601ec2f885f702760b6401f4073855a4242036c05d09620f32033c181006e01ac14e83cc80c3032401b8010800b0014931402f81aa00dc0c082cf038608e40e2833502ca0d3c28f8528804b001488d4011800e001600e86070c160fa400b8001036e00141e3831703e247642c18c59170a315c89c8501168e0ccc1c3891911c2243c4a882810a9207843f49247002204d2002c00107d2005c1f2860b07ce181c017806700da14c408f80731eb6001466c83ab004a09f42e5807c804b0f9430583e70c0e250c3468196800b00041f4801700e63d6c1f2802f00da047c29880671fea0014001890900ee250c04080791236233408483a5124604144718025038201840b44077805e01cc1f2800307ce0bc403b848919ba02f42528ff707d501de1f283e700e609f41f4802f00da14c400b8001023e24247ad806707923fd400280030c16181c2f485bd0b9205cc084839d12361a144918077020a23344718025035d01ce0338005000601cc13883ab073e01fc21583e5005e0fa400b800100da047c2988ff50162019c0a0892300e60eac484810511c609c403f83e7090e17dc25284e7028501ce0588067028201cc1f2802f07d2005c000806d023e14c4024801d2262246c049866503be07fa036c067000601b4058822700da02c4033802f0006022a03ec261091101b60008017005e00447fa4067805e00041f48017000a18341f280030c0e05340b280db04a202540e282db06fa0b340a8830b02fa05a2017c60b036e00041f4801700060074080806d005e05342d6816501b6094404a81c506c20b6c139837d0e3a14045a38069123224a44888951004a0e2c13f832511c100be0cd806d07d200141f2815b015600bc00083e9002e01b404b80050c1a0f94001860700ce04b41a2814f038214ac030833e80cf0f9c7ad83c507ca182c30380670d1a01f2055c02f017a01b404b83c900020f941f382f119c6122415285bd0b9202aa017c001002e01b404b8f5b000a0f94001860b07ce181c017812d074a0ea41ce812704fa1a14254842b0911049e1f2860b07ce181c3468126805f01b40a2813d0a9a00ba0a2cce30002))) (q (q (ReplayFast.packedGroup 6 0x3c00a801900423bb40f58007011e403a070c1eb011f070461c81c302620754062808f01c103b62768012818f0dc42d6405183d6014491b8209189e04841bd91c307920d2c0f6401381de004a062c25b04d601ea009c013004e027e002859c802720740638013013e03b40138b8100163c0a04fc02721d2004c30f861b0c0a03b401380c521c60cf404f40c5804e439a04fc20b0eda141c04f80c481df0064076c0ed002a30047a640ed804e407a075c0012095004e0138c01002616147ad40bf85ee480a021c2210219000e07580bf0b3e2d5c819822900f6000c02140eb8382084c02140bb8c42009c05d40038c16000c1768160816f0bdc05b40bb82f617dc05d40bf817e412a074c5ab0a6d010e0218006813f158404f403f807e479a070c03f0375036e01f823481af00fc08340d5807e1262069c03f0565033e01f84b2819b00fc15e40c9807e0afa061c03f065902f601f82e4817300fc38640b7807e045a059c03f07b502c601f816e815f00fc8be4031807e00c2055c03f223502a601f8c80814f00fc5cb4025807e0092052c03f1361028e01f91fc814300fc8cd409f807e135a04dc03f02d1026601f812c800f00fc0034097807e05ca04ac03f02e1023601f81cc81030344111407d8046061203cc03d037101961e38064801b0034066401380260292033c03d085900ce002803280bf02e425b4041807e13e200fc03f003e0e6a01fc07900ce017c0e5803f0016010203cc00100be072c825407783d6307a036c027213501ae013859c80bf035c02f40678032010202fc0410032437485f80d500be428a029c1bd03b6074c0ec4041819e0102028c3d7079e090c62d4041a02a072c8b7403f8a8642ba01cc4a70135004600a80091ddd0016000800507e600fc02040058022014c01c81b5000200148224039802200e4022c00120a900e60008011008200143778713089a11448dd857d07ce00e4313806b020615cc8e280a109ee19f42e4801906ee123c0cc8ff4808300440299044807300040678011007200647f740398396419a008c1c700ce035c06780c9002201440228041012200e403e404181ae014c01f8040808b014c03380d720ee0114274806d00164032036c1cb22fd0146028805300ce033c0e3856b00f201b2033c06700a201aa033c01100d6063c03e8039046e019c040406b800214dc04680530ad600fc0358077012a00542ae40958022189c3e2803d033215f4216809309322ccc11e80608127020c103804a80ef26a407c8355069a0bcc0f481f503aa01dc0ed4091803201b2046c0530ad60234036406b846e01aa046c00100f3006401f40779b5609e2036d219202901ae0f381c080930054010401180a6008c01b823f1bf233e4104806d18b6079c07c801105c20f140c38ed3015210b44108c3f061e1ab407440119bf2079c11f862700f1001682d8049209600fc01b80050396003c0088ee0800b00141cd806b20cd00161cd857b007e01dc00c8ff3000a3b7a03bc0230af608442b084c1109620dc212843b047e3d52035c103182213bc0354049809200fc03b85370d4e1d6403e809f047a057c16b86db04ae070a03bc0d701a603f2024cf230092416c2b0857b042201dc7fc8839109a130483340778af608442b089a9007e40e4824801909823fbc007913d1096214476e87ef101626f419d8cf5078a006c29b4049807e0124031c0151eb501260648f2320b600fc1f98627007a012425c904b088214dc35381030eb201f410082df047a1b6c12b8355033e027c0b487430ac203c43bc83a9152e049408f4049809241241b285368093419c1b2839a807f189c02483e5090600fa026c02707ca018c2758404807f012402283e500ee0124022803f051214da01fc0490c320134013808d0206024403e80cb046e159c01f86a081231bbc2be8194811b01240228536809b0124026828c80ef313429b404d8092014c8dd810f008a017c0678edd00163fba022d077009a0114067805f004e022c272404587ca05bc83b862704b2129402283d1047a1d7c1a6865d104219dc0b38b6f0e89011623783e502de01dc83b82590c4204cc62f8091008a15f40c6816703a211e40b8808d035204a40f380f881230964252862107ca125c20e8123191e07d416983b280ef41dc12c84a50c420f9461a8083008a00f41e28497023210740fa8122809b0f9483b89b9009a30d401e802100ee01fe004922a80ef002477a404d87ca188469889b900a6189c075804d037e19848ca875f16661cd4399816d0316019404c404d80ee0f943108d311372014c075871320ee013403f850e8117002c80a4077819e01da03fc027047a188423790771372017c03b80bb0bee32f403f846705c6486c04582ab101220ec211844106d1022e162856e809b1c4c4dc8fdd009a0b1487b404d8e263f7438990bb004e08f41f286211a6226e402980eb0a021c4c237907700be083c03b80bb1e7617bc2fb838d1b2e01fc14b8aaf176a01344e1407f997a0f9422c8b9506e221ac8f3877b02f501de11e90770c4204c422c81e901e5012682a80770092152c028803880930124028854a80ef008c03b862701060f141e483550102022c0e2807f01260244359831502ba0db408e409181060d54040918507920f1403f871d038a082420b80c921b20114174814702e2) (ReplayFast.packedGroup 6 0x29401d802900ea0054036802b083e007400480ee803b0f9403680b10056188400a801d105a00f40cc804d00f2029c05e8467039e033c01b856106324342014c01300e600ac31083e5003a01b420f863f0162002402f8029105a013401790d4807701cc015862107ca0074036841f21a602c400480ef005220b402690d7005f306c03c401580ea00bc0368015001605e4052802b00ad005603a8015128e144a00ac07300da00547c5808b1dee01ac77d8efd0a16158c19e803b1811022e00b82d280eb00bc29d404f81160004027861f0a81013e0008011005e01b402784a3001604dc0bc80a500af01ac77e404f80020044017806d009e015c035c4a100e5015e001801701620142027c001002200bc036841f009e3bf480d810f0032002a027c001002201b403a8c091096013c05880171de9013e039806d0ac600bc027833d0bae431a027c43f212900be050800d00d600bc8a3800a805f000c036841f0c4200a40178639009e1552006c12f03d6005c0068057000d028606d855480db00c41fe4037818a0664720838106ea026a008c001002200dc036409f802a002a01bc037010b003c005406d8002004401b800b1dea005c0038015007a0082022c2cf008900de83b803700623bc202ec009004100de01883e5007e00247c340118022000200dc12f043e0b3402e4011803600440978045059a01740368037083101b600880c1003600341db812f083e0b3402e82f700da1814042801500162e5413680ba8023006c002841f00c2008404f801100b60452008c0ad0021027e050841f003601841e380af013e01dc0f582090016023e047813e815f004c00d8005083e027c5c0807704c6035c30f800b217e0064203409f883e006c0308021000a027c056d0cf015a002477440ad802602940048ef2814b093c03940a187ca005c04fc41f00360184008802080c3000c002803d007e181c305882d006e020c10f83dd012e340c02982e106fa0dfc0308094812f2d5c0854037802e181c01e83c5033e0bb407680d48037001420f801b00fa05fc01b8021007e067c2b282ed0103028c2de8188806f00dc05c823f0412004203ec013047e316c1048023006e33e400280e905c200fc1b9837d012a01bc0c884c903c9006e01b80c7000d000607580010c2600c4836800120b6006c0098073000214dc833807d1f8a1374040843b08823c8c2d5823f19f241147aa82c30a8e41d203ec0130002419c5a482df1e46052422091d92392001426c80e320e9006e009800120b614dc2d5801b021e002c00c8ff5002a3d6c01281a51e4611040408fc522b2080428a81c9000a01f2040c01320ce039c002907480f700247bd4073800601cc005800f1dca000481f8073001601ec00c900480f701cc0058015002e001c83f8f6b01c2225a03bc00d021d01ce039862100823dac5c080091dc901ce000903e808b02dc10f402f814a20b409780a100f5002e0228f350016025c84d400d815e0202005c031001a42ac069800d005e0a9c06f8003001601dc04f83f0805f0004823400d8002003404f907500020034018905b01a614dc22080df01ee158c19e8fbb1f7d003606982a70062003400590d8801b167406f80f100ed002e2ce80050a96004c84d859d01be000c039844107e242e42b1800b23ca2e2c1a3884b08ce42cc3f78887015a0d5a005c4412172000c84d83f11e06037c26c80cd099a00bc17186050d4a00340058c3f03ba42dc80880c92165033622090b921363c0c06f8245019a46b4006800b1012404441d8b71084d033622082e3048a3c0c022800b001a40440d381d480e7426c2ce863b01be000c0668e011c0a0fc485c85630ada177441c883d0432086c899884d040a1e748d6807309821cbc1479170819b426c0c180df22b2085c8f990e880af449c02b8208818f181c30680c705ee0332039c00321220fc403940e99bf233e40f4921c812f16ac2a54045812e16740228df903d63c0a04bc0b10c0e00dc022859d0a9600140bf82ed00ca025c0c485bd0aca0032063c12f03ee0b3406340df8006420a069c01321b90036004800d0042106a064d0b900060914135889d0ac2066406940038002000a00fc01f01e600040749044803f0004770801f0002000c0468eed1e06037c7868a6d01923c3c30a8ef481bf3c4478380df081e00640098edb000a3b6431f8ecc803f004c0008f090026007c82180f3802e00fa00fc0af0026007c82440af848207ac05780d1189e449c06280ff03a903be00981c700063e247b18f87049e017c7ca40ed905a00f48c2807b018a019410e40d9815603140a081dc806709b401940af859e48da035c47b00161432031c58b015d00ce30d837103ae01ea013c5bd090d004e009802700d5004e6008013002a3e2a009c013004e14ec0138063006603642aa40138c26004a05fc00f2449018e30980628027004c013801509da3e92031c00120da009e013800100c614da013c5ab004d018e01386b700c601b61a780be80c7009c35b81fb025e0172013c06d00c6009c022406d903a009c031908301da018c03640ed804e001403180ed03d603bc60f40ed80260fa41698021004e018c07640f1800a03be19e90e881db0024781406381de018c1f48013002a0b4c010408f83d6001c047804880c703bc00080ed00c503be000904507d2)) (q (ReplayFast.packedGroup 5 0x59c6e9826d0066011c0af817f05ba1d841cc80cb0cc1000e0018b950c4200844ab83ab017a15a2007c00d0055001e0208011000200740068007002e002c00780191dae0bbc0f74007801a007417180070586005416e8041003e2c3c06e401f8016003c009800b003e0aac40491451e223c241848eca802b001c00b801505ee0bf416680c506e2021c048800a802b12b400e8007002e0b841b9837d001a0b8c16180150026455c4144015a456486c07280672431001e0e282e3002e001c0af813105ee01cc00682170082002c7678019001e30f40028eda800f004c00a837507060e041e28017007a026c0cc81a1012a008c187802500e209bc210857f000e16543068026804b004c00e803d002a0dd41c0809b03420e0c012808d0172001c24385f10bee183427e802789aa1552012c03d002a0dd41c0809b0332005c1e28023061e0e0c00680bf001639ec37d86f70db61552011c01506ea26fc306803e802b000c10a8017015600d4303802319f207140e181f7047609ac03282ed002a0272011c0170156181c029882d018e030c0128043004601f4002809700ca02042b24025806a16940ee80c506fa01a4044809a804702ac3038053038220b401a80c3039e010c011912f0aca02d41b8837d00de12ec04a40238156181c02981c1006a00541be80690462026a00ac0ab0c16181c05480c306e2005403282a9016a009c05140178a6a07a4006845916ae002c007922a801b000c00b8023004a00341eb83cf04860822006c003004600940468077003a003400b81eb00a2313c104802d018a090c1b7813d03aa016420987d500710036068800c8047005c2a79077013d005e0f58017003a41dc6fc8209001603cc02d808e803b0074011801720ee027c02580208047004c039801d004600bc049802122b2085c5a48083060646141018005033600c404c8507013e3acc5ca8ead0a4a02cc122817503f21fcc3d6883b228a00a425f83ef00aa002475c402f803a008c049802b80fe0082014c0131e7a43fc1c290ee804700740228023005215a40104029811a018200ec0030052008c00e8555040245640f383b916e6184c912800900ce3e92014c0230aaa000c10082df16ae07ac031401d800607ac09c802c802b02ac30380d8802300040088015003a14ec27f8554803b000c00e8029230a155416f802300c500a60f582010aa9007600e81eb002e001c04582b6803b01cc014801d00da3bd486390cd234e433c01585630f3e008c0b1402b80e60cf401d8084805300ac005851303d6003c77a40158026004400a81e2803b004c2d440159fae0004008804f002a021400a807500da) (q (ReplayFast.packedGroup 2 0x1600280098042153a002c00b000a0bdc00d400580160b8c0068005001e00540b3807300123c34789824d09990056007800b000a00340048f07014a3c4a007c00d00f63bb2001c00700220004001854f00170034004922480070034010800316ae01fa001c00f001a0074024800b0006004c5ca83e50c4a) (ReplayFast.packedGroup 1 0x8011000e000c04f80088007000400880070006004c00285a9001a001402e80131e11)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32199 : (runProg 6 (evenMask 217) (s32199,get4 s32199 0) p32199).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h52 h66 h67 h77 h82 h98 h116
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u13 := (R u77 Z618 77)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s32199 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3553,Z7335,(R u65 Z28 65)⟩,⟨Z1071,Z4920,Z1071,Z1071⟩,⟨(R Z1814 u67 67),Z5706,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u112 Z2487 112),(R Z6533 u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z320,Z3832,(R Z7648 u98 98),Z320⟩,⟨(R u32 Z1206 32),Z5067,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2020,Z5861,Z2020,Z2020⟩,⟨Z2833,Z6640,Z2833,Z2833⟩⟩,⟨⟨Z512,Z4216,(R (R Z7820 u52 52) u116 116),Z512⟩,⟨Z1402,Z5216,Z1402,Z1402⟩,⟨(R Z2186 u98 98),(R Z6130 u98 98),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3044,Z6849,Z3044,Z3044⟩⟩,⟨⟨(R u77 Z702 77),Z4757,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u96 Z1559 96),Z5564,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2349 48),Z6286,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3255,Z7126,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z159,Z3617,(R (R Z7371 u52 52) u116 116),Z159⟩,⟨(R Z1121 u18 18),Z4957,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1873,Z5743,Z1873,Z1873⟩,⟨(R u113 Z2617 113),(R Z6557 u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z354,Z3874,Z7709,Z354⟩,⟨(R u96 Z1244 96),Z5109,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2048 48),Z5998,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2891 u116 116),Z6676,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z554,Z4468,Z554,Z554⟩,⟨(R u32 Z1426 32),Z5259,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2230,Z6158,Z2230,Z2230⟩,⟨(R Z3103 u116 116),Z6929,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u77 Z765 77),Z4778,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u96 Z1601 96),Z5588,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2388 112),Z6420,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3333,Z7149,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3677,Z7576,(R u65 Z233 65)⟩,⟨Z1141,Z5000,Z1141,Z1141⟩,⟨Z1931,Z5797,Z1931,Z1931⟩,⟨(R u50 Z2747 50),Z6584,(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨Z403,Z3992,(R Z7749 u98 98),Z403⟩,⟨(R Z1306 u81 81),Z5137,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6052,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2959,Z6739,Z2959,Z2959⟩⟩,⟨⟨Z612,Z4620,Z612,Z612⟩,⟨(R Z1490 u13 13),Z5417,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u48 Z2253 48),Z6202,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3152,(R (R Z7024 u52 52) u116 116),Z3152,Z3152⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z4828,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R u32 Z1639 32),Z5632,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2431 112),Z6450,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3436,Z7219,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z287,Z3758,Z7609,Z287⟩,⟨Z1186,Z5042,Z1186,Z1186⟩,⟨Z1974,Z5831,Z1974,Z1974⟩,⟨(R Z2785 u114 114),Z6612,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z475,Z4096,(R (R Z7782 u52 52) u116 116),Z475⟩,⟨Z1356,Z5160,Z1356,Z1356⟩,⟨Z2153,Z6090,Z2153,Z2153⟩,⟨(R Z2998 u114 114),(R (R Z6812 u52 52) u116 116),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u77 Z659 77),Z4720,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨Z1519,Z5520,Z1519,Z1519⟩,⟨Z2295,Z6252,Z2295,Z2295⟩,⟨Z3202,Z7106,Z3202,Z3202⟩⟩,⟨⟨(R Z1010 u18 18),Z4900,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u96 Z1657 96),Z5679,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2469 48),Z6492,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3506,(R (R Z7272 u52 52) u116 116),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3560,Z7339,(R u3 (R u1 Z89 1) 3)⟩,⟨Z1078,Z4926,Z1078,Z1078⟩,⟨Z1819,Z5724,Z1819,Z1819⟩,⟨(R u113 Z2515 113),(R Z6538 u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z334,Z3859,(R (R Z7667 u52 52) u116 116),Z334⟩,⟨(R u32 Z1215 32),Z5071,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2025,Z5867,Z2025,Z2025⟩,⟨Z2837,Z6648,Z2837,Z2837⟩⟩,⟨⟨(R u3 Z520 3),Z4232,(R (R Z7836 u52 52) u116 116),(R u3 Z520 3)⟩,⟨Z1406,Z5227,Z1406,Z1406⟩,⟨Z2201,Z6136,Z2201,Z2201⟩,⟨Z3048,(R (R Z6863 u52 52) u116 116),Z3048,Z3048⟩⟩,⟨⟨(R u77 Z706 77),Z4762,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u32 Z1573 32),Z5571,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2359 48),Z6292,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3264,(R Z7130 u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z186,Z3641,(R (R Z7383 u52 52) u116 116),Z186⟩,⟨(R u82 Z1126 82),Z4979,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z1899,Z5761,Z1899,Z1899⟩,⟨(R u113 Z2713 113),(R Z6562 u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z360,Z3878,(R (R Z7720 u52 52) u116 116),Z360⟩,⟨Z1255,Z5116,Z1255,Z1255⟩,⟨(R u112 Z2064 112),Z6014,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2927 113),Z6688,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z562 u67 67),Z4528,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1444 96),Z5277,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2235,Z6165,Z2235,Z2235⟩,⟨Z3109,Z6983,Z3109,Z3109⟩⟩,⟨⟨Z775,Z4798,Z775,Z775⟩,⟨(R u96 Z1605 96),Z5597,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2402 48),(R (R Z6426 u52 52) u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3341,(R (R Z7160 u52 52) u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z247,Z3699,(R Z7590 u98 98),Z247⟩,⟨Z1160,Z5019,Z1160,Z1160⟩,⟨Z1948,Z5806,Z1948,Z1948⟩,⟨(R u50 Z2751 50),Z6590,(R u50 Z2751 50),(R u50 Z2751 50)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z4016,(R (R (R Z7755 u52 52) u98 98) u116 116),(R u77 (R u65 Z437 65) 77)⟩,⟨(R u82 Z1335 82),Z5141,(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨Z2113,(R Z6062 u98 98),Z2113,Z2113⟩,⟨Z2965,Z6747,Z2965,Z2965⟩⟩,⟨⟨(R u77 Z645 77),Z4644,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u77 Z1500 77),Z5436,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u48 Z2261 48),(R (R Z6212 u52 52) u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3156,Z7059,Z3156,Z3156⟩⟩,⟨⟨Z941,Z4843,Z941,Z941⟩,⟨(R u96 Z1645 96),Z5641,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2435 112),Z6458,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3452,(R Z7228 u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3763,Z7615,(R Z294 u66 66)⟩,⟨Z1190,Z5050,Z1190,Z1190⟩,⟨Z1989,Z5836,Z1989,Z1989⟩,⟨Z2796,Z6622,Z2796,Z2796⟩⟩,⟨⟨Z486,Z4140,(R (R Z7786 u52 52) u116 116),Z486⟩,⟨Z1376,Z5172,Z1376,Z1376⟩,⟨Z2158,Z6100,Z2158,Z2158⟩,⟨Z3009,(R Z6829 u98 98),Z3009,Z3009⟩⟩,⟨⟨(R u77 Z665 77),Z4736,(R u77 Z665 77),(R u77 Z665 77)⟩,⟨(R u32 Z1531 32),Z5531,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2319 u13 13),Z6260,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3210,Z7111,Z3210,Z3210⟩⟩,⟨⟨(R u82 Z1017 82),Z4907,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5686,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2474 112),Z6500,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3514,(R (R Z7281 u52 52) u116 116),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3575,(R Z7353 u98 98),(R u3 (R u1 Z99 1) 3)⟩,⟨(R Z1091 u81 81),Z4930,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1844 u52 52),Z5730,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R (R (R Z6546 u52 52) u98 98) u116 116),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨Z342,Z3863,(R Z7688 u98 98),Z342⟩,⟨(R u32 Z1221 32),Z5094,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2029,Z5872,Z2029,Z2029⟩,⟨Z2864,(R (R Z6656 u52 52) u116 116),Z2864,Z2864⟩⟩,⟨⟨Z539,Z4344,Z539,Z539⟩,⟨Z1410,Z5234,Z1410,Z1410⟩,⟨Z2206,Z6144,Z2206,Z2206⟩,⟨Z3052,(R (R Z6872 u52 52) u116 116),Z3052,Z3052⟩⟩,⟨⟨(R Z746 u13 13),Z4769,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u32 Z1577 32),Z5577,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2363 48),Z6408,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7134 u98 98),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3660,(R (R Z7387 u52 52) u116 116),(R (R Z190 u66 66) u67 67)⟩,⟨Z1130,Z4985,Z1130,Z1130⟩,⟨Z1911,Z5772,Z1911,Z1911⟩,⟨(R u113 Z2720 113),Z6570,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z380,Z3882,(R Z7736 u98 98),Z380⟩,⟨Z1281,Z5121,Z1281,Z1281⟩,⟨(R u112 Z2071 112),Z6026,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2934 113),Z6700,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z567,Z4568,Z567,Z567⟩,⟨(R u96 Z1451 96),Z5287,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2239,Z6184,Z2239,Z2239⟩,⟨(R (R Z3131 u53 53) u57 57),Z7001,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4812,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1624,Z5615,Z1624,Z1624⟩,⟨(R u48 Z2406 48),Z6434,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3392,Z7167,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z267,Z3706,Z7597,Z267⟩,⟨Z1172,Z5024,Z1172,Z1172⟩,⟨Z1958,Z5816,Z1958,Z1958⟩,⟨Z2770,Z6597,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z446 65),Z4048,(R Z7760 u98 98),(R u65 Z446 65)⟩,⟨(R u82 Z1342 82),Z5148,(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨Z2131,Z6072,Z2131,Z2131⟩,⟨Z2982,(R Z6769 u98 98),Z2982,Z2982⟩⟩,⟨⟨(R u77 Z650 77),Z4664,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨Z1505,Z5473,Z1505,Z1505⟩,⟨(R u112 Z2275 112),Z6224,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3175,Z7064,Z3175,Z3175⟩⟩,⟨⟨Z971,Z4859,Z971,Z971⟩,⟨(R u96 Z1649 96),Z5652,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2457 48),Z6466,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3458,(R (R Z7242 u52 52) u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3823,(R (R Z7620 u52 52) u116 116),(R Z299 u66 66)⟩,⟨Z1194,Z5057,Z1194,Z1194⟩,⟨Z1996,Z5842,Z1996,Z1996⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z6629 u52 52) u116 116),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z498,Z4168,Z7800,Z498⟩,⟨Z1389,Z5181,Z1389,Z1389⟩,⟨Z2166,Z6108,Z2166,Z2166⟩,⟨Z3026,(R Z6840 u98 98),Z3026,Z3026⟩⟩,⟨⟨(R u77 Z669 77),Z4743,(R u77 Z669 77),(R u77 Z669 77)⟩,⟨(R u32 Z1535 32),Z5539,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u77 Z2331 77),Z6266,(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3234,Z7117,Z3234,Z3234⟩⟩,⟨⟨(R u82 Z1029 82),Z4911,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5693,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2478 112),(R (R Z6510 u52 52) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3522,Z7323,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3613,(R Z7360 u98 98),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1098,Z4934,Z1098,Z1098⟩,⟨(R (R Z1868 u98 98) u116 116),Z5737,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u113 Z2613 113),(R Z6552 u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z349 u67 67),Z3870,Z7698,(R Z349 u67 67)⟩,⟨(R u96 Z1236 96),Z5105,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2041 48),Z5966,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2870,(R (R Z6664 u52 52) u116 116),Z2870,Z2870⟩⟩,⟨⟨Z545,Z4396,Z545,Z545⟩,⟨(R u32 Z1414 32),Z5249,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2223,Z6150,Z2223,Z2223⟩,⟨Z3081,(R (R Z6895 u52 52) u116 116),Z3081,Z3081⟩⟩,⟨⟨(R u77 Z761 77),Z4774,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u32 Z1581 32),Z5582,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2378 112),Z6413,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7140,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3666,(R Z7568 u98 98),(R u65 Z226 65)⟩,⟨Z1137,Z4993,Z1137,Z1137⟩,⟨Z1923,Z5785,Z1923,Z1923⟩,⟨Z2731,(R (R Z6577 u52 52) u116 116),Z2731,Z2731⟩⟩,⟨⟨Z386,Z3886,(R Z7740 u98 98),Z386⟩,⟨Z1296,Z5128,Z1296,Z1296⟩,⟨Z2083,Z6036,Z2083,Z2083⟩,⟨Z2942,(R (R Z6725 u52 52) u116 116),Z2942,Z2942⟩⟩,⟨⟨Z593,Z4596,Z593,Z593⟩,⟨(R u96 Z1458 96),Z5312,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2243 48),(R Z6194 u98 98),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3141,Z7008,Z3141,Z3141⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4819,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1632 32),Z5620,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2411 48),Z6444,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3412,(R (R Z7182 u52 52) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z277,Z3719,Z7603,Z277⟩,⟨Z1178,Z5036,Z1178,Z1178⟩,⟨Z1970,Z5826,Z1970,Z1970⟩,⟨Z2780,Z6602,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z452 65),Z4068,(R (R Z7770 u52 52) u116 116),(R u65 Z452 65)⟩,⟨Z1349,Z5156,Z1349,Z1349⟩,⟨Z2136,(R (R Z6080 u52 52) u116 116),Z2136,Z2136⟩,⟨(R Z2993 u114 114),Z6774,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u77 Z654 77),Z4688,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1510,Z5493,Z1510,Z1510⟩,⟨(R u112 Z2285 112),Z6244,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3189,Z7098,Z3189,Z3189⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4868,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u96 Z1653 96),Z5661,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2462 48),(R (R Z6472 u52 52) u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3467,(R Z7256 u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z309,Z3828,Z7630,Z309⟩,⟨Z1198,Z5063,Z1198,Z1198⟩,⟨Z2014,Z5852,Z2014,Z2014⟩,⟨Z2823,Z6633,Z2823,Z2823⟩⟩,⟨⟨(R Z507 u66 66),Z4188,(R (R Z7807 u52 52) u116 116),(R Z507 u66 66)⟩,⟨Z1398,Z5192,Z1398,Z1398⟩,⟨Z2181,Z6124,Z2181,Z2181⟩,⟨Z3038,(R Z6845 u98 98),Z3038,Z3038⟩⟩,⟨⟨(R Z693 u13 13),Z4750,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u96 Z1549 96),Z5558,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u77 Z2339 77),Z6276,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3250,Z7121,Z3250,Z3250⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4915,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1796,Z5699,Z1796,Z1796⟩,⟨(R u112 Z2482 112),Z6520,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3531,Z7329,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3555,Z7336,(R u65 Z30 65)⟩,⟨Z1072,Z4922,Z1072,Z1072⟩,⟨(R Z1815 u67 67),Z5707,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u113 Z2511 113),(R Z6534 u98 98),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z328,Z3852,(R (R Z7654 u52 52) u116 116),Z328⟩,⟨(R u32 Z1209 32),Z5068,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2022,Z5862,Z2022,Z2022⟩,⟨Z2834,Z6641,Z2834,Z2834⟩⟩,⟨⟨(R u3 Z517 3),Z4220,Z7824,(R u3 Z517 3)⟩,⟨Z1403,Z5217,Z1403,Z1403⟩,⟨(R Z2187 u98 98),(R Z6132 u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3045,(R (R Z6850 u52 52) u116 116),Z3045,Z3045⟩⟩,⟨⟨(R u77 Z703 77),Z4758,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u96 Z1560 96),Z5565,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2350 48),Z6288,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3260,Z7127,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z161,Z3620,Z7372,Z161⟩,⟨(R u82 Z1122 82),Z4970,(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5749,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R Z2626 u116 116),(R Z6558 u98 98),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z356,Z3875,(R (R Z7712 u52 52) u116 116),Z356⟩,⟨(R u96 Z1245 96),Z5111,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2050 48),Z6002,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2892 u116 116),Z6680,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z557,Z4492,Z557,Z557⟩,⟨(R u32 Z1431 32),Z5261,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2231,Z6160,Z2231,Z2231⟩,⟨(R Z3104 u116 116),(R (R Z6965 u52 52) u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u77 Z766 77),Z4779,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u96 Z1602 96),Z5589,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2389 112),Z6422,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3335,(R (R Z7152 u52 52) u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z3679,Z7581,(R u77 (R u65 Z237 65) 77)⟩,⟨Z1145,Z5001,Z1145,Z1145⟩,⟨Z1934,Z5800,Z1934,Z1934⟩,⟨Z2748,Z6585,Z2748,Z2748⟩⟩,⟨⟨Z404,Z3996,(R Z7751 u98 98),Z404⟩,⟨Z1307,Z5138,Z1307,Z1307⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6058,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2962,Z6740,Z2962,Z2962⟩⟩,⟨⟨Z614,Z4628,Z614,Z614⟩,⟨Z1497,Z5422,Z1497,Z1497⟩,⟨(R u48 Z2254 48),Z6205,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3153,Z7044,Z3153,Z3153⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z4831,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R u32 Z1642 32),Z5636,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2432 112),Z6452,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3437,Z7220,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z288,Z3759,Z7610,Z288⟩,⟨Z1187,Z5045,Z1187,Z1187⟩,⟨(R Z1975 u98 98),Z5832,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2786 u114 114),Z6614,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z478,Z4100,(R (R Z7783 u52 52) u116 116),Z478⟩,⟨Z1360,Z5163,Z1360,Z1360⟩,⟨Z2155,Z6092,Z2155,Z2155⟩,⟨Z2999,Z6813,Z2999,Z2999⟩⟩,⟨⟨(R u77 Z660 77),Z4732,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u32 Z1520 32),Z5524,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2312,(R Z6253 u98 98),Z2312,Z2312⟩,⟨Z3206,(R Z7108 u98 98),Z3206,Z3206⟩⟩,⟨⟨(R Z1014 u52 52),Z4903,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u96 Z1658 96),Z5680,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2471 48),(R Z6494 u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3508,(R (R Z7278 u52 52) u116 116),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3561,Z7340,(R u3 (R u1 Z90 1) 3)⟩,⟨Z1082,Z4927,Z1082,Z1082⟩,⟨Z1820,Z5726,Z1820,Z1820⟩,⟨(R u113 Z2516 113),(R Z6541 u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z335,Z3860,(R (R Z7673 u52 52) u116 116),Z335⟩,⟨(R u32 Z1216 32),Z5072,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2026,Z5868,Z2026,Z2026⟩,⟨Z2838,Z6649,Z2838,Z2838⟩⟩,⟨⟨Z522,Z4236,(R (R Z7837 u52 52) u116 116),Z522⟩,⟨Z1407,Z5228,Z1407,Z1407⟩,⟨Z2203,Z6138,Z2203,Z2203⟩,⟨Z3049,(R (R Z6869 u52 52) u116 116),Z3049,Z3049⟩⟩,⟨⟨Z723,Z4763,Z723,Z723⟩,⟨(R u32 Z1574 32),Z5573,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2360 48),Z6402,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7131 u52 52) u98 98) u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z187,Z3644,(R (R Z7384 u52 52) u116 116),Z187⟩,⟨(R u82 Z1127 82),Z4981,(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨Z1901,Z5764,Z1901,Z1901⟩,⟨(R u113 Z2714 113),(R Z6565 u98 98),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z374,Z3879,(R Z7733 u98 98),Z374⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5117,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2065 112),Z6018,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2928 113),Z6692,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z563 u67 67),Z4556,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1445 96),Z5279,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2236,Z6166,Z2236,Z2236⟩,⟨Z3115,(R (R Z6986 u52 52) u116 116),Z3115,Z3115⟩⟩,⟨⟨Z777,Z4799,Z777,Z777⟩,⟨(R u96 Z1606 96),Z5610,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2403 48),(R (R Z6428 u52 52) u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3372,(R (R Z7161 u52 52) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z261,Z3701,(R (R (R Z7591 u52 52) u98 98) u116 116),Z261⟩,⟨Z1161,Z5020,Z1161,Z1161⟩,⟨Z1950,Z5809,Z1950,Z1950⟩,⟨(R u50 Z2753 50),Z6592,(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨(R u65 Z440 65),Z4020,(R (R (R Z7756 u52 52) u98 98) u116 116),(R u65 Z440 65)⟩,⟨Z1336,Z5142,Z1336,Z1336⟩,⟨Z2121,(R Z6064 u98 98),Z2121,Z2121⟩,⟨Z2973,(R (R Z6758 u52 52) u116 116),Z2973,Z2973⟩⟩,⟨⟨(R u77 Z646 77),Z4648,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨Z1501,Z5453,Z1501,Z1501⟩,⟨(R u112 Z2269 112),Z6214,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3157,Z7060,Z3157,Z3157⟩⟩,⟨⟨(R u3 Z953 3),Z4848,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u96 Z1646 96),Z5642,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2436 112),Z6460,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3454,(R (R Z7232 u52 52) u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3764,Z7616,(R Z295 u66 66)⟩,⟨Z1191,Z5053,Z1191,Z1191⟩,⟨Z1990,Z5837,Z1990,Z1990⟩,⟨Z2797,Z6624,Z2797,Z2797⟩⟩,⟨⟨Z489,Z4148,Z7788,Z489⟩,⟨Z1380,Z5173,Z1380,Z1380⟩,⟨Z2159,Z6102,Z2159,Z2159⟩,⟨Z3018,Z6832,Z3018,Z3018⟩⟩,⟨⟨(R u77 Z666 77),Z4737,(R u77 Z666 77),(R u77 Z666 77)⟩,⟨(R u32 Z1532 32),Z5534,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2327,Z6261,Z2327,Z2327⟩,⟨Z3211,(R (R Z7112 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u82 Z1018 82),Z4908,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1723,Z5688,Z1723,Z1723⟩,⟨(R u112 Z2475 112),Z6502,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3515,(R (R Z7282 u52 52) u116 116),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3591,(R Z7354 u98 98),(R u3 (R u1 Z100 1) 3)⟩,⟨(R Z1093 u81 81),Z4931,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R (R Z1865 u98 98) u116 116),Z5731,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R (R (R Z6548 u52 52) u98 98) u116 116),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩⟩,⟨⟨Z346,Z3866,(R (R (R Z7691 u52 52) u98 98) u116 116),Z346⟩,⟨(R u96 Z1229 96),Z5096,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2032 48),Z5954,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2865 u52 52),(R (R Z6657 u52 52) u116 116),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z541,Z4384,Z541,Z541⟩,⟨Z1411,Z5235,Z1411,Z1411⟩,⟨Z2209,(R (R Z6145 u52 52) u116 116),Z2209,Z2209⟩,⟨Z3075,(R (R Z6873 u52 52) u116 116),Z3075,Z3075⟩⟩,⟨⟨(R Z747 u13 13),Z4770,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u32 Z1578 32),Z5579,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),(R Z6409 u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7135 u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3661,Z7388,(R (R Z191 u66 66) u67 67)⟩,⟨Z1131,Z4986,Z1131,Z1131⟩,⟨Z1919,Z5777,Z1919,Z1919⟩,⟨(R u113 Z2724 113),Z6572,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z382,Z3883,(R Z7737 u98 98),Z382⟩,⟨Z1283,Z5125,Z1283,Z1283⟩,⟨(R u112 Z2073 112),Z6029,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2936 113),Z6708,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z588,Z4576,Z588,Z588⟩,⟨(R u96 Z1452 96),Z5291,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2240,Z6186,Z2240,Z2240⟩,⟨Z3137,Z7002,Z3137,Z3137⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4816,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1628 32),Z5616,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2407 48),Z6436,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3393,Z7171,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3708,Z7598,(R (R Z270 u2 2) u5 5)⟩,⟨Z1173,Z5027,Z1173,Z1173⟩,⟨Z1959,Z5823,Z1959,Z1959⟩,⟨Z2774,Z6598,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z447 65),Z4052,(R Z7762 u98 98),(R u65 Z447 65)⟩,⟨Z1343,Z5150,Z1343,Z1343⟩,⟨Z2133,Z6073,Z2133,Z2133⟩,⟨Z2985,Z6770,Z2985,Z2985⟩⟩,⟨⟨(R u77 Z651 77),Z4668,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u77 Z1506 77),Z5482,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R u112 Z2279 112),Z6226,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3181,Z7065,Z3181,Z3181⟩⟩,⟨⟨Z980,Z4860,Z980,Z980⟩,⟨(R u96 Z1650 96),Z5656,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2458 48),Z6468,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3460,(R Z7249 u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z300,Z3824,(R (R Z7621 u52 52) u116 116),Z300⟩,⟨Z1195,Z5058,Z1195,Z1195⟩,⟨Z2002,Z5845,Z2002,Z2002⟩,⟨Z2818,(R (R Z6630 u52 52) u116 116),Z2818,Z2818⟩⟩,⟨⟨Z501,Z4172,(R (R Z7803 u52 52) u116 116),Z501⟩,⟨Z1394,Z5182,Z1394,Z1394⟩,⟨Z2168,Z6118,Z2168,Z2168⟩,⟨Z3029,(R Z6841 u98 98),Z3029,Z3029⟩⟩,⟨⟨(R u77 Z670 77),Z4744,(R u77 Z670 77),(R u77 Z670 77)⟩,⟨(R u96 Z1546 96),Z5540,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2332,Z6268,Z2332,Z2332⟩,⟨Z3235,(R Z7118 u98 98),Z3235,Z3235⟩⟩,⟨⟨(R Z1040 u116 116),Z4912,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1765,Z5694,Z1765,Z1765⟩,⟨(R u112 Z2479 112),(R (R Z6512 u52 52) u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3524,Z7325,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3614,(R Z7361 u98 98),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1103,Z4935,Z1103,Z1103⟩,⟨(R Z1869 u116 116),Z5738,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2614 113),(R Z6553 u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z351 u67 67),Z3871,(R (R Z7699 u52 52) u116 116),(R Z351 u67 67)⟩,⟨(R u96 Z1238 96),Z5106,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2044 48),Z5978,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2887 u116 116),(R (R Z6666 u52 52) u116 116),(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨Z548,Z4400,Z548,Z548⟩,⟨(R u32 Z1419 32),Z5250,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2224,Z6152,Z2224,Z2224⟩,⟨Z3082,Z6898,Z3082,Z3082⟩⟩,⟨⟨(R u77 Z762 77),Z4775,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨(R u32 Z1582 32),Z5583,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2385 112),Z6414,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3326,Z7142,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3668,Z7569,(R u65 Z227 65)⟩,⟨(R u82 Z1138 82),Z4995,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1924,Z5788,Z1924,Z1924⟩,⟨Z2734,(R (R Z6578 u52 52) u116 116),Z2734,Z2734⟩⟩,⟨⟨Z391,Z3976,(R (R (R Z7742 u52 52) u98 98) u116 116),Z391⟩,⟨(R Z1301 u81 81),Z5129,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2084,Z6038,Z2084,Z2084⟩,⟨Z2946,Z6731,Z2946,Z2946⟩⟩,⟨⟨Z594,Z4600,Z594,Z594⟩,⟨Z1466,Z5332,Z1466,Z1466⟩,⟨(R u48 Z2247 48),(R Z6195 u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3145,(R (R Z7010 u52 52) u116 116),Z3145,Z3145⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4821,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1634 32),Z5623,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2428 112),Z6445,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3418,Z7185,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z281,Z3733,(R (R Z7606 u52 52) u116 116),Z281⟩,⟨Z1180,Z5037,Z1180,Z1180⟩,⟨(R Z1971 u98 98),Z5827,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R Z2781 u114 114),Z6604,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z459,Z4080,Z7773,Z459⟩,⟨(R u82 Z1350 82),Z5157,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2144,Z6082,Z2144,Z2144⟩,⟨(R Z2994 u114 114),Z6778,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u77 Z656 77),Z4692,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u77 Z1511 77),Z5505,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u112 Z2286 112),Z6246,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3191,(R (R Z7101 u52 52) u116 116),Z3191,Z3191⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z4878,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u96 Z1654 96),Z5662,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2464 48),Z6480,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3501,(R (R Z7259 u52 52) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z310,Z3829,Z7632,Z310⟩,⟨Z1199,Z5064,Z1199,Z1199⟩,⟨Z2015,Z5855,Z2015,Z2015⟩,⟨Z2829,Z6634,Z2829,Z2829⟩⟩,⟨⟨(R Z509 u66 66),Z4196,Z7809,(R Z509 u66 66)⟩,⟨Z1399,Z5212,Z1399,Z1399⟩,⟨(R Z2183 u98 98),Z6126,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3041,(R Z6846 u98 98),Z3041,Z3041⟩⟩,⟨⟨(R Z694 u13 13),Z4751,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1556 96),Z5560,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u77 Z2340 77),Z6278,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3251,(R (R Z7122 u52 52) u116 116),Z3251,Z3251⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4916,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1797,Z5700,Z1797,Z1797⟩,⟨(R u112 Z2483 112),Z6524,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3533,Z7330,Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3557,(R (R Z7337 u52 52) u116 116),(R u65 Z32 65)⟩,⟨Z1076,Z4923,Z1076,Z1076⟩,⟨(R Z1817 u67 67),Z5710,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u113 Z2512 113),(R Z6535 u98 98),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z329,Z3853,Z7657,Z329⟩,⟨(R u32 Z1210 32),Z5069,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2023,Z5864,Z2023,Z2023⟩,⟨Z2835,Z6642,Z2835,Z2835⟩⟩,⟨⟨Z518,Z4224,(R (R Z7834 u52 52) u116 116),Z518⟩,⟨Z1404,Z5225,Z1404,Z1404⟩,⟨(R Z2188 u98 98),Z6133,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3046,Z6853,Z3046,Z3046⟩⟩,⟨⟨(R u77 Z704 77),Z4760,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u96 Z1561 96),Z5567,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2351 48),Z6289,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3261,(R Z7128 u98 98),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z184,Z3632,Z7374,Z184⟩,⟨Z1124,Z4971,Z1124,Z1124⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5752,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2708 113),(R Z6560 u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z357,Z3876,(R (R Z7718 u52 52) u116 116),Z357⟩,⟨(R u96 Z1247 96),Z5114,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2058 112),(R (R Z6006 u52 52) u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2921 113),Z6684,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z559 u67 67),Z4512,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1432 32),Z5269,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2233,Z6162,Z2233,Z2233⟩,⟨Z3105,(R (R Z6976 u52 52) u116 116),Z3105,Z3105⟩⟩,⟨⟨Z767,Z4780,Z767,Z767⟩,⟨(R u96 Z1603 96),Z5591,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2390 112),Z6424,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3337,(R (R Z7158 u52 52) u116 116),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z3683,(R (R Z7582 u52 52) u116 116),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1148,Z5005,Z1148,Z1148⟩,⟨Z1943,Z5801,Z1943,Z1943⟩,⟨Z2749,Z6586,Z2749,Z2749⟩⟩,⟨⟨Z405,Z4008,(R Z7752 u98 98),Z405⟩,⟨Z1317,Z5139,Z1317,Z1317⟩,⟨Z2110,Z6060,Z2110,Z2110⟩,⟨(R u50 Z2963 50),(R (R Z6742 u52 52) u116 116),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z616,Z4632,Z616,Z616⟩,⟨(R u77 Z1498 77),Z5423,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u48 Z2255 48),Z6208,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3154,(R (R Z7047 u52 52) u116 116),Z3154,Z3154⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z4837,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R u96 Z1643 96),Z5637,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2433 112),(R Z6454 u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3439,(R (R Z7221 u52 52) u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z289,Z3760,Z7611,Z289⟩,⟨Z1188,Z5046,Z1188,Z1188⟩,⟨(R Z1976 u98 98),Z5833,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2787,Z6616,Z2787,Z2787⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4120,(R (R Z7784 u52 52) u116 116),(R (R Z483 u2 2) u9 9)⟩,⟨Z1374,Z5164,Z1374,Z1374⟩,⟨Z2156,Z6094,Z2156,Z2156⟩,⟨Z3005,(R (R Z6823 u52 52) u116 116),Z3005,Z3005⟩⟩,⟨⟨(R u77 Z663 77),Z4733,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R u32 Z1522 32),Z5526,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2317 u13 13),(R Z6255 u98 98),(R Z2317 u13 13),(R Z2317 u13 13)⟩,⟨Z3207,Z7109,Z3207,Z3207⟩⟩,⟨⟨(R (R Z1015 u18 18) u52 52),Z4904,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5681,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2472 112),(R Z6496 u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3510,(R (R Z7279 u52 52) u116 116),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3564,(R Z7343 u98 98),(R u3 (R u1 Z91 1) 3)⟩,⟨(R Z1089 u81 81),Z4928,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1822,Z5727,Z1822,Z1822⟩,⟨(R u113 Z2518 113),(R Z6542 u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z336,Z3861,(R (R Z7675 u52 52) u116 116),Z336⟩,⟨(R u32 Z1218 32),Z5089,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2027,Z5870,Z2027,Z2027⟩,⟨Z2839,Z6652,Z2839,Z2839⟩⟩,⟨⟨(R u3 Z529 3),Z4252,(R (R Z7841 u52 52) u116 116),(R u3 Z529 3)⟩,⟨Z1408,Z5230,Z1408,Z1408⟩,⟨Z2204,Z6140,Z2204,Z2204⟩,⟨Z3050,(R (R Z6870 u52 52) u116 116),Z3050,Z3050⟩⟩,⟨⟨Z742,Z4764,Z742,Z742⟩,⟨(R u32 Z1575 32),Z5574,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2361 48),Z6404,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7132 u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3656,(R (R Z7385 u52 52) u116 116),(R (R Z188 u66 66) u67 67)⟩,⟨(R u82 Z1128 82),Z4982,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z1905,Z5766,Z1905,Z1905⟩,⟨(R u113 Z2718 113),(R Z6566 u98 98),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z378,Z3880,(R Z7734 u98 98),Z378⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5118,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2067 112),Z6020,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2930 113),Z6696,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z564 u67 67),Z4560,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1446 96),Z5284,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2237,Z6168,Z2237,Z2237⟩,⟨Z3121,(R Z6992 u98 98),Z3121,Z3121⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4803,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1607 96),Z5611,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2404 48),Z6430,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3378,(R (R Z7162 u52 52) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z262,Z3703,(R Z7593 u98 98),Z262⟩,⟨Z1164,Z5022,Z1164,Z1164⟩,⟨Z1953,Z5813,Z1953,Z1953⟩,⟨Z2754,Z6594,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z441 65),Z4028,(R (R (R Z7757 u52 52) u98 98) u116 116),(R u65 Z441 65)⟩,⟨(R u82 Z1338 82),Z5144,(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨Z2125,Z6066,Z2125,Z2125⟩,⟨Z2975,Z6767,Z2975,Z2975⟩⟩,⟨⟨(R u77 Z647 77),Z4652,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u77 Z1502 77),Z5455,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2273 112),Z6216,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3158,(R (R Z7062 u52 52) u116 116),Z3158,Z3158⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4850,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1647 96),Z5646,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2437 112),Z6462,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3455,(R Z7238 u98 98),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3820,(R (R Z7618 u52 52) u116 116),(R Z296 u66 66)⟩,⟨Z1192,Z5055,Z1192,Z1192⟩,⟨Z1993,Z5838,Z1993,Z1993⟩,⟨Z2807,Z6625,Z2807,Z2807⟩⟩,⟨⟨Z495,Z4152,Z7795,Z495⟩,⟨Z1383,Z5176,Z1383,Z1383⟩,⟨Z2162,Z6105,Z2162,Z2162⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6833 u52 52) u116 116),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u77 Z667 77),Z4740,(R u77 Z667 77),(R u77 Z667 77)⟩,⟨(R u32 Z1533 32),Z5537,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u77 Z2328 77),Z6262,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3222,Z7114,Z3222,Z3222⟩⟩,⟨⟨Z1021,Z4909,Z1021,Z1021⟩,⟨(R u50 Z1724 50),Z5691,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u112 Z2476 112),Z6506,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3519,Z7320,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3594,(R (R (R Z7356 u52 52) u98 98) u116 116),(R u3 (R u1 Z101 1) 3)⟩,⟨(R Z1094 u81 81),Z4932,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R Z1866 u98 98),Z5732,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z6549 u98 98),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩⟩,⟨⟨(R Z347 u67 67),Z3868,(R Z7692 u98 98),(R Z347 u67 67)⟩,⟨(R u96 Z1232 96),Z5098,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2038 48),Z5956,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2866 u52 52),(R (R Z6660 u52 52) u116 116),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z542,Z4388,Z542,Z542⟩,⟨Z1412,Z5240,Z1412,Z1412⟩,⟨Z2212,(R (R Z6146 u52 52) u116 116),Z2212,Z2212⟩,⟨(R Z3077 u52 52),Z6875,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R Z748 u13 13),Z4771,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u32 Z1579 32),Z5580,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2375 112),(R Z6410 u98 98),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7136 u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3663,Z7389,(R u65 Z221 65)⟩,⟨(R u82 Z1133 82),Z4989,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1920,Z5778,Z1920,Z1920⟩,⟨(R u113 Z2725 113),Z6574,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z383,Z3884,(R Z7738 u98 98),Z383⟩,⟨Z1284,Z5126,Z1284,Z1284⟩,⟨(R u112 Z2074 112),Z6030,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2937 113),Z6712,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z590,Z4584,Z590,Z590⟩,⟨(R u96 Z1456 96),Z5296,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2241,Z6190,Z2241,Z2241⟩,⟨Z3138,(R (R Z7003 u52 52) u116 116),Z3138,Z3138⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4817,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1629 32),Z5618,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2408 48),Z6438,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3394,(R Z7178 u98 98),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3710,(R (R Z7599 u52 52) u116 116),(R (R Z272 u2 2) u5 5)⟩,⟨Z1175,Z5028,Z1175,Z1175⟩,⟨Z1960,Z5824,Z1960,Z1960⟩,⟨Z2775,Z6600,Z2775,Z2775⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z4056,(R Z7764 u98 98),(R u77 (R u65 Z449 65) 77)⟩,⟨(R u82 Z1347 82),Z5151,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2134,Z6074,Z2134,Z2134⟩,⟨Z2988,Z6772,Z2988,Z2988⟩⟩,⟨⟨(R u77 Z652 77),Z4672,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u77 Z1508 77),Z5484,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u112 Z2280 112),Z6229,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3182,Z7095,Z3182,Z3182⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4861,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1651 96),Z5657,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2460 48),(R (R Z6469 u52 52) u116 116),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3462,(R Z7250 u98 98),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u3 Z306 3),Z3825,(R (R Z7622 u52 52) u116 116),(R u3 Z306 3)⟩,⟨Z1196,Z5059,Z1196,Z1196⟩,⟨Z2004,Z5846,Z2004,Z2004⟩,⟨Z2819,(R (R Z6631 u52 52) u116 116),Z2819,Z2819⟩⟩,⟨⟨Z504,Z4176,(R (R Z7804 u52 52) u116 116),Z504⟩,⟨Z1395,Z5189,Z1395,Z1395⟩,⟨Z2172,Z6120,Z2172,Z2172⟩,⟨Z3032,(R (R (R Z6842 u52 52) u98 98) u116 116),Z3032,Z3032⟩⟩,⟨⟨Z671,Z4745,Z671,Z671⟩,⟨(R u96 Z1547 96),Z5541,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u77 Z2337 77),(R (R Z6270 u52 52) u116 116),(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3236,Z7119,Z3236,Z3236⟩⟩,⟨⟨Z1042,Z4913,Z1042,Z1042⟩,⟨Z1770,Z5696,Z1770,Z1770⟩,⟨(R u112 Z2480 112),Z6514,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3525,(R (R Z7326 u52 52) u116 116),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3615,Z7362,Z141⟩,⟨Z1105,Z4936,Z1105,Z1105⟩,⟨(R (R Z1870 u98 98) u116 116),Z5741,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u113 Z2615 113),(R Z6554 u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z352 u67 67),Z3872,Z7704,(R Z352 u67 67)⟩,⟨(R u96 Z1241 96),Z5107,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2045 48),Z5982,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2888 u116 116),(R (R Z6668 u52 52) u116 116),(R Z2888 u116 116),(R Z2888 u116 116)⟩⟩,⟨⟨Z550,Z4432,Z550,Z550⟩,⟨(R u32 Z1420 32),Z5252,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2226,Z6154,Z2226,Z2226⟩,⟨(R Z3100 u116 116),Z6908,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u77 Z763 77),Z4776,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u96 Z1599 96),Z5585,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2386 112),Z6416,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3328,Z7144,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3670,Z7570,(R u77 (R u65 Z231 65) 77)⟩,⟨(R u82 Z1139 82),Z4996,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1929,Z5792,Z1929,Z1929⟩,⟨(R u50 Z2745 50),(R (R Z6580 u52 52) u116 116),(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨Z392,Z3980,(R Z7745 u98 98),Z392⟩,⟨(R Z1304 u81 81),Z5131,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6040,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u50 Z2957 50),Z6732,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z600,Z4604,Z600,Z600⟩,⟨Z1484,Z5362,Z1484,Z1484⟩,⟨(R u48 Z2248 48),(R Z6196 u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3150,(R (R Z7016 u52 52) u116 116),Z3150,Z3150⟩⟩,⟨⟨(R u82 Z920 82),Z4822,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u32 Z1636 32),Z5624,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2429 112),Z6446,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3433,(R Z7217 u98 98),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z282,Z3739,Z7607,Z282⟩,⟨Z1181,Z5040,Z1181,Z1181⟩,⟨(R Z1972 u98 98),Z5828,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2782 u114 114),(R (R Z6606 u52 52) u116 116),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z471,Z4084,(R (R Z7776 u52 52) u116 116),Z471⟩,⟨(R u82 Z1351 82),Z5158,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2145,Z6084,Z2145,Z2145⟩,⟨(R Z2996 u114 114),(R Z6808 u98 98),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u77 Z657 77),Z4704,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u77 Z1512 77),Z5508,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u112 Z2287 112),Z6248,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3192,Z7102,Z3192,Z3192⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4882,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u96 Z1655 96),Z5671,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2465 48),Z6484,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3503,(R (R Z7266 u52 52) u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u3 Z317 3),Z3830,(R Z7643 u98 98),(R u3 Z317 3)⟩,⟨Z1200,Z5065,Z1200,Z1200⟩,⟨Z2016,Z5856,Z2016,Z2016⟩,⟨Z2830,Z6636,Z2830,Z2830⟩⟩,⟨⟨(R Z510 u66 66),Z4200,(R (R Z7818 u52 52) u116 116),(R Z510 u66 66)⟩,⟨Z1400,Z5213,Z1400,Z1400⟩,⟨(R Z2184 u98 98),Z6128,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3042,(R Z6847 u98 98),Z3042,Z3042⟩⟩,⟨⟨(R Z695 u13 13),Z4752,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1557 96),Z5561,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u77 Z2341 77),Z6280,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3252,Z7123,Z3252,Z3252⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4917,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1808,Z5701,Z1808,Z1808⟩,⟨(R u112 Z2484 112),Z6528,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3536,Z7331,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3559,Z7338,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨Z1077,Z4924,Z1077,Z1077⟩,⟨Z1818,Z5718,Z1818,Z1818⟩,⟨(R u113 Z2513 113),(R Z6537 u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z330,Z3854,(R (R Z7661 u52 52) u116 116),Z330⟩,⟨(R u32 Z1212 32),Z5070,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2024,Z5865,Z2024,Z2024⟩,⟨Z2836,Z6644,Z2836,Z2836⟩⟩,⟨⟨Z519,Z4228,(R (R Z7835 u52 52) u116 116),Z519⟩,⟨Z1405,Z5226,Z1405,Z1405⟩,⟨Z2189,Z6134,Z2189,Z2189⟩,⟨Z3047,(R (R Z6857 u52 52) u116 116),Z3047,Z3047⟩⟩,⟨⟨(R u77 Z705 77),Z4761,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1572,Z5568,Z1572,Z1572⟩,⟨(R u48 Z2352 48),Z6290,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3262,(R Z7129 u98 98),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z185,Z3635,(R (R Z7377 u52 52) u116 116),Z185⟩,⟨Z1125,Z4978,Z1125,Z1125⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5759,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2712 113),(R Z6561 u98 98),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z359,Z3877,(R (R Z7719 u52 52) u116 116),Z359⟩,⟨Z1254,Z5115,Z1254,Z1254⟩,⟨(R u112 Z2061 112),(R (R Z6008 u52 52) u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2924 113),Z6685,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z560 u67 67),Z4520,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1440 96),Z5271,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2234,Z6164,Z2234,Z2234⟩,⟨Z3108,(R Z6982 u98 98),Z3108,Z3108⟩⟩,⟨⟨Z770,Z4782,Z770,Z770⟩,⟨(R u96 Z1604 96),Z5592,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2401,(R (R Z6425 u52 52) u116 116),Z2401,Z2401⟩,⟨Z3339,(R (R Z7159 u52 52) u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3697,(R Z7588 u98 98),(R u65 Z239 65)⟩,⟨Z1149,Z5014,Z1149,Z1149⟩,⟨Z1945,Z5805,Z1945,Z1945⟩,⟨Z2750,Z6588,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z434 65),Z4012,(R (R (R Z7754 u52 52) u98 98) u116 116),(R u65 Z434 65)⟩,⟨(R Z1333 u18 18),Z5140,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2112,(R Z6061 u98 98),Z2112,Z2112⟩,⟨(R u50 Z2964 50),Z6745,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z617,Z4636,Z617,Z617⟩,⟨Z1499,Z5427,Z1499,Z1499⟩,⟨(R u48 Z2259 48),(R (R Z6210 u52 52) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3155,(R Z7058 u98 98),Z3155,Z3155⟩⟩,⟨⟨Z936,Z4841,Z936,Z936⟩,⟨(R u96 Z1644 96),Z5638,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2434 112),(R Z6456 u98 98),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3451,Z7224,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z293,Z3762,(R (R Z7612 u52 52) u116 116),Z293⟩,⟨Z1189,Z5049,Z1189,Z1189⟩,⟨Z1977,Z5834,Z1977,Z1977⟩,⟨Z2795,Z6620,Z2795,Z2795⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4124,(R (R Z7785 u52 52) u116 116),(R (R Z484 u2 2) u9 9)⟩,⟨Z1375,Z5171,Z1375,Z1375⟩,⟨Z2157,Z6096,Z2157,Z2157⟩,⟨Z3006,Z6826,Z3006,Z3006⟩⟩,⟨⟨(R u77 Z664 77),Z4734,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u32 Z1523 32),Z5529,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2318 u13 13),Z6258,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3208,Z7110,Z3208,Z3208⟩⟩,⟨⟨(R u82 Z1016 82),Z4906,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5684,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2473 112),Z6498,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3512,(R (R Z7280 u52 52) u116 116),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3566,(R (R Z7347 u52 52) u116 116),(R u3 (R u1 Z92 1) 3)⟩,⟨(R Z1090 u81 81),Z4929,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R Z1843 u52 52),Z5728,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),(R Z6543 u98 98),(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩⟩,⟨⟨Z340,Z3862,(R (R Z7677 u52 52) u116 116),Z340⟩,⟨(R u32 Z1219 32),Z5092,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2028,Z5871,Z2028,Z2028⟩,⟨Z2840,(R (R Z6654 u52 52) u116 116),Z2840,Z2840⟩⟩,⟨⟨Z531,Z4288,Z7847,Z531⟩,⟨Z1409,Z5231,Z1409,Z1409⟩,⟨Z2205,Z6142,Z2205,Z2205⟩,⟨Z3051,(R (R Z6871 u52 52) u116 116),Z3051,Z3051⟩⟩,⟨⟨(R Z745 u13 13),Z4767,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u32 Z1576 32),Z5576,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2362 48),Z6406,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7133 u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3658,(R (R Z7386 u52 52) u116 116),(R (R Z189 u66 66) u67 67)⟩,⟨Z1129,Z4984,Z1129,Z1129⟩,⟨Z1906,Z5767,Z1906,Z1906⟩,⟨(R u113 Z2719 113),Z6569,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z379,Z3881,(R (R (R Z7735 u52 52) u98 98) u116 116),Z379⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5120,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2070 112),Z6022,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2933 113),Z6697,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z565,Z4564,Z565,Z565⟩,⟨(R u96 Z1450 96),Z5286,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2238,Z6182,Z2238,Z2238⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R (R Z6995 u52 52) u98 98) u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4805,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1608 96),Z5612,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2405 48),Z6432,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3380,Z7164,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z263,Z3704,(R Z7594 u98 98),Z263⟩,⟨Z1167,Z5023,Z1167,Z1167⟩,⟨Z1954,Z5815,Z1954,Z1954⟩,⟨Z2762,Z6596,Z2762,Z2762⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z4044,(R (R (R Z7758 u52 52) u98 98) u116 116),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u82 Z1341 82),Z5147,(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨Z2130,Z6070,Z2130,Z2130⟩,⟨Z2979,Z6768,Z2979,Z2979⟩⟩,⟨⟨(R u77 Z648 77),Z4656,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u77 Z1504 77),Z5464,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u112 Z2274 112),Z6221,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3163,Z7063,Z3163,Z3163⟩⟩,⟨⟨Z967,Z4852,Z967,Z967⟩,⟨(R u96 Z1648 96),Z5649,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2456 48),Z6464,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3456,Z7239,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3822,(R (R Z7619 u52 52) u116 116),(R Z298 u66 66)⟩,⟨Z1193,Z5056,Z1193,Z1193⟩,⟨Z1995,Z5841,Z1995,Z1995⟩,⟨(R (R Z2810 u51 51) u53 53),Z6628,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z497,Z4160,(R (R Z7797 u52 52) u116 116),Z497⟩,⟨Z1388,Z5177,Z1388,Z1388⟩,⟨Z2165,Z6106,Z2165,Z2165⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6839 u98 98),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u77 Z668 77),Z4742,(R u77 Z668 77),(R u77 Z668 77)⟩,⟨(R u32 Z1534 32),Z5538,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u77 Z2330 77),Z6264,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3233,Z7116,Z3233,Z3233⟩⟩,⟨⟨(R u82 Z1027 82),Z4910,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u50 Z1729 50),Z5692,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u112 Z2477 112),Z6508,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3521,(R Z7322 u98 98),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3595,(R Z7358 u98 98),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1095,Z4933,Z1095,Z1095⟩,⟨(R (R Z1867 u98 98) u116 116),Z5736,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u113 Z2612 113),(R Z6550 u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z348 u67 67),Z3869,Z7697,(R Z348 u67 67)⟩,⟨(R u96 Z1235 96),Z5101,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2039 48),Z5958,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2869,(R (R Z6662 u52 52) u116 116),Z2869,Z2869⟩⟩,⟨⟨Z544,Z4392,Z544,Z544⟩,⟨Z1413,Z5241,Z1413,Z1413⟩,⟨Z2217,(R (R Z6148 u52 52) u116 116),Z2217,Z2217⟩,⟨(R Z3078 u52 52),Z6892,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z749,Z4773,Z749,Z749⟩,⟨(R u32 Z1580 32),Z5581,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2376 112),(R Z6412 u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7139 u52 52) u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z3665,Z7396,(R u77 (R u65 Z225 65) 77)⟩,⟨(R u82 Z1134 82),Z4990,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1922,Z5782,Z1922,Z1922⟩,⟨(R u113 Z2726 113),Z6576,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z385,Z3885,(R Z7739 u98 98),Z385⟩,⟨Z1293,Z5127,Z1293,Z1293⟩,⟨(R u112 Z2076 112),Z6032,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2939 113),Z6714,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z591,Z4588,Z591,Z591⟩,⟨(R u96 Z1457 96),Z5309,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2242,(R Z6193 u98 98),Z2242,Z2242⟩,⟨Z3139,Z7006,Z3139,Z3139⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4818,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1630 32),Z5619,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2410 48),Z6440,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3397,Z7181,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z276,Z3715,Z7601,Z276⟩,⟨Z1177,Z5030,Z1177,Z1177⟩,⟨Z1966,Z5825,Z1966,Z1966⟩,⟨Z2776,Z6601,Z2776,Z2776⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4064,(R Z7765 u98 98),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u82 Z1348 82),Z5155,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2135,Z6076,Z2135,Z2135⟩,⟨Z2991,(R (R Z6773 u52 52) u116 116),Z2991,Z2991⟩⟩,⟨⟨(R u77 Z653 77),Z4680,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u77 Z1509 77),Z5487,(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨(R u112 Z2281 112),Z6242,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3184,(R Z7097 u98 98),Z3184,Z3184⟩⟩,⟨⟨(R Z984 u81 81),Z4866,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u96 Z1652 96),Z5658,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2461 48),(R (R Z6470 u52 52) u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3465,(R (R (R Z7251 u52 52) u98 98) u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z308,Z3827,Z7626,Z308⟩,⟨Z1197,Z5060,Z1197,Z1197⟩,⟨Z2009,Z5849,Z2009,Z2009⟩,⟨Z2821,(R (R Z6632 u52 52) u116 116),Z2821,Z2821⟩⟩,⟨⟨(R Z506 u66 66),Z4184,(R (R Z7805 u52 52) u116 116),(R Z506 u66 66)⟩,⟨Z1397,Z5191,Z1397,Z1397⟩,⟨Z2178,Z6122,Z2178,Z2178⟩,⟨Z3035,(R Z6843 u98 98),Z3035,Z3035⟩⟩,⟨⟨Z689,Z4746,Z689,Z689⟩,⟨(R u96 Z1548 96),Z5543,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2338,(R (R Z6272 u52 52) u116 116),Z2338,Z2338⟩,⟨Z3248,Z7120,Z3248,Z3248⟩⟩,⟨⟨Z1044,Z4914,Z1044,Z1044⟩,⟨(R (R Z1786 u33 33) u51 51),Z5697,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2481 112),Z6516,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3528,Z7327,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3616,(R (R Z7364 u52 52) u116 116),Z158⟩,⟨(R Z1116 u18 18),Z4953,(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨Z1871,Z5742,Z1871,Z1871⟩,⟨(R u113 Z2616 113),(R Z6556 u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z353,Z3873,(R (R Z7706 u52 52) u116 116),Z353⟩,⟨(R u96 Z1242 96),Z5108,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2047 48),Z5994,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2890,(R (R Z6672 u52 52) u116 116),Z2890,Z2890⟩⟩,⟨⟨Z551,Z4436,Z551,Z551⟩,⟨(R u32 Z1425 32),Z5258,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2229,Z6156,Z2229,Z2229⟩,⟨Z3101,(R (R Z6926 u52 52) u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u77 Z764 77),Z4777,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u96 Z1600 96),Z5586,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2387 112),Z6418,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3331,(R (R Z7146 u52 52) u116 116),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3672,(R (R Z7572 u52 52) u116 116),(R u65 Z232 65)⟩,⟨(R u82 Z1140 82),Z4999,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1930,Z5794,Z1930,Z1930⟩,⟨(R u50 Z2746 50),Z6582,(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨Z401,Z3984,(R (R (R Z7748 u52 52) u98 98) u116 116),Z401⟩,⟨(R Z1305 u81 81),Z5136,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6050,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2958,(R Z6738 u98 98),Z2958,Z2958⟩⟩,⟨⟨Z606,Z4616,Z606,Z606⟩,⟨(R Z1489 u13 13),Z5414,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u48 Z2249 48),Z6198,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3151,(R (R Z7022 u52 52) u116 116),Z3151,Z3151⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z4825,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R u32 Z1637 32),Z5625,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2430 112),Z6448,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3434,Z7218,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z283,Z3756,Z7608,Z283⟩,⟨Z1185,Z5041,Z1185,Z1185⟩,⟨(R Z1973 u98 98),Z5830,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R Z2783 u114 114),(R (R Z6608 u52 52) u116 116),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z472,Z4088,Z7781,Z472⟩,⟨(R u82 Z1353 82),Z5159,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2146,Z6088,Z2146,Z2146⟩,⟨(R Z2997 u114 114),Z6811,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u77 Z658 77),Z4708,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨Z1514,Z5517,Z1514,Z1514⟩,⟨Z2292,Z6250,Z2292,Z2292⟩,⟨Z3193,Z7104,Z3193,Z3193⟩⟩,⟨⟨Z989,Z4887,Z989,Z989⟩,⟨(R u96 Z1656 96),Z5678,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2467 48),Z6488,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3505,Z7269,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u3 Z318 3),Z3831,(R (R (R Z7646 u52 52) u98 98) u116 116),(R u3 Z318 3)⟩,⟨(R u32 Z1203 32),Z5066,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2019,Z5859,Z2019,Z2019⟩,⟨Z2832,Z6638,Z2832,Z2832⟩⟩,⟨⟨(R Z511 u66 66),Z4212,(R (R Z7819 u52 52) u116 116),(R Z511 u66 66)⟩,⟨Z1401,Z5215,Z1401,Z1401⟩,⟨Z2185,(R Z6129 u98 98),Z2185,Z2185⟩,⟨Z3043,Z6848,Z3043,Z3043⟩⟩,⟨⟨Z697,Z4754,Z697,Z697⟩,⟨(R u96 Z1558 96),Z5563,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2342,Z6284,Z2342,Z2342⟩,⟨Z3254,Z7124,Z3254,Z3254⟩⟩,⟨⟨Z1070,Z4919,Z1070,Z1070⟩,⟨(R Z1813 u67 67),Z5704,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u112 Z2485 112),Z6532,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3542,(R Z7333 u98 98),Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32199 ok32199)
